/*******************************************************************\

Module: Memory model for partial order concurrency

Author: Michael Tautschnig, michael.tautschnig@cs.ox.ac.uk

\*******************************************************************/

/// \file
/// Memory model for partial order concurrency

#include "memory_model_sc.h"

#include <set>

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/std_expr.h>
#include <cstdlib>
#include <iostream>
#include <map>

void memory_model_sct::
operator()(symex_target_equationt &equation, message_handlert &message_handler)
{
  messaget log{message_handler};
  log.statistics() << "Adding SC constraints" << messaget::eom;

  // Not with --datarace: the Deagle solvers' race propagation reads the
  // virtual events as accesses of their own and reported races on race-free
  // programs (parallel-parallel-sum-2.wvr: a race between the virtual cells
  // of a read and a store); Deagle's array races are not reliable anyway
  // (they miss write-write races). Data races keep the plain encoding.
  if(hybrid_array_rf && use_deagle && !enable_datarace)
    virtual_cells(equation, message_handler);

  build_event_lists(equation, message_handler);
  build_clock_type();

  // --round-clock R: a clock is a round, 0..R-1. The clock type has
  // address_bits(R) bits, so without this a clock could reach the next power
  // of two (R = 19: rounds up to 31), more rounds than asked for, and every
  // per-round encoding (race slots, round values) paid for them.
  // LAZYPO_ROUND_CLOCK_UNBOUNDED keeps the old range, for comparison.
  // Applied under --datarace only: there it shrinks the race slots (1228
  // no-data-race tasks: faster on 126, slower on 9, no answer changed); on
  // the 158 long proofs it cost about 5% (more constraints, no fewer
  // clauses) and a proof keeps every schedule either way. Also under
  // --clock-por-rf: rounds beyond R are a further copy of every schedule,
  // which the canonicality rules do not remove (one per class needs R).
  if(
    round_clock > 0 && (enable_datarace || clock_por_rf) &&
    round_clock < (std::size_t{1} << to_unsignedbv_type(clock_type).get_width()) &&
    getenv("LAZYPO_ROUND_CLOCK_UNBOUNDED") == nullptr)
  {
    const constant_exprt r = from_integer(round_clock, clock_type);
    for(const auto &n : numbering)
      if(n.first->is_shared_read() || n.first->is_shared_write())
        add_constraint(
          equation,
          binary_relation_exprt(clock(n.first, AX_PROPAGATION), ID_lt, r),
          "round-clock-range", n.first->source);
  }

  if(enable_datarace)
    data_race(equation);

  if(hybrid_array_rf && round_clock > 0 && !use_deagle)
    element_read_from(equation, message_handler);
  if(hybrid_round_values && round_clock > 0 && !use_deagle)
    round_values(equation, message_handler);
  if(hybrid_rf_tree && round_clock > 0 && !use_deagle)
    rf_tree(equation, message_handler);

  read_from(equation);

  write_serialization_external(equation);
  
  program_order(equation);

  if(!use_deagle)
    from_read(equation);

  check_after_rounds(equation);

  clock_partial_order_reduction(equation, message_handler);

  clock_canonical_rf(equation, message_handler);

  // std::cout << "see the equation!\n";
  // equation.output(std::cout);
  // std::cout << "finish seeing!\n";
}

void memory_model_sct::clock_partial_order_reduction(
  symex_target_equationt &equation,
  message_handlert &message_handler)
{
  // --clock-por under --round-clock: each execution is represented with its
  // events in their earliest rounds. Let p be the event of thread t before e
  // in program order. When e is in a later round than p, some event f of
  // another thread that conflicts with e (same address, one of them a write)
  // lies between p and e in the order. Otherwise every event between them
  // commutes with e, and e can move to p's round, right after p: e reads
  // and writes the same values, and so does every other event. Moving an
  // event earlier lowers the sum of the clocks, so repeating it ends, in an
  // equivalent execution that satisfies every constraint here, within the
  // same rounds.
  //
  // Applied only where that argument is immediate: e and p with the same
  // guard (e happens exactly when p does; program order is not guarded, so
  // a p on another path would have a meaningless clock), neither in an
  // atomic section (its events share a clock and move together), e not a
  // spawn. Not under data races: moving e can separate two adjacent
  // conflicting accesses, so races are not preserved (see block_can_race
  // in lazy_po_canonical.cpp for the round-robin case).
  if(!clock_por || round_clock == 0)
    return;
  if(enable_datarace)
    return;

  per_thread_mapt per_thread_map;
  build_per_thread_map(equation, per_thread_map);
  std::size_t constrained = 0;

  for(const auto &thread : per_thread_map)
  {
    event_it previous = equation.SSA_steps.end();
    for(const event_it &e : thread.second)
    {
      if(e->is_memory_barrier())
        continue;
      const event_it p = previous;
      previous = e;
      if(
        p == equation.SSA_steps.end() || e->is_spawn() ||
        p->guard != e->guard || e->atomic_section_id != 0 ||
        p->atomic_section_id != 0)
      {
        continue;
      }

      const auto rec = address_map.find(address(e));
      if(rec == address_map.end())
        continue;
      exprt::operandst reasons;
      const auto add_reasons = [&](const event_listt &others) {
        for(const event_it &f : others)
        {
          if(f->source.thread_nr == e->source.thread_nr)
            continue;
          reasons.push_back(and_exprt(
            f->guard,
            strictly_before(p, f, AX_PROPAGATION),
            strictly_before(f, e, AX_PROPAGATION)));
        }
      };
      add_reasons(rec->second.writes);
      if(e->is_shared_write())
        add_reasons(rec->second.reads);

      add_constraint(
        equation,
        implies_exprt(
          and_exprt(
            e->guard,
            binary_relation_exprt(
              clock(p, AX_PROPAGATION), ID_lt, clock(e, AX_PROPAGATION))),
          disjunction(reasons)),
        "clock-por",
        e->source);
      ++constrained;
    }
  }
  messaget log{message_handler};
  log.statistics() << "clock POR: " << constrained << " events constrained"
                   << messaget::eom;
}

void memory_model_sct::clock_canonical_rf(
  symex_target_equationt &equation,
  message_handlert &message_handler)
{
  // --clock-por-rf: the canonicality rules of the paper (RC, WC-AS, WC-PS,
  // observable-coherence classes (M, oco)) on round clocks, with singleton
  // blocks. Let e be an event of thread t in round r, p the event before it
  // in its thread, in an earlier round: e is delayed past its thread's turn
  // in round r-1. rho = everything up to that turn, the gap = everything
  // after it and before e: threads above t in round r-1, below t in round r.
  // The delay is kept only if moving e to its turn in r-1 would change
  // (M, oco):
  //   RC   e is a read: its source write is in the gap;
  //   AS   e is a write to x: a read of x in the gap reads from a write in
  //        rho (e would come between them);
  //   PS   e is a write to x: a write u to x is in the gap and u or e is
  //        observed by a read outside its atomic section.
  // Under --datarace a block with an access in a candidate race pair is
  // left free: read-from classes do not preserve which accesses are
  // adjacent, so two schedules in one class can differ in a race
  // (block_can_race in lazy_po_canonical.cpp exempts write/write only).
  if(!clock_por_rf || round_clock == 0)
    return;
  // Events in some candidate race pair (for the race exemption). The pairs
  // are those the race check considers, which match accesses through
  // pointers to the same object: an exemption by address (a write that
  // another thread also writes, as block_can_race) missed the race on
  // v[0] in singleton-b.i, where the writes go through the pointer v, and
  // the reduction lost it (FAILED -> SUCCESSFUL).
  std::set<event_it> in_race_pair;
  if(enable_datarace)
    for(const auto &pair : equation.numbered_dataraces)
    {
      in_race_pair.insert(pair.first);
      in_race_pair.insert(pair.second);
    }
  const auto block_can_race = [&](const std::vector<event_it> &block) {
    for(const event_it &a : block)
      if(in_race_pair.count(a))
        return true;
    return false;
  };

  per_thread_mapt per_thread_map;
  build_per_thread_map(equation, per_thread_map);
  const exprt one = from_integer(1, clock_type);

  // observed(w): some read outside w's atomic section reads from w
  std::map<event_it, exprt> observed;
  const auto obs = [&](event_it w) -> exprt {
    auto it = observed.find(w);
    if(it != observed.end())
      return it->second;
    exprt::operandst ops;
    const auto rec = address_map.find(address(w));
    if(rec != address_map.end())
      for(const event_it &rd : rec->second.reads)
      {
        if(w->atomic_section_id != 0 && rd->atomic_section_id == w->atomic_section_id)
          continue;
        const auto c = choice_symbols.find({rd, w});
        if(c != choice_symbols.end())
          ops.push_back(c->second);
      }
    exprt o = disjunction(ops);
    if(ops.size() > 1)
    {
      const symbol_exprt s = nondet_bool_symbol("observed");
      add_constraint(equation, equal_exprt(s, o), "clock-por-rf", w->source);
      o = s;
    }
    return observed.emplace(w, o).first->second;
  };

  // the creation of each thread, when it has exactly one
  std::map<unsigned, event_it> spawn_of;
  std::map<unsigned, std::size_t> spawns;
  for(event_it s = equation.SSA_steps.begin(); s != equation.SSA_steps.end(); ++s)
    if(s->is_spawn())
    {
      spawn_of[s->spawned_thread_nr] = s;
      ++spawns[s->spawned_thread_nr];
    }

  // A thread's first event has no predecessor in its thread. Main's is in
  // round 0: no other thread exists before it, so nothing it could observe
  // or shadow is lost by running it at the start. A spawned thread's first
  // event is delayed past its turn in round r-1, like any event, when its
  // creation -- by a thread of lower number, so before that turn -- is in an
  // earlier round. LAZYPO_NO_FIRST_EVENT turns both off, for comparison.
  static const bool first_event_rule =
    getenv("LAZYPO_NO_FIRST_EVENT") == nullptr;
  std::size_t constrained = 0, capped = 0, first_events = 0, race_free = 0;
  for(const auto &thread : per_thread_map)
  {
    const unsigned t = thread.first;
    // The thread's events in blocks (the paper's atomic blocks): the events
    // of one atomic section, which share a clock and move together, or one
    // event. pthread_create and pthread_join are atomic sections, so without
    // blocks every thread creation and join -- and the first event of every
    // created thread -- was left free.
    std::vector<std::vector<event_it>> blocks;
    for(const event_it &e : thread.second)
    {
      if(e->is_memory_barrier())
        continue;
      if(
        !blocks.empty() && e->atomic_section_id != 0 &&
        blocks.back().front()->atomic_section_id == e->atomic_section_id)
      {
        blocks.back().push_back(e);
      }
      else
        blocks.push_back({e});
    }
    if(blocks.empty())
      continue;

    if(first_event_rule && t == 0)
    {
      const event_it e = blocks.front().front();
      add_constraint(
        equation,
        implies_exprt(
          e->guard,
          equal_exprt(clock(e, AX_PROPAGATION), from_integer(0, clock_type))),
        "clock-por-rf",
        e->source);
      ++first_events;
    }

    event_it previous = equation.SSA_steps.end();
    if(first_event_rule && t != 0)
    {
      const auto s = spawn_of.find(t);
      if(
        s != spawn_of.end() && spawns[t] == 1 &&
        s->second->source.thread_nr < t)
      {
        previous = s->second;
      }
    }

    for(const auto &block : blocks)
    {
      const event_it e = block.front();
      const event_it p = previous;
      previous = block.back();
      if(p == equation.SSA_steps.end())
        continue;
      // The rule places e right after p: when p is in a candidate race
      // pair, that placement can fill the gap the race needs after p, so
      // e is left free too (atomic-qual-control-int.c: the race on x was
      // lost with only the racing blocks left free).
      if(
        enable_datarace && (block_can_race(block) || in_race_pair.count(p)))
      {
        ++race_free;
        continue;
      }
      const bool after_spawn = p->is_spawn() && p->spawned_thread_nr == t;
      // p and e on different paths: the rule applies when both happen, and
      // then p is e's predecessor in the execution, since no block lies
      // between them in the thread (LAZYPO_SAME_GUARD_ONLY: the old skip)
      static const bool same_guard_only =
        getenv("LAZYPO_SAME_GUARD_ONLY") != nullptr;
      if(same_guard_only && p->guard != e->guard && !after_spawn)
        continue;
      const std::size_t section = e->atomic_section_id;
      // f moves with the block: witnesses must lie outside it
      const auto inside = [&](event_it f) {
        return section != 0 && f->atomic_section_id == section &&
               f->source.thread_nr == t;
      };
      const exprt ce = clock(e, AX_PROPAGATION);
      const exprt ce_1 = minus_exprt(ce, one);
      // f (another thread) lies in the gap / in rho, given clock(e) >= 1
      const auto in_gap = [&](event_it f) -> exprt {
        const exprt cf = clock(f, AX_PROPAGATION);
        return f->source.thread_nr > t ? exprt(equal_exprt(cf, ce_1))
                                       : exprt(equal_exprt(cf, ce));
      };
      const auto in_rho = [&](event_it f) -> exprt {
        if(f->source.thread_nr == t)
          return numbering.at(f) < numbering.at(e) ? exprt(true_exprt{})
                                                    : exprt(false_exprt{});
        const exprt cf = clock(f, AX_PROPAGATION);
        exprt before_turn = binary_relation_exprt(cf, ID_lt, ce_1);
        if(f->source.thread_nr < t)
          return or_exprt(before_turn, equal_exprt(cf, ce_1));
        return before_turn;
      };

      exprt::operandst why;
      bool too_large = false;
      for(const event_it &a : block)
      {
        if(!a->is_shared_read() && !a->is_shared_write())
          continue;
        const auto rec = address_map.find(address(a));
        if(rec == address_map.end())
          continue;
        if(a->is_shared_read())
        {
          for(const event_it &w : rec->second.writes) // RC
          {
            if(w->source.thread_nr == t || inside(w))
              continue;
            const auto c = choice_symbols.find({a, w});
            if(c != choice_symbols.end())
              why.push_back(and_exprt(a->guard, c->second, in_gap(w)));
          }
          continue;
        }
        const auto &reads = rec->second.reads;
        const auto &writes = rec->second.writes;
        if(reads.size() * writes.size() > 4096)
        {
          too_large = true; // too large to encode: no constraint, no pruning
          break;
        }
        for(const event_it &rd : reads) // AS
        {
          if(rd->source.thread_nr == t || inside(rd))
            continue;
          exprt::operandst from_rho;
          for(const event_it &w2 : writes)
          {
            if(w2 == a)
              continue;
            const auto c = choice_symbols.find({rd, w2});
            if(c != choice_symbols.end())
              from_rho.push_back(and_exprt(c->second, in_rho(w2)));
          }
          if(!from_rho.empty())
            why.push_back(and_exprt(
              a->guard, rd->guard, in_gap(rd), disjunction(from_rho)));
        }
        const exprt obs_a = obs(a);
        for(const event_it &u : writes) // PS
        {
          if(u == a || u->source.thread_nr == t || inside(u))
            continue;
          why.push_back(and_exprt(
            a->guard, u->guard, in_gap(u), or_exprt(obs(u), obs_a)));
        }
      }
      if(too_large)
      {
        ++capped;
        continue;
      }

      add_constraint(
        equation,
        implies_exprt(
          and_exprt(
            e->guard,
            p->guard == e->guard ? exprt(true_exprt{}) : exprt(p->guard),
            binary_relation_exprt(clock(p, AX_PROPAGATION), ID_lt, ce)),
          disjunction(why)),
        "clock-por-rf",
        e->source);
      ++constrained;
      if(after_spawn)
        ++first_events;
    }
  }
  messaget log{message_handler};
  log.statistics() << "clock POR (rf classes): " << constrained
                   << " events constrained, " << capped
                   << " left free (too many accesses), " << first_events
                   << " first events, " << race_free
                   << " left free (can race)" << messaget::eom;
}

void memory_model_sct::check_after_rounds(symex_target_equationt &equation)
{
  // LAZYPO_CHECK_AFTER=K under --round-clock R > K (as in lazy_pot): every
  // execution of at most K rounds was shown free of violations at the same
  // unwinding. An assertion whose thread made its last clocked access
  // before it in a round below K ends an execution prefix made of the events
  // up to that access, all in rounds below K: a K-round execution prefix,
  // already checked. So the assertion is checked only when that access is in
  // round K or later. An assertion with no clocked access before it in its
  // thread is always checked.
  const std::size_t k = check_after_from_environment();
  if(round_clock == 0 || k == 0 || k >= round_clock)
    return;
  const constant_exprt k_expr = from_integer(k, clock_type);
  std::map<unsigned, event_it> last_access;
  for(auto it = equation.SSA_steps.begin(); it != equation.SSA_steps.end();
      ++it)
  {
    // a memory barrier is numbered but has no clock: it is not an access
    if(it->is_shared_read() || it->is_shared_write() || it->is_spawn())
    {
      if(numbering.find(event_it(it)) != numbering.end())
        last_access[it->source.thread_nr] = event_it(it);
    }
    else if(it->is_assert())
    {
      const auto last = last_access.find(it->source.thread_nr);
      if(last == last_access.end())
        continue;
      it->cond_expr = or_exprt(
        binary_relation_exprt(clock(last->second, AX_PROPAGATION), ID_lt, k_expr),
        it->cond_expr);
    }
  }
}

exprt memory_model_sct::before(event_it e1, event_it e2)
{
  return partial_order_concurrencyt::before(
    e1, e2, AX_PROPAGATION);
}

bool memory_model_sct::program_order_is_relaxed(
  partial_order_concurrencyt::event_it e1,
  partial_order_concurrencyt::event_it e2) const
{
  PRECONDITION(e1->is_shared_read() || e1->is_shared_write());
  PRECONDITION(e2->is_shared_read() || e2->is_shared_write());

  return false;
}

void memory_model_sct::thread_spawn(
  symex_target_equationt &equation,
  const per_thread_mapt &per_thread_map)
{
  // thread spawn: the spawn precedes the first
  // instruction of the new thread in program order

  // The spawn step names the thread it creates. Under
  // --merge-exclusive-threads (symex_start_thread) creations on paths that
  // exclude each other share one thread: each of them precedes the thread
  // only when it happens, otherwise the unexecuted spawn, still ordered in
  // its parent's program order, would push the thread after parent events
  // of the other path.
  std::map<std::size_t, std::size_t> spawns_of;
  for(const auto &step : equation.SSA_steps)
    if(step.is_spawn())
      ++spawns_of[step.spawned_thread_nr];

  for(eventst::const_iterator
      e_it=equation.SSA_steps.begin();
      e_it!=equation.SSA_steps.end();
      e_it++)
  {
    if(e_it->is_spawn())
    {
      per_thread_mapt::const_iterator next_thread=
        per_thread_map.find(e_it->spawned_thread_nr);
      if(next_thread==per_thread_map.end())
        continue;
      const bool merged = spawns_of[e_it->spawned_thread_nr] > 1;

      // add a constraint for all events,
      // considering regression/cbmc-concurrency/pthread_create_tso1
      for(event_listt::const_iterator
          n_it=next_thread->second.begin();
          n_it!=next_thread->second.end();
          n_it++)
      {
        if(!(*n_it)->is_memory_barrier())
        {
          if(use_deagle)
            add_oc_edge(equation, e_it, *n_it, is_apo(e_it, *n_it) ? "apo" : "po", true_exprt());
          else if(merged)
            add_constraint(
              equation,
              implies_exprt(e_it->guard, before(e_it, *n_it)),
              "thread-spawn",
              e_it->source);
          else
            add_constraint(equation, before(e_it, *n_it), "thread-spawn", e_it->source);
        }
      }
    }
  }
}

#if 0
void memory_model_sct::thread_spawn(
  symex_target_equationt &equation,
  const per_thread_mapt &per_thread_map)
{
  // thread spawn: the spawn precedes the first
  // instruction of the new thread in program order

  unsigned next_thread_id=0;
  for(eventst::const_iterator
      e_it=equation.SSA_steps.begin();
      e_it!=equation.SSA_steps.end();
      e_it++)
  {
    if(is_spawn(e_it))
    {
      per_thread_mapt::const_iterator next_thread=
        per_thread_map.find(++next_thread_id);
      if(next_thread==per_thread_map.end())
        continue;

      // For SC and several weaker memory models a memory barrier
      // at the beginning of a thread can simply be ignored, because
      // we enforce program order in the thread-spawn constraint
      // anyway. Memory models with cumulative memory barriers
      // require explicit handling of these.
      event_listt::const_iterator n_it=next_thread->second.begin();
      for( ;
          n_it!=next_thread->second.end() &&
          (*n_it)->is_memory_barrier();
          ++n_it)
      {
      }

      if(n_it!=next_thread->second.end())
        add_constraint(
          equation,
          before(e_it, *n_it),
          "thread-spawn",
          e_it->source);
    }
  }
}
#endif

void memory_model_sct::program_order(
  symex_target_equationt &equation)
{
  per_thread_mapt per_thread_map;
  build_per_thread_map(equation, per_thread_map);

  thread_spawn(equation, per_thread_map);

  if(use_deagle)
    build_guard_map_write(equation);

  std::set<std::pair<std::string, std::string>> apo_set;
  equation.build_array_update_set(apo_set);
  equation.build_same_pointer_set(apo_set);
  equation.build_same_line_atomic_set(ns, apo_set);

  // iterate over threads

  for(per_thread_mapt::const_iterator
      t_it=per_thread_map.begin();
      t_it!=per_thread_map.end();
      t_it++)
  {
    const event_listt &events=t_it->second;

    // iterate over relevant events in the thread

    event_it previous=equation.SSA_steps.end();

    for(event_listt::const_iterator
        e_it=events.begin();
        e_it!=events.end();
        e_it++)
    {
      if((*e_it)->is_memory_barrier())
         continue;

      if(previous==equation.SSA_steps.end())
      {
        // first one?
        previous=*e_it;
        continue;
      }

      if(use_deagle)
        add_oc_edge(equation, previous, *e_it, is_apo(apo_set, previous, *e_it) ? "apo" : "po", true_exprt());
      else
        add_constraint(equation, before(previous, *e_it), "po", (*e_it)->source);

      previous=*e_it;
    }
  }
}

void memory_model_sct::write_serialization_external(
  symex_target_equationt &equation)
{
  for(auto a_it=address_map.begin(); a_it!=address_map.end(); a_it++)
  {
    const a_rect &a_rec=a_it->second;

    // round_values and rf_tree order these writes by their round clocks
    if(
      round_value_addresses.count(a_it->first) != 0 ||
      rf_tree_addresses.count(a_it->first) != 0)
      continue;

    // This is quadratic in the number of writes
    // per address. Perhaps some better encoding
    // based on 'places'?
    for(auto w_it1=a_rec.writes.begin(); w_it1!=a_rec.writes.end(); ++w_it1)
    {
      auto next=w_it1;
      ++next;

      for(auto w_it2=next; w_it2!=a_rec.writes.end(); ++w_it2)
      {
        // ws is a total order, no two elements have the same rank
        // s -> w_evt1 before w_evt2; !s -> w_evt2 before w_evt1

        bool can12 = !(assume_local_consistency && po(*w_it2, *w_it1));
        bool can21 = !(assume_local_consistency && po(*w_it1, *w_it2));
        if((*w_it1)->is_init())
          can21 = false;
        if((*w_it2)->is_init())
          can12 = false;

        if(can12 && can21)
        {
          symbol_exprt s12=nondet_bool_symbol("ws");
          symbol_exprt s21=nondet_bool_symbol("ws");

          add_constraint(equation, equal_exprt(or_exprt(s12, s21), and_exprt((*w_it1)->guard, (*w_it2)->guard)), "ws-some", (*w_it1)->source);
          // add_constraint(equation, not_exprt(and_exprt(s12, s21)), "ws-only-one", (*w_it1)->source);
          if(use_deagle)
          {
            add_oc_edge(equation, *w_it1, *w_it2, "ws", s12);
            add_oc_edge(equation, *w_it2, *w_it1, "ws", s21);
          }
          else
          {
            add_constraint(equation, implies_exprt(s12, before(*w_it1, *w_it2)), "ws", (*w_it1)->source);
            add_constraint(equation, implies_exprt(s21, before(*w_it2, *w_it1)), "ws", (*w_it1)->source);
          }
        }
        else if(can12)
        {
          symbol_exprt s12=nondet_bool_symbol("ws");
          add_constraint(equation, equal_exprt(s12, and_exprt((*w_it1)->guard, (*w_it2)->guard)), "ws-some", (*w_it1)->source);
          if(use_deagle)
            add_oc_edge(equation, *w_it1, *w_it2, "ws", s12);
          else
            add_constraint(equation, implies_exprt(s12, before(*w_it1, *w_it2)), "ws", (*w_it1)->source);
        }
        else if(can21)
        {
          symbol_exprt s21=nondet_bool_symbol("ws");
          add_constraint(equation, equal_exprt(s21, and_exprt((*w_it2)->guard, (*w_it1)->guard)), "ws-some", (*w_it1)->source);
          if(use_deagle)
            add_oc_edge(equation, *w_it2, *w_it1, "ws", s21);
          else
            add_constraint(equation, implies_exprt(s21, before(*w_it2, *w_it1)), "ws", (*w_it1)->source);
        }
        else
          std::cout << "WARNING: either " << id(*w_it1) << " or " << id(*w_it2) << " cannot coherence before each other.\n";
      }
    }
  }

  // for(address_mapt::const_iterator
  //     a_it=address_map.begin();
  //     a_it!=address_map.end();
  //     a_it++)
  // {
  //   const a_rect &a_rec=a_it->second;

  //   // This is quadratic in the number of writes
  //   // per address. Perhaps some better encoding
  //   // based on 'places'?
  //   for(event_listt::const_iterator
  //       w_it1=a_rec.writes.begin();
  //       w_it1!=a_rec.writes.end();
  //       ++w_it1)
  //   {
  //     event_listt::const_iterator next=w_it1;
  //     ++next;

  //     for(event_listt::const_iterator w_it2=next;
  //         w_it2!=a_rec.writes.end();
  //         ++w_it2)
  //     {
  //       // external?
  //       if((*w_it1)->source.thread_nr==
  //          (*w_it2)->source.thread_nr)
  //         continue;

  //       // ws is a total order, no two elements have the same rank
  //       // s -> w_evt1 before w_evt2; !s -> w_evt2 before w_evt1

  //       symbol_exprt s=nondet_bool_symbol("ws-ext");

  //       // write-to-write edge
  //       add_constraint(
  //         equation,
  //         implies_exprt(s, before(*w_it1, *w_it2)),
  //         "ws-ext",
  //         (*w_it1)->source);

  //       add_constraint(
  //         equation,
  //         implies_exprt(not_exprt(s), before(*w_it2, *w_it1)),
  //         "ws-ext",
  //         (*w_it1)->source);
  //     }
  //   }
  // }
}

void memory_model_sct::from_read(symex_target_equationt &equation)
{
  // from-read: (w', w) in ws and (w', r) in rf -> (r, w) in fr

  for(address_mapt::const_iterator
      a_it=address_map.begin();
      a_it!=address_map.end();
      a_it++)
  {
    const a_rect &a_rec=a_it->second;
    std::size_t fr_count = 0;

    // This is quadratic in the number of writes per address.
    for(event_listt::const_iterator
        w_prime=a_rec.writes.begin();
        w_prime!=a_rec.writes.end();
        ++w_prime)
    {
      event_listt::const_iterator next=w_prime;
      ++next;

      for(event_listt::const_iterator w=next;
          w!=a_rec.writes.end();
          ++w)
      {
        exprt ws1, ws2;

        if(po(*w_prime, *w) &&
           !program_order_is_relaxed(*w_prime, *w))
        {
          ws1=true_exprt();
          ws2=false_exprt();
        }
        else if(po(*w, *w_prime) &&
                !program_order_is_relaxed(*w, *w_prime))
        {
          ws1=false_exprt();
          ws2=true_exprt();
        }
        else
        {
          ws1=before(*w_prime, *w);
          ws2=before(*w, *w_prime);
        }

        // smells like cubic
        for(choice_symbolst::const_iterator
            c_it=choice_symbols.begin();
            c_it!=choice_symbols.end();
            c_it++)
        {
          event_it r=c_it->first.first;
          exprt rf=c_it->second;
          exprt cond;
          cond.make_nil();

          if(c_it->first.second==*w_prime && !ws1.is_false())
          {
            exprt fr=before(r, *w);

            // the guard of w_prime follows from rf; with rfi
            // optimisation such as the previous write_symbol_primed
            // it would even be wrong to add this guard
            cond=
              implies_exprt(
                and_exprt(r->guard, (*w)->guard, ws1, rf),
                fr);
          }
          else if(c_it->first.second==*w && !ws2.is_false())
          {
            exprt fr=before(r, *w_prime);

            // the guard of w follows from rf; with rfi
            // optimisation such as the previous write_symbol_primed
            // it would even be wrong to add this guard
            cond=
              implies_exprt(
                and_exprt(r->guard, (*w_prime)->guard, ws2, rf),
                fr);
          }

          // LAZYPO_NO_FROM_READ (measurement only, unsound): count the
          // constraints but do not add them, to measure their share
          if(cond.is_not_nil())
          {
            if(getenv("LAZYPO_NO_FROM_READ") == nullptr)
              add_constraint(equation,
                cond, "fr", r->source);
            ++fr_count;
          }
        }
      }
    }
    // LAZYPO_FR_STATS: the number of from-read constraints per object
    if(getenv("LAZYPO_FR_STATS") != nullptr)
      std::cout << "From-read " << a_it->first << ": " << a_rec.reads.size()
                << "R/" << a_rec.writes.size() << "W, " << fr_count
                << " constraints\n";
  }
}
