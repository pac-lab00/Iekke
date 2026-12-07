/*******************************************************************\

Module: Memory model for partial order concurrency

Author: Michael Tautschnig, michael.tautschnig@cs.ox.ac.uk

\*******************************************************************/

/// \file
/// Memory model for partial order concurrency

#include "memory_model.h"

#include "cs_reduction.h"

#include <algorithm>
#include <cstdlib>
#include <functional>
#include <iostream>

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/std_expr.h>

memory_model_baset::memory_model_baset(const namespacet &_ns)
  : partial_order_concurrencyt(_ns), use_deagle(false), enable_datarace(false), enable_deadlock(false), var_cnt(0)
{
}

memory_model_baset::~memory_model_baset()
{
}

symbol_exprt memory_model_baset::nondet_bool_symbol(const std::string &prefix)
{
  return symbol_exprt(
    "memory_model::choice_" + prefix + std::to_string(var_cnt++), bool_typet());
}

bool memory_model_baset::po(event_it e1, event_it e2)
{
  // within same thread
  if(e1->source.thread_nr == e2->source.thread_nr)
    return numbering[e1] < numbering[e2];
  else
  {
    // in general un-ordered, with exception of thread-spawning
    return false;
  }
}

bool rf_prune_enabled()
{
  static const bool on = getenv("LAZYPO_RF_PRUNE") != nullptr;
  return on;
}

memory_model_baset::rf_statst &memory_model_baset::rf_stats()
{
  static rf_statst stats;
  return stats;
}

void memory_model_baset::read_from(symex_target_equationt &equation)
{
  // We iterate over all the reads, and
  // make them match at least one
  // (internal or external) write.

  // IEKKE_HB_PROBE (measurement only, changes nothing): how many read-from
  // candidates (r,w) a static happens-before over program order and spawn
  // edges rules out. L1: r HB w. L2: w HB w' HB r with w' to the same address
  // and certain when r happens (guard true or w' in the read's thread with
  // no guard). Joins not modelled yet: a lower bound.
  // cut[c][p]: events of thread p numbered below it happen before every
  // event of thread c (spawn chain). Used by IEKKE_HB_PROBE and IEKKE_HB_LEMMA.
  static const bool hb_lemma = getenv("IEKKE_HB_LEMMA") != nullptr;
  std::map<unsigned, std::map<unsigned, unsigned>> cut;
  if(
    hb_lemma || getenv("IEKKE_HB_PROBE") != nullptr ||
    getenv("IEKKE_CORR") != nullptr)
    for(auto it = equation.SSA_steps.begin(); it != equation.SSA_steps.end(); ++it)
      if(it->is_spawn())
      {
        // Under --merge-exclusive-threads one thread has several spawns on
        // paths that exclude each other: keep, per thread, the smallest
        // cut over them. An event below the smallest spawn precedes the
        // spawn that happens (common prefix, or before it on its own path);
        // one between two spawns may run after the one that happens.
        const unsigned p = it->source.thread_nr, c = it->spawned_thread_nr;
        std::map<unsigned, unsigned> m = cut[p];
        m[p] = numbering.count(it) ? numbering[it] : 0;
        const auto old = cut.find(c);
        if(old != cut.end())
          for(auto &x : m)
          {
            const auto y = old->second.find(x.first);
            x.second = y == old->second.end() ? 0 : std::min(x.second, y->second);
          }
        cut[c] = m;
      }
  const auto hb_rel = [&](event_it a, event_it b) {
    const unsigned ta = a->source.thread_nr, tb = b->source.thread_nr;
    if(ta == tb)
      return numbering[a] < numbering[b];
    const auto c = cut.find(tb);
    if(c == cut.end())
      return false;
    const auto x = c->second.find(ta);
    return x != c->second.end() && numbering[a] < x->second;
  };
  // L2: a write w2 to the same object that happens in every execution where
  // r does, after w and before r, so r never reads from w (SC order).
  const auto overwritten = [&](event_it r, event_it w, const std::vector<event_it> &writes) {
    for(const auto &w2 : writes)
      if(w2 != w && w2->guard.is_true() && hb_rel(w, w2) && hb_rel(w2, r))
        return true;
    return false;
  };
  if(getenv("IEKKE_HB_PROBE") != nullptr)
  {
    const auto hb = hb_rel;
    std::size_t cand = 0, cross = 0, l1 = 0, l2 = 0;
    for(const auto &address : address_map)
      for(const auto &r : address.second.reads)
        for(const auto &w : address.second.writes)
        {
          if(r->source.thread_nr == w->source.thread_nr && po(r, w))
            continue; // already pruned by CBMC
          ++cand;
          const bool x = r->source.thread_nr != w->source.thread_nr;
          if(x)
            ++cross;
          if(hb(r, w))
          {
            ++l1;
            if(getenv("IEKKE_HB_PROBE")[0] == '2')
              std::cerr << "IEKKE_HB_PROBE L1 " << address.first << " r t"
                        << r->source.thread_nr << "#" << numbering[r] << " w t"
                        << w->source.thread_nr << "#" << numbering[w] << "\n";
            continue;
          }
          for(const auto &w2 : address.second.writes)
            if(
              w2 != w && w2->guard.is_true() && hb(w, w2) && hb(w2, r) &&
              (x || w2->source.thread_nr != r->source.thread_nr))
            {
              ++l2;
              break;
            }
        }
    std::cerr << "IEKKE_HB_PROBE candidates " << cand << " cross-thread " << cross
              << " L1 " << l1 << " L2 " << l2 << "\n";
  }

  for(const auto &address : address_map)
  {
    if(
      elementwise_addresses.count(address.first) != 0 ||
      round_value_addresses.count(address.first) != 0 ||
      rf_tree_addresses.count(address.first) != 0)
      continue;
    std::map<event_it, exprt::operandst> lock_w2unlock_rf;
    std::map<event_it, exprt::operandst> lock_w2lock_rf;
    std::set<event_it> lock_w;

    for(const auto &read_event : address.second.reads)
    {
      exprt::operandst rf_choice_symbols;
      rf_choice_symbols.reserve(address.second.writes.size());

      // LAZYPO_RF_PRUNE: a write w of the read's thread before a write s of
      // the same thread that comes before the read and certainly happens when
      // the read does (s's guard conjuncts are among the read's) is never
      // the latest write the read sees: s is later in SC order. Exact.
      const event_it *superseding = nullptr;
      if(rf_prune_enabled())
      {
        const auto conjuncts = [](const exprt &g) {
          std::set<exprt> c;
          std::vector<const exprt *> todo{&g};
          while(!todo.empty())
          {
            const exprt *e = todo.back();
            todo.pop_back();
            if(e->id() == ID_and)
              for(const auto &op : e->operands())
                todo.push_back(&op);
            else if(!e->is_true())
              c.insert(*e);
          }
          return c;
        };
        const std::set<exprt> read_guard = conjuncts(read_event->guard);
        for(const auto &w : address.second.writes)
        {
          if(
            w->source.thread_nr != read_event->source.thread_nr ||
            !po(w, read_event))
            continue;
          if(superseding != nullptr && !po(*superseding, w))
            continue;
          bool certain = true;
          for(const auto &c : conjuncts(w->guard))
            if(read_guard.count(c) == 0)
            {
              certain = false;
              break;
            }
          if(certain)
            superseding = &w;
        }
      }

      // this is quadratic in #events per address
      for(const auto &write_event : address.second.writes)
      {
        // rf cannot contradict program order
        if(assume_local_consistency && po(read_event, write_event))
          continue;
        ++rf_stats().candidates;
        if(
          superseding != nullptr &&
          write_event->source.thread_nr == read_event->source.thread_nr &&
          po(write_event, *superseding))
        {
          ++rf_stats().pruned;
          continue;
        }

        rf_choice_symbols.push_back(register_read_from_choice_symbol(
          read_event, write_event, equation));
        if(
          hb_lemma &&
          overwritten(read_event, write_event, address.second.writes))
          add_constraint(
            equation,
            not_exprt{rf_choice_symbols.back()},
            "hb lemma",
            read_event->source);
        
        // __WP_ADD_BEGIN__ for deadlock
        if (enable_deadlock) {
          if (id2string(write_event->source.function_id) == "pthread_mutex_lock") 
          {
            lock_w.insert(write_event);

            if (id2string(read_event->source.function_id) == "pthread_mutex_unlock")
              lock_w2unlock_rf[write_event].push_back(rf_choice_symbols.back());
            
            if (id2string(read_event->source.function_id) == "pthread_mutex_lock")
              lock_w2lock_rf[write_event].push_back(rf_choice_symbols.back());
          }
        }
        // __WP_ADD_END__ for deadlock
      }

      // uninitialised global symbol like symex_dynamic::dynamic_object*
      // or *$object
      if(!rf_choice_symbols.empty())
      {
        // Add the read's guard, each of the writes' guards is implied
        // by each entry in rf_some

        // __SZH_ADD_BEGIN__ add dirty
        exprt rf_some_cond;
        if(equation.read_dirties.find(read_event) != equation.read_dirties.end())
          rf_some_cond = and_exprt(read_event->guard, not_exprt(equation.read_dirties[read_event]));
        else
          rf_some_cond = read_event->guard;

        add_constraint(
          equation,
          implies_exprt{rf_some_cond, disjunction(rf_choice_symbols)},
          "rf-undirty-some",
          read_event->source);
        // __SZH_ADD_END__

        // add_constraint(
        //   equation,
        //   implies_exprt{read_event->guard, disjunction(rf_choice_symbols)},
        //   "rf-some",
        //   read_event->source);
      }
    }

    // __WP_ADD_BEGIN__ for deadlock
    if (enable_deadlock) {
      std::cout << "Add the lock-read-from exclusive constraints!\n";
      for(auto& write_event: lock_w)
      {
        add_constraint(
          equation,
          implies_exprt{disjunction(lock_w2unlock_rf[write_event]), not_exprt(disjunction(lock_w2lock_rf[write_event]))},
          "rf-lock-exclusive",
          write_event->source);
      }
    }
    // __WP_ADD_END__ for deadlock
  }
  // IEKKE_CORR=probe|lemma: read-read coherence. r1 before r2 in one
  // thread, same object, w2 statically before w: r1 reading w and r2
  // reading w2 is impossible (r2 would come before w, w before r1).
  // Clause: not rf(r1,w) or not rf(r2,w2). Proof: iekke-proofs/HBLemma.lean
  // lemma_CoRR and hb_lemma_proof.md. "probe" only counts.
  if(const char *corr = getenv("IEKKE_CORR"))
  {
    const bool emit = std::string(corr) == "lemma";
    std::size_t pairs = 0, lemmas = 0;
    // IEKKE_CORR_CAP: most lemmas emitted (default 200000)
    const char *cap_env = getenv("IEKKE_CORR_CAP");
    const std::size_t corr_cap =
      cap_env != nullptr ? std::stoul(cap_env) : 200000;
    for(const auto &address : address_map)
      for(const auto &r1 : address.second.reads)
      {
        // Only the next read of the same object in the same thread: the
        // lemmas of all pairs grow with reads^2 * writes^2 (1.4 million on
        // barrier-monitor, out of memory at 6 GB). A subset of implied
        // lemmas is still sound.
        event_it r2 = equation.SSA_steps.end();
        for(const auto &r : address.second.reads)
          if(
            r != r1 && r->source.thread_nr == r1->source.thread_nr &&
            hb_rel(r1, r) &&
            (r2 == equation.SSA_steps.end() || numbering[r] < numbering[r2]))
            r2 = r;
        if(r2 == equation.SSA_steps.end())
          continue;
        {
          ++pairs;
          for(const auto &w : address.second.writes)
          {
            const auto s1 = choice_symbols.find({r1, w});
            if(s1 == choice_symbols.end())
              continue;
            for(const auto &w2 : address.second.writes)
            {
              if(w2 == w || !hb_rel(w2, w))
                continue;
              const auto s2 = choice_symbols.find({r2, w2});
              if(s2 == choice_symbols.end())
                continue;
              ++lemmas;
              if(emit && lemmas <= corr_cap)
                add_constraint(
                  equation,
                  or_exprt{not_exprt{s1->second}, not_exprt{s2->second}},
                  "corr lemma",
                  r2->source);
            }
          }
        }
      }
    std::cerr << "IEKKE_CORR read pairs " << pairs << " lemmas " << lemmas
              << (emit ? " emitted" : " counted") << "\n";
  }
  // IEKKE_RMW=probe|lemma: two atomic read-modify-write steps never read the
  // same write (the second one would see the first one's write). An RMW
  // read is a read with a write to the same object in the same atomic
  // section after it and with the same guard (lock acquisition,
  // test-and-set; a CAS writing only on success is excluded). Clause per
  // write w and RMW reads r1 != r2: not rf(r1,w) or not rf(r2,w).
  // Proof: iekke-proofs/rmw_lemma_proof.md. "probe" only counts.
  if(const char *rmw = getenv("IEKKE_RMW"))
  {
    const bool emit = std::string(rmw) == "lemma";
    std::size_t rmw_reads = 0, lemmas = 0;
    const char *cap_env = getenv("IEKKE_RMW_CAP");
    const std::size_t rmw_cap =
      cap_env != nullptr ? std::stoul(cap_env) : 200000;
    for(const auto &address : address_map)
    {
      std::vector<event_it> rs;
      for(const auto &r : address.second.reads)
        for(const auto &w : address.second.writes)
          if(
            is_apo(r, w) && r->source.thread_nr == w->source.thread_nr &&
            numbering[r] < numbering[w] && r->guard == w->guard)
          {
            rs.push_back(r);
            break;
          }
      rmw_reads += rs.size();
      for(const auto &w : address.second.writes)
        for(std::size_t i = 0; i < rs.size(); ++i)
        {
          const auto s1 = choice_symbols.find({rs[i], w});
          if(s1 == choice_symbols.end())
            continue;
          for(std::size_t j = i + 1; j < rs.size(); ++j)
          {
            const auto s2 = choice_symbols.find({rs[j], w});
            if(s2 == choice_symbols.end())
              continue;
            ++lemmas;
            if(emit && lemmas <= rmw_cap)
              add_constraint(
                equation,
                or_exprt{not_exprt{s1->second}, not_exprt{s2->second}},
                "rmw lemma",
                rs[j]->source);
          }
        }
    }
    std::cerr << "IEKKE_RMW rmw reads " << rmw_reads << " lemmas " << lemmas
              << (emit ? " emitted" : " counted") << "\n";
  }
  // LAZYPO_RF_STATS: read-from candidates and how many the pruning removed
  if(getenv("LAZYPO_RF_STATS") != nullptr)
    std::cout << "Read-from candidates: " << rf_stats().candidates
              << ", pruned " << rf_stats().pruned << "\n";
}

symbol_exprt memory_model_baset::register_read_from_choice_symbol(
  const event_it &r,
  const event_it &w,
  symex_target_equationt &equation)
{
  symbol_exprt s = nondet_bool_symbol("rf");

  // record the symbol
  choice_symbols.emplace(std::make_pair(r, w), s);

  // __SZH_ADD_BEGIN__ : completely different when using deagle
  if(use_deagle)
  {
    add_constraint(
      equation,
      implies_exprt{s, and_exprt{w->guard, r->guard, equal_exprt{r->ssa_lhs, w->ssa_lhs}}},
      "rf",
      r->source);
    add_oc_edge(equation, w, r, "rf", s);
  }
  // __SZH_ADD_END__
  else
  {
    bool is_rfi = w->source.thread_nr == r->source.thread_nr;
    // Uses only the write's guard as precondition, read's guard
    // follows from rf_some
    add_constraint(
      equation,
      // We rely on the fact that there is at least
      // one write event that has guard 'true'.
      implies_exprt{s, and_exprt{w->guard, equal_exprt{r->ssa_lhs, w->ssa_lhs}}},
      is_rfi ? "rfi" : "rf",
      r->source);

    if(!is_rfi)
    {
      // if r reads from w, then w must have happened before r
      add_constraint(
        equation, implies_exprt{s, before(w, r)}, "rf-order", r->source);
    }
  }
  return s;
}

// __SZH_ADD_BEGIN__

#include <iostream>

void memory_model_baset::build_guard_map_write(symex_target_equationt &equation)
{
  for(eventst::const_iterator e_it=equation.SSA_steps.begin(); e_it!=equation.SSA_steps.end(); e_it++)
    if(e_it->is_shared_write())
    {
      equation.oc_guard_map.insert(e_it);
      id_to_guard[id(e_it).c_str()] = e_it->guard;
    }
}

void memory_model_baset::build_guard_map_all(symex_target_equationt &equation)
{
  for(eventst::const_iterator e_it=equation.SSA_steps.begin(); e_it!=equation.SSA_steps.end(); e_it++)
    if(e_it->is_shared_write() || e_it->is_shared_read() || e_it->is_memory_barrier())
    {
      equation.oc_guard_map.insert(e_it);
      id_to_guard[id(e_it).c_str()] = e_it->guard;
    }
}

bool memory_model_baset::is_apo(event_it e1, event_it e2)
{
  return e1->atomic_section_id != 0 && e1->atomic_section_id == e2->atomic_section_id;
}

bool memory_model_baset::is_apo(std::set<std::pair<std::string, std::string>>& array_update_set, event_it e1, event_it e2)
{
  std::string e1_str = id2string(id(e1));
  std::string e2_str = id2string(id(e2));
  if(array_update_set.find(std::make_pair(e1_str, e2_str)) != array_update_set.end())
    return true;
  return is_apo(e1, e2);
}

std::string memory_model_baset::fill_name(const event_it& event)
{
    if(event->is_spawn())
        return "t"+std::to_string(event->source.thread_nr+1)+"$"+ std::to_string(numbering[event])+"$spwnclk";
    else if(event->is_memory_barrier())
        return "t"+std::to_string(event->source.thread_nr+1)+"$"+ std::to_string(numbering[event])+"$fenceclk";
    
    return "t"+std::to_string(event->source.thread_nr+1)+"$"+ std::to_string(numbering[event])+"$unknownclk";
}

std::string memory_model_baset::get_name(event_it e)
{
  std::string e_str = id2string(id(e));
  if(e_str == "")
    e_str = fill_name(e);
  return e_str;
}

void memory_model_baset::add_oc_edge(symex_target_equationt &equation, event_it e1, event_it e2, std::string kind, exprt guard_expr)
{
  add_oc_edge(equation, get_name(e1), get_name(e2), kind, guard_expr);
}

void memory_model_baset::add_oc_edge(symex_target_equationt &equation, std::string e1_str, std::string e2_str, std::string kind, exprt guard_expr)
{
  if(guard_expr == false_exprt())
    return;
  equation.oc_edges.push_back(oc_edget(e1_str, e2_str, kind, guard_expr));
  // std::cout << "add relation: " << e1_str << " " << e2_str << " has " << kind << "\n";
}

void memory_model_baset::add_oc_label(symex_target_equationt &equation, event_it e, std::string label, exprt guard_expr)
{
  add_oc_label(equation, get_name(e), label, guard_expr);
}

void memory_model_baset::add_oc_label(symex_target_equationt &equation, std::string e_str, std::string label, exprt guard_expr)
{
  if(guard_expr == false_exprt())
    return;
  equation.oc_labels.push_back(oc_labelt(e_str, label, guard_expr));

  // std::cout << "add " << label << " label: " << get_name(e) << "\n";
}

void memory_model_baset::add_adjacency(
  symex_target_equationt &equation,
  const symbol_exprt &adj,
  event_it x,
  event_it y,
  const event_listt &shared_events)
{
  // Positions in the total order of the model: under --round-clock two
  // events may share a clock, and their order is then (thread, program
  // order), exactly as before() decides it.
  add_constraint(
    equation,
    implies_exprt(adj, strictly_before(x, y, AX_PROPAGATION)),
    "race-adjacent", x->source);
  // LAZYPO_RACE_RELAX (probe only, may report races that do not exist): no
  // "nothing in between" at all -- an UNSAT answer is still a proof
  if(getenv("LAZYPO_RACE_RELAX") != nullptr)
    return;

  // Under --round-clock (LAZYPO_RACE_NO_SLOTS restores the per-event form,
  // for comparison): an event of a thread u other than
  // x's and y's lies between them exactly when it happens in a slot (round k,
  // thread u) strictly between (round of x, x's thread) and (round of y, y's
  // thread) in the order (round, thread). One literal per slot, "u has an
  // event in round k" (slot_occupied, built once for all pairs), replaces one
  // constraint per event of u, for every pair. The events of x's and y's own
  // threads keep the per-event constraint (program order decides there).
  static const bool slots = getenv("LAZYPO_RACE_NO_SLOTS") == nullptr;
  if(slots && round_clock > 0)
  {
    const unsigned tx = x->source.thread_nr, ty = y->source.thread_nr;
    std::map<unsigned, std::vector<event_it>> events_of;
    for(const auto &e : shared_events)
      if(!e->guard.is_false())
        events_of[e->source.thread_nr].push_back(e);
    const std::size_t width = to_unsignedbv_type(clock_type).get_width();
    // clocks are below round_clock (memory_model_sct::operator()) unless
    // LAZYPO_ROUND_CLOCK_UNBOUNDED
    const std::size_t rounds =
      getenv("LAZYPO_ROUND_CLOCK_UNBOUNDED") == nullptr
        ? std::min(round_clock, std::size_t{1} << width)
        : std::size_t{1} << width;
    const symbol_exprt cx = clock(x, AX_PROPAGATION), cy = clock(y, AX_PROPAGATION);
    for(const auto &te : events_of)
    {
      const unsigned u = te.first;
      if(u == tx || u == ty)
      {
        // Rounds never decrease along a thread, so of x's later events only
        // the first that happens can lie before y, and of y's earlier events
        // only the last that happens can lie after x (events of x's or y's
        // own atomic section are never strictly between). Built once per
        // event: neighbour(e, after) = (exists, clock) of that event.
        // Linear: neighbour(e, after) is e's immediate successor f (in the
        // direction) when f happens, else neighbour(f, after) -- one step
        // per event, shared. Events of e's own atomic section are skipped
        // (never strictly between).
        std::function<std::pair<symbol_exprt, symbol_exprt>(event_it, bool)> neighbour;
        neighbour = [&](event_it e, bool after) -> std::pair<symbol_exprt, symbol_exprt> {
          auto key = std::make_pair(&*e, after);
          auto it = race_neighbour.find(key);
          if(it != race_neighbour.end())
            return it->second;
          // the thread's events in the direction, nearest first
          auto &line = race_thread_line[std::make_pair(e->source.thread_nr, after)];
          if(line.empty())
          {
            line = events_of[e->source.thread_nr];
            std::sort(line.begin(), line.end(), [this, after](event_it a, event_it b) {
              return after ? numbering.at(a) < numbering.at(b)
                           : numbering.at(a) > numbering.at(b);
            });
          }
          // the first event after e in `line` outside e's atomic section.
          // Found by program position, not by identity: under --cs-reduction
          // e itself may be left out of the line (an access that commutes,
          // e.g. a lock-protected one); the search for e then ran off the
          // end, no event of e's thread counted as between x and y, and a
          // pair separated by an unlock and a lock looked adjacent (false
          // race, regression round-clock-cs-reduction-mutex-racefree).
          const auto ne = numbering.at(e);
          std::size_t k = 0;
          while(
            k < line.size() &&
            (after ? numbering.at(line[k]) <= ne
                   : numbering.at(line[k]) >= ne))
            ++k;
          while(
            k < line.size() && e->atomic_section_id != 0 &&
            line[k]->atomic_section_id == e->atomic_section_id)
            ++k;
          // from line[k] on, inclusive: the first that happens -- a chain
          // over the line, one step per event, shared by every e
          std::function<std::pair<symbol_exprt, symbol_exprt>(std::size_t)> from;
          from = [&](std::size_t i) -> std::pair<symbol_exprt, symbol_exprt> {
            auto ckey = std::make_pair(&*line[i], after);
            auto cit = race_from.find(ckey);
            if(cit != race_from.end())
              return cit->second;
            const event_it f = line[i];
            const symbol_exprt fex = nondet_bool_symbol("race_from_ex");
            const symbol_exprt fc(
              id2string(nondet_bool_symbol("race_from_clk").get_identifier()),
              clock_type);
            if(i + 1 >= line.size())
            {
              add_constraint(equation, equal_exprt(fex, f->guard), "race-next", f->source);
              add_constraint(
                equation, implies_exprt(fex, equal_exprt(fc, clock(f, AX_PROPAGATION))),
                "race-next", f->source);
            }
            else
            {
              const auto rest = from(i + 1);
              add_constraint(
                equation, equal_exprt(fex, or_exprt(f->guard, rest.first)),
                "race-next", f->source);
              add_constraint(
                equation,
                implies_exprt(
                  fex,
                  equal_exprt(
                    fc, if_exprt(f->guard, clock(f, AX_PROPAGATION), rest.second))),
                "race-next", f->source);
            }
            return race_from.emplace(ckey, std::make_pair(fex, fc)).first->second;
          };
          std::pair<symbol_exprt, symbol_exprt> result{
            nondet_bool_symbol("race_next_ex"),
            symbol_exprt(
              id2string(nondet_bool_symbol("race_next_clk").get_identifier()),
              clock_type)};
          if(k >= line.size())
            add_constraint(equation, not_exprt(result.first), "race-next", e->source);
          else
            result = from(k);
          return race_neighbour.emplace(key, result).first->second;
        };
        if(u == tx)
        {
          // x's next event, at (nc, tx), must not be before (cy, ty)
          const auto n = neighbour(x, true);
          const exprt before_y = tx < ty
                                   ? exprt{binary_relation_exprt(n.second, ID_le, cy)}
                                   : exprt{binary_relation_exprt(n.second, ID_lt, cy)};
          add_constraint(
            equation, implies_exprt(adj, not_exprt(and_exprt(n.first, before_y))),
            "race-adjacent", x->source);
        }
        if(u == ty)
        {
          // y's previous event, at (pc, ty), must not be after (cx, tx)
          const auto n = neighbour(y, false);
          const exprt after_x = tx < ty
                                  ? exprt{binary_relation_exprt(cx, ID_le, n.second)}
                                  : exprt{binary_relation_exprt(cx, ID_lt, n.second)};
          add_constraint(
            equation, implies_exprt(adj, not_exprt(and_exprt(n.first, after_x))),
            "race-adjacent", x->source);
        }
        continue;
      }
      // LAZYPO_RACE_OWN_ONLY (probe only, may report races that do not
      // exist): no constraints on the other threads' slots
      if(getenv("LAZYPO_RACE_OWN_ONLY") != nullptr)
        continue;
      for(std::size_t k = 0; k < rounds; ++k)
      {
        auto it = slot_occupied.find({k, u});
        if(it == slot_occupied.end())
        {
          exprt::operandst some;
          const constant_exprt kc = from_integer(k, clock_type);
          for(const auto &e : te.second)
            some.push_back(and_exprt(
              e->guard, equal_exprt(clock(e, AX_PROPAGATION), kc)));
          const symbol_exprt o = nondet_bool_symbol("slot_occupied");
          add_constraint(
            equation, equal_exprt(o, disjunction(some)), "race-slot",
            x->source);
          it = slot_occupied.emplace(std::make_pair(k, u), o).first;
        }
        const constant_exprt kc = from_integer(k, clock_type);
        // (cx, tx) < (k, u) < (cy, ty) in the order (round, thread)
        const exprt after_x = tx < u ? exprt{binary_relation_exprt(cx, ID_le, kc)}
                                     : exprt{binary_relation_exprt(cx, ID_lt, kc)};
        const exprt before_y = u < ty ? exprt{binary_relation_exprt(kc, ID_le, cy)}
                                      : exprt{binary_relation_exprt(kc, ID_lt, cy)};
        add_constraint(
          equation,
          implies_exprt(adj, not_exprt(and_exprt(it->second, after_x, before_y))),
          "race-adjacent", x->source);
      }
    }
    return;
  }

  for(const auto &e : shared_events)
  {
    if(e == x || e == y || e->guard.is_false())
      continue;
    exprt between = and_exprt(
      e->guard,
      strictly_before(x, e, AX_PROPAGATION),
      strictly_before(e, y, AX_PROPAGATION));
    add_constraint(
      equation, implies_exprt(adj, not_exprt(between)),
      "race-adjacent", x->source);
  }
}

void memory_model_baset::data_race(symex_target_equationt &equation)
{
  // every shared read and write that carries a clock, except, under
  // --cs-reduction, those that commute with every step of every other
  // thread. Such an event e strictly between x and y does not stop them
  // from being adjacent in an equivalent execution: an event of x's
  // thread moves after y, one of y's thread before x, any other either
  // way, past events of other threads it commutes with, with the same
  // values. Its object is not the racing one: that has a conflict. For a
  // lock-protected object, a release or acquisition of its lock between x
  // and y is itself in the check; otherwise e's thread holds the lock
  // across, so no other thread touches the object there.
  event_listt shared_events;
  if(!use_deagle)
  {
    const cs_reductiont commuting(
      equation.SSA_steps,
      cs_reduction,
      cs_reductiont::prologue_end(equation.SSA_steps));
    std::size_t all = 0;
    for(const auto &a : address_map)
    {
      for(const auto *list : {&a.second.reads, &a.second.writes})
        for(const auto &e : *list)
        {
          ++all;
          if(!commuting.commutes(*e))
            shared_events.push_back(e);

        }
    }
    // Moving a commuting event is bounded by thread creation: one made
    // before a spawn cannot move after the new thread's events, so a
    // spawn between x and y must still block their adjacency, or x
    // before the spawn and y in the new thread look adjacent once the
    // events that used to sit between them are gone. Joins need nothing
    // more: __CPROVER_threads_exited is written and read by different
    // threads, so those accesses never commute and stay. Adding spawns is
    // sound in any case: in an execution where x and y are adjacent
    // nothing lies between them.
    if(cs_reduction != 0)
    {
      for(auto it = equation.SSA_steps.begin(); it != equation.SSA_steps.end();
          ++it)
        if(it->is_spawn())
          shared_events.push_back(it);
      std::cerr << "race-adjacency events: " << shared_events.size()
                << " of " << all << " (with spawns)\n";
    }
  }

  for(int id = 0; id < int(equation.numbered_dataraces.size()); id++)
  {
    auto& race = equation.numbered_dataraces[id];
    auto& first_event = race.first;
    auto& second_event = race.second;

    std::string race_id_str = "race" + std::to_string(id);
    irep_idt race_id(race_id_str);
    symbol_exprt race_var(race_id, bool_typet());

    if(use_deagle)
      add_oc_edge(equation, first_event, second_event, "race", race_var);
    else
    {
      // SC data-race semantics: the two accesses are consecutive in the
      // interleaving, in either order.  adjacent(x, y) means x's clock is
      // below y's and no other shared access that happens has a clock
      // strictly between them.  Events of one atomic section share a clock,
      // so they never lie strictly between.  Ties between unrelated events
      // can always be broken towards adjacency, so this only admits real
      // interleavings.
      // LAZYPO_CHECK_AFTER=K under --round-clock R > K (as in lazy_pot): a
      // race whose later access is in a round below K lies in an execution
      // prefix of K rounds, already shown race-free at the same unwinding.
      const std::size_t k = check_after_from_environment();
      if(round_clock > 0 && k > 0 && k < round_clock)
      {
        const constant_exprt k_expr = from_integer(k, clock_type);
        add_constraint(
          equation,
          implies_exprt(
            race_var,
            or_exprt(
              binary_relation_exprt(
                clock(first_event, AX_PROPAGATION), ID_ge, k_expr),
              binary_relation_exprt(
                clock(second_event, AX_PROPAGATION), ID_ge, k_expr))),
          "race-check-after", first_event->source);
      }
      const symbol_exprt adj_fs = nondet_bool_symbol("adjacent");
      const symbol_exprt adj_sf = nondet_bool_symbol("adjacent");
      add_constraint(
        equation, implies_exprt(race_var, or_exprt(adj_fs, adj_sf)),
        "race", first_event->source);
      add_adjacency(equation, adj_fs, first_event, second_event, shared_events);
      add_adjacency(equation, adj_sf, second_event, first_event, shared_events);
    }
  }

  std::map<symbol_exprt, exprt::operandst> dirty_to_races;
  std::map<symbol_exprt, const symex_targett::sourcet*> dirty_to_source;

  for(int i = 0; i < int(equation.numbered_dataraces.size()); i++)
  {
    auto& race = equation.numbered_dataraces[i];
    auto& first_event = race.first;
    auto& second_event =race.second;

    std::string race_id_str = "race" + std::to_string(i);
    irep_idt race_id(race_id_str);
    symbol_exprt race_var(race_id, bool_typet());

    exprt::operandst dirties;

    if(first_event->is_shared_read())
    {
      if(equation.read_dirties.find(first_event) == equation.read_dirties.end())
        equation.read_dirties[first_event] = symbol_exprt(nondet_bool_symbol("dirty"));
      symbol_exprt& dirty_var = to_symbol_expr(equation.read_dirties[first_event]);
      dirties.push_back(dirty_var);
      dirty_to_races[dirty_var].push_back(race_var);
      dirty_to_source[dirty_var] = &(first_event->source);
    }

    if(second_event->is_shared_read())
    {
      if(equation.read_dirties.find(second_event) == equation.read_dirties.end())
        equation.read_dirties[second_event] = symbol_exprt(nondet_bool_symbol("dirty"));
      symbol_exprt& dirty_var = to_symbol_expr(equation.read_dirties[second_event]);
      dirties.push_back(dirty_var);
      dirty_to_races[dirty_var].push_back(race_var);
      dirty_to_source[dirty_var] = &(second_event->source);
    }

    if(!dirties.empty())
      add_constraint(equation, implies_exprt(race_var, conjunction(dirties)), "race-dirty", first_event->source);
  }

  for(auto& pair : dirty_to_races)
  {
    const symbol_exprt& dirty_var = pair.first;
    auto& races = pair.second;
    add_constraint(equation, implies_exprt(dirty_var, disjunction(races)), "dirty-some", *(dirty_to_source[dirty_var]));
  }

    // std::map<event_it, exprt::operandst> read_to_races;

    // exprt::operandst all_races;

    // event_it any_event;

    // for(auto& datarace_pair: equation.datarace_pairs)
    // {
    //   auto first_event = datarace_pair.first;
    //   auto second_event = datarace_pair.second;

    //   auto e1_str = id2string(id(first_event));
    //   auto e2_str = id2string(id(second_event));
      
    //   symbol_exprt race = symbol_exprt(nondet_bool_symbol("race"));
    //   std::string race_lit = race.get_identifier().c_str();

    //   implies_exprt race_guard(race, and_exprt(first_event->guard, second_event->guard));
    //   add_constraint(equation, race_guard, "race", first_event->source);

    //   if(use_deagle)
    //     add_oc_edge(equation, first_event, second_event, "race", race);
    //   else
    //   {
    //     implies_exprt race_order(race, before(first_event, second_event));
    //     add_constraint(equation, race_order, "race", first_event->source);
    //   }

    //   any_event = first_event;

    //   if(first_event->is_shared_read())
    //   {
    //     read_to_races[first_event].push_back(race);
    //     // if(read_disorders.find(first_event) == read_disorders.end())
    //     //   read_disorders[first_event] = symbol_exprt(nondet_bool_symbol("disorder"));
    //   }

    //   if(second_event->is_shared_read())
    //   {
    //     read_to_races[second_event].push_back(race);
    //     // if(read_disorders.find(second_event) == read_disorders.end())
    //     //   read_disorders[second_event] = symbol_exprt(nondet_bool_symbol("disorder"));
    //   }

    //   all_races.push_back(race);

    //   //if arrays race, we make them access the same index
    //   if(first_event->ssa_lhs.type().id() == ID_array)
    //   {
    //     std::cout << "racing arrays!\n";

    //     exprt first_event_index = array_find_index(equation, first_event);
    //     exprt second_event_index = array_find_index(equation, second_event);

    //     if(first_event_index.type() == second_event_index.type() && first_event_index != nil_exprt())
    //     {
    //       std::cout << "find their indices!!!\n";
    //       //std::cout << "\t" << first_event_index << " \n\t and " << second_event_index << "\n";

    //       implies_exprt race_array_index(race, equal_exprt(first_event_index, second_event_index));
    //       add_constraint(equation, race_array_index, "race", first_event->source);
    //     }
    //   }
    // }

    // //Constraint: race_some
    // if(all_races.empty())
    // {
    //   std::cout << "Error: No race to detect.\n";
    //   std::exit(1);
    // }
    // else
    //   add_constraint(equation, disjunction(all_races), "race_some", any_event->source);

    // //Constraint: disorder_guard
    // for(auto& affected_read : read_disorders)
    // {
    //     auto& read = affected_read.first;
    //     auto& disorder = affected_read.second;

    //     implies_exprt disorder_guard(disorder, read->guard);
    //     add_constraint(equation, disorder_guard, "disorder_guard", read->source);
    // }

    // //Constraint: disorder_some
    // for(auto& affected_read : read_to_races)
    // {
    //     auto& read = affected_read.first;
    //     auto& initial_races = affected_read.second;
    //     exprt races;

    //     if(initial_races.empty())
    //     {
    //         std::cout << "Error: Read " << id2string(id(read)) << " has no races\n";
    //         std::exit(1);
    //     }
    //     else if(initial_races.empty())
    //     {
    //         races = initial_races[0];
    //     }
    //     else
    //     {
    //         races = or_exprt();
    //         races.operands().swap(initial_races);
    //     }

    //     equal_exprt disorder_some(read_disorders[read], races);
    //     add_constraint(equation, disorder_some, "disorder_some", read->source);
    // }
}

#include <algorithm>

void find_indices(
  const exprt &src,
  std::vector<index_exprt> &dest)
{
  if(src.id()==ID_index)
    dest.push_back(to_index_expr(src));
  else
  {
    forall_operands(it, src)
      find_indices(*it, dest);
  }
}

exprt memory_model_baset::array_find_index(symex_target_equationt &equation, event_it event)
{
    exprt event_index = nil_exprt();

    for(auto event_next = event; event_next != equation.SSA_steps.end(); event_next++)
    {
        if(event_next->is_assignment())
        {
            auto& lhs = event_next->ssa_lhs;
            auto& rhs = event_next->ssa_rhs;

            if(rhs.id() != ID_with)
                continue;

            auto& with_original = rhs.op0(); //useless
            auto& with_index = rhs.op1();
            auto& with_new_value = rhs.op2();

            if(event->is_shared_write() && event->ssa_lhs.get_identifier() == lhs.get_identifier())
            {
                event_index = with_index;
            }
            if(event->is_shared_read() && event->ssa_lhs.get_identifier() == to_symbol_expr(with_original).get_identifier())
            {
                std::vector<index_exprt> index_exprs;
                find_indices(with_new_value, index_exprs);
                if(index_exprs.size() == 1)
                {
                    auto& index_expr = index_exprs[0];
                    event_index = index_expr.op1();
                }
            }
        }
    }

    return event_index;
}

void memory_model_baset::build_per_thread_map(
  const symex_target_equationt &equation,
  per_thread_mapt &dest,
  bool skip_init) const
{
  // this orders the events within a thread

  for(eventst::const_iterator
      e_it=equation.SSA_steps.begin();
      e_it!=equation.SSA_steps.end();
      e_it++)
  {
    // concurrency-related?
    if(!e_it->is_shared_read() &&
       !e_it->is_shared_write() &&
       !e_it->is_spawn() &&
       !e_it->is_memory_barrier()) continue;

    if(skip_init && e_it->is_init())
      continue;

    dest[e_it->source.thread_nr].push_back(e_it);
  }
}

void memory_model_baset::build_per_loc_map(
  const symex_target_equationt &equation,
  per_loc_mapt &dest) const
{
  // this orders the events with the same location

  for(eventst::const_iterator
      e_it=equation.SSA_steps.begin();
      e_it!=equation.SSA_steps.end();
      e_it++)
  {
    // concurrency-related?
    if(!e_it->is_shared_read() &&
       !e_it->is_shared_write()) continue;

    auto lhs = e_it->ssa_lhs;
    std::string original_name = remove_level_2(lhs).get_identifier().c_str();

    dest[original_name].push_back(e_it);
  }
}

// __SZH_ADD_END__