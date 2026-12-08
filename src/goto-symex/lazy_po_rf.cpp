/// \file
/// lazy_po: read-from values instead of the per-round write chain
/// (LAZYPO_READ_FROM=1, experiment)
///
/// The round-robin encoding gives a shared variable one link per (round,
/// write): link = (write runs in this round) ? value : previous, and a read
/// takes the link before its position. That costs rounds x writes x bits.
/// In read-from mode a read chooses the write it reads from instead:
///   rf(rd, w)  ->  w before rd,  value(rd) = value(w)
///   rf(rd, w) and w before w2  ->  not (w2 before rd)   (no write in between)
///   rd runs   ->  rf(rd, init) or some rf(rd, w)
/// and rf(rd, init) -> no write before rd. "Before" is the round-robin
/// order: round, then thread, then program order, taken from the schedule's
/// own exec(event, round) literals, so every model is a round-robin schedule
/// of the bound, as with the chain.
///
/// Used only where nothing else reads the chain: not under --por or
/// --datarace (their constraints are written on the chain links), not for
/// objects with an array read-from or index chain, or CPROVER internals.
/// Round-varying value types (value_round_types) only narrow the per-round
/// links, which this mode does not have.

#include "lazy_po.h"

#include <util/arith_tools.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

#include <cstdlib>
#include <map>
#include <tuple>

#include "lazy_po_internal.h"

bool lazy_pot::read_from_mode() const
{
  static const bool on = getenv("LAZYPO_READ_FROM") != nullptr;
  return on && !por && !datarace;
}

bool lazy_pot::read_from_eligible(const irep_idt &variable) const
{
  if(!read_from_mode())
    return false;
  if(id2string(variable).rfind("__CPROVER", 0) == 0)
    return false;
  if(array_rf_writes.count(variable) != 0)
    return false;
  if(index_chain_vars.count(variable) != 0)
    return false;
  return reads.count(variable) != 0 && writes.count(variable) != 0;
}

void lazy_pot::create_read_from_constraints(
  symex_target_equationt &equation,
  messaget &log)
{
  if(read_from_vars.empty())
    return;

  // le(e, r): e has run by the end of round r
  std::map<std::tuple<unsigned, unsigned, unsigned, std::size_t>, exprt> le_memo;
  const auto le = [&](const shared_event &e, std::size_t r) -> exprt {
    if(r == 0)
      return false_exprt{};
    const auto key = std::make_tuple(e.thread, e.label, e.num, r);
    const auto it = le_memo.find(key);
    if(it != le_memo.end())
      return it->second;
    exprt::operandst ops;
    for(std::size_t k = 1; k <= r; ++k)
      ops.push_back(create_exec_symbol(e.label, e.num, e.thread, k));
    return le_memo.emplace(key, disjunction(ops)).first->second;
  };

  // before(a, b): both run and a comes first in the round-robin order
  std::map<std::tuple<unsigned, unsigned, unsigned, unsigned, unsigned, unsigned>, exprt>
    before_memo;
  std::size_t before_symbols = 0;
  const auto before = [&](const shared_event &a, const shared_event &b) -> exprt {
    const auto key =
      std::make_tuple(a.thread, a.label, a.num, b.thread, b.label, b.num);
    const auto it = before_memo.find(key);
    if(it != before_memo.end())
      return it->second;
    exprt def;
    if(a.thread == b.thread)
    {
      const bool first =
        std::make_tuple(a.label, a.num) < std::make_tuple(b.label, b.num);
      def = first ? exprt(and_exprt(
                      create_exec_tot_symbol(equation, a.label, a.num, a.thread),
                      create_exec_tot_symbol(equation, b.label, b.num, b.thread)))
                  : exprt(false_exprt{});
    }
    else
    {
      exprt::operandst ops;
      for(std::size_t r = 1; r <= rounds; ++r)
        ops.push_back(and_exprt(
          create_exec_symbol(b.label, b.num, b.thread, r),
          a.thread < b.thread ? le(a, r) : le(a, r - 1)));
      def = disjunction(ops);
    }
    simplify(def, ns);
    if(def.is_constant())
      return before_memo.emplace(key, def).first->second;
    const symbol_exprt s{
      "rf_before_T" + std::to_string(a.thread) + "_L" + std::to_string(a.label) +
        "_N" + std::to_string(a.num) + "_T" + std::to_string(b.thread) + "_L" +
        std::to_string(b.label) + "_N" + std::to_string(b.num),
      bool_typet{}};
    equation.constraint(equal_exprt{s, def}, "read-from order", a.s_it->source);
    ++before_symbols;
    return before_memo.emplace(key, s).first->second;
  };

  std::size_t choices = 0, coherence = 0;
  for(const irep_idt &variable : read_from_vars)
  {
    const auto &ws = writes.at(variable);
    // the value before any write is the object's initial value, as for the
    // chain's round-0 element (create_write_constraints); an object whose
    // first write no read can precede keeps that write's value there, see
    // find_chains_from_first_write
    const exprt initial = narrowed_value(
      variable,
      chain_starts_free(variable)
        ? exprt{initial_value(variable, ws.front().s_it->ssa_lhs.type())}
        : exprt{ws.front().s_it->ssa_lhs});
    for(const auto &rd : reads.at(variable))
    {
      const exprt rd_value = narrowed_value(variable, rd.s_it->ssa_lhs);
      const typet &rd_type = rd_value.type();
      const exprt rd_runs =
        create_exec_tot_symbol(equation, rd.label, rd.num, rd.thread);
      exprt::operandst some;

      // the value before any write
      const symbol_exprt from_init{
        "rf_T" + std::to_string(rd.thread) + "_L" + std::to_string(rd.label) +
          "_N" + std::to_string(rd.num) + "_init_" + id2string(variable),
        bool_typet{}};
      some.push_back(from_init);
      exprt::operandst none_before;
      for(const auto &w : ws)
        none_before.push_back(not_exprt(before(w, rd)));
      equation.constraint(
        implies_exprt{
          from_init,
          and_exprt{
            conjunction(none_before),
            equal_exprt{
              rd_value, typecast_exprt::conditional_cast(initial, rd_type)}}},
        "read-from init " + id2string(variable),
        rd.s_it->source);

      for(std::size_t i = 0; i < ws.size(); ++i)
      {
        const auto &w = ws[i];
        const exprt w_before = before(w, rd);
        if(w_before.is_false())
          continue;
        const symbol_exprt rf{
          "rf_T" + std::to_string(rd.thread) + "_L" + std::to_string(rd.label) +
            "_N" + std::to_string(rd.num) + "_W" + std::to_string(i) + "_" +
            id2string(variable),
          bool_typet{}};
        some.push_back(rf);
        ++choices;
        const exprt w_value = narrowed_value(variable, w.s_it->ssa_lhs);
        equation.constraint(
          implies_exprt{
            rf,
            and_exprt{
              w_before,
              equal_exprt{
                rd_value, typecast_exprt::conditional_cast(w_value, rd_type)}}},
          "read-from " + id2string(variable),
          rd.s_it->source);
        // no write in between
        for(std::size_t j = 0; j < ws.size(); ++j)
        {
          if(j == i)
            continue;
          const exprt w2_before = before(ws[j], rd);
          if(w2_before.is_false())
            continue;
          equation.constraint(
            implies_exprt{
              and_exprt{rf, before(w, ws[j])}, not_exprt(w2_before)},
            "read-from coherence " + id2string(variable),
            rd.s_it->source);
          ++coherence;
        }
      }
      equation.constraint(
        implies_exprt{rd_runs, disjunction(some)},
        "read-from some " + id2string(variable),
        rd.s_it->source);
    }
  }
  log.statistics() << "read-from mode: " << read_from_vars.size()
                   << " objects, " << choices << " choices, " << coherence
                   << " coherence constraints, " << before_symbols
                   << " order symbols" << messaget::eom;
}
