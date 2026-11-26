/*******************************************************************\

Module: Memory model for partial order concurrency

\*******************************************************************/

/// \file
/// --hybrid-rf-tree: under --round-clock, the value a read sees as the latest
/// write before it, found in two levels -- the last write of each thread, then
/// the latest of those -- instead of a read-from choice per write and
/// from-read constraints per pair of writes.

#include "memory_model_sc.h"

#include <util/arith_tools.h>
#include <util/std_expr.h>

#include <algorithm>
#include <cstdlib>

#include <map>
#include <vector>

/// Under the round clock the order of events is total: (round, thread,
/// program order), with before() deciding it between threads and the
/// numbering inside a thread. A read r sees the latest write before it, and:
///
///   1. inside a thread u the writes are in program order and their rounds
///      never decrease, so the last write of u before r is the first of u's
///      writes, from the last back, that happens (guard) and is before r:
///      a chain, no choice. Its value, its clock and whether it exists are
///      named (cand_*), so the solver decides on them and the comparisons
///      are built once;
///   2. the latest of the per-thread candidates: taken in increasing thread
///      number, a candidate of thread u is later than the best so far (all of
///      lower threads) when best's clock <= u's clock -- before() between
///      threads of lower and higher number. Each step is named (best_*).
///
/// r's value is the final best's, and some write must exist (as rf-some
/// requires). Per read: one chain step per write and one tournament step per
/// thread, against one read-from choice per write and a from-read rule per
/// pair of writes. read_from and the write serialisation skip the object.
void memory_model_sct::rf_tree(
  symex_target_equationt &equation,
  message_handlert &message_handler)
{
  messaget log{message_handler};
  std::size_t objects = 0, reads_done = 0, chain_steps = 0;

  for(const auto &address : address_map)
  {
    const auto &reads = address.second.reads;
    const auto &writes = address.second.writes;
    if(reads.empty() || writes.empty())
      continue;
    if(
      elementwise_addresses.count(address.first) != 0 ||
      round_value_addresses.count(address.first) != 0)
      continue;

    // the writes of each thread, in program order
    std::map<unsigned, std::vector<event_it>> writes_of;
    for(const auto &w : writes)
      writes_of[w->source.thread_nr].push_back(w);
    for(auto &tw : writes_of)
      std::sort(tw.second.begin(), tw.second.end(), [this](event_it a, event_it b) {
        return numbering.at(a) < numbering.at(b);
      });

    const typet &type = writes.front()->ssa_lhs.type();
    const auto clk = [&](event_it e) { return clock(e, AX_PROPAGATION); };
    std::size_t n = 0;
    const auto fresh = [&](const std::string &what, const typet &t) {
      return symbol_exprt(
        "memory_model::rf_tree_" + what + std::to_string(n++) + "_" +
          id2string(address.first),
        t);
    };

    // LAZYPO_RF_TREE_SEL: the same two levels with selection literals instead
    // of carried values. In thread u, later_i says a write of u after w_i
    // happens before r; w_i is u's candidate when it happens and later_i does
    // not. Across threads, u wins when its candidate exists and no other
    // thread's candidate is later (pairwise on the candidates' clocks, T^2 for
    // T threads). Then r's value equals w_i's when u wins and w_i is u's
    // candidate: one value equality per (read, write), as read_from has, and
    // no from-read.
    static const bool selection = getenv("LAZYPO_RF_TREE_SEL") != nullptr;
    if(selection)
    {
      for(const auto &r : reads)
      {
        const unsigned t = r->source.thread_nr;
        struct candidatet
        {
          unsigned thread;
          symbol_exprt ex, clk;
          std::vector<std::pair<event_it, symbol_exprt>> sel;
        };
        std::vector<candidatet> cands;
        for(const auto &tw : writes_of)
        {
          const unsigned u = tw.first;
          std::vector<std::pair<event_it, exprt>> happens;
          for(const auto &w : tw.second)
          {
            if(u == t && numbering.at(w) >= numbering.at(r))
              continue;
            happens.emplace_back(
              w, u == t ? exprt{w->guard} : exprt{and_exprt{w->guard, before(w, r)}});
            ++chain_steps;
          }
          if(happens.empty())
            continue;
          candidatet c{u, fresh("cand_ex", bool_typet()), fresh("cand_clk", clock_type), {}};
          exprt later = false_exprt{};
          for(auto it = happens.rbegin(); it != happens.rend(); ++it)
          {
            const symbol_exprt s = fresh("sel", bool_typet());
            add_constraint(
              equation, equal_exprt{s, and_exprt{it->second, not_exprt{later}}},
              "rf-tree", r->source);
            add_constraint(
              equation, implies_exprt{s, equal_exprt{c.clk, clk(it->first)}},
              "rf-tree", r->source);
            c.sel.emplace_back(it->first, s);
            const symbol_exprt l = fresh("later", bool_typet());
            add_constraint(
              equation, equal_exprt{l, or_exprt{it->second, later}}, "rf-tree",
              r->source);
            later = l;
          }
          add_constraint(equation, equal_exprt{c.ex, later}, "rf-tree", r->source);
          cands.push_back(std::move(c));
        }
        if(cands.empty())
          continue;
        exprt::operandst some;
        for(std::size_t i = 0; i < cands.size(); ++i)
        {
          // cands are in increasing thread number: j > i is later on a tie
          exprt::operandst beaten;
          for(std::size_t j = 0; j < cands.size(); ++j)
            if(j != i)
              beaten.push_back(and_exprt{
                cands[j].ex,
                binary_relation_exprt{
                  cands[i].clk, j > i ? ID_le : ID_lt, cands[j].clk}});
          const symbol_exprt win = fresh("win", bool_typet());
          add_constraint(
            equation,
            equal_exprt{win, and_exprt{cands[i].ex, not_exprt{disjunction(beaten)}}},
            "rf-tree", r->source);
          for(const auto &sw : cands[i].sel)
            add_constraint(
              equation,
              implies_exprt{
                and_exprt{r->guard, win, sw.second},
                equal_exprt{r->ssa_lhs, sw.first->ssa_lhs}},
              "rf-tree", r->source);
          some.push_back(cands[i].ex);
        }
        add_constraint(
          equation, implies_exprt{r->guard, disjunction(some)}, "rf-tree", r->source);
        ++reads_done;
      }
      rf_tree_addresses.insert(address.first);
      ++objects;
      continue;
    }

    for(const auto &r : reads)
    {
      const unsigned t = r->source.thread_nr;
      bool have_best = false;
      symbol_exprt best_ex = fresh("ex", bool_typet());
      symbol_exprt best_val = fresh("val", type);
      symbol_exprt best_clk = fresh("clk", clock_type);

      for(const auto &tw : writes_of)
      {
        const unsigned u = tw.first;
        // 1. the last write of u before r
        exprt ex = false_exprt{};
        exprt val = best_val; // never used when ex is false
        exprt c = from_integer(0, clock_type);
        bool any = false;
        for(const auto &w : tw.second)
        {
          exprt order;
          if(u == t)
          {
            if(numbering.at(w) >= numbering.at(r))
              continue; // r's own later writes
            order = true_exprt{};
          }
          else
            order = before(w, r);
          const exprt happens = and_exprt{w->guard, order};
          // program order: a later write of u, when it happens before r,
          // overrides
          ex = or_exprt{happens, ex};
          val = if_exprt{happens, w->ssa_lhs, val};
          c = if_exprt{happens, clk(w), c};
          any = true;
          ++chain_steps;
        }
        if(!any)
          continue;
        const symbol_exprt cand_ex = fresh("cand_ex", bool_typet());
        const symbol_exprt cand_val = fresh("cand_val", type);
        const symbol_exprt cand_clk = fresh("cand_clk", clock_type);
        add_constraint(equation, equal_exprt{cand_ex, ex}, "rf-tree", r->source);
        add_constraint(
          equation, implies_exprt{cand_ex, equal_exprt{cand_val, val}}, "rf-tree",
          r->source);
        add_constraint(
          equation, implies_exprt{cand_ex, equal_exprt{cand_clk, c}}, "rf-tree",
          r->source);

        // 2. the latest of the candidates so far (threads below u) and u's
        if(!have_best)
        {
          add_constraint(equation, equal_exprt{best_ex, cand_ex}, "rf-tree", r->source);
          add_constraint(equation, equal_exprt{best_val, cand_val}, "rf-tree", r->source);
          add_constraint(equation, equal_exprt{best_clk, cand_clk}, "rf-tree", r->source);
          have_best = true;
          continue;
        }
        const exprt take = and_exprt{
          cand_ex,
          or_exprt{
            not_exprt{best_ex},
            binary_relation_exprt{best_clk, ID_le, cand_clk}}};
        const symbol_exprt nb_ex = fresh("ex", bool_typet());
        const symbol_exprt nb_val = fresh("val", type);
        const symbol_exprt nb_clk = fresh("clk", clock_type);
        add_constraint(
          equation, equal_exprt{nb_ex, or_exprt{best_ex, cand_ex}}, "rf-tree",
          r->source);
        add_constraint(
          equation, equal_exprt{nb_val, if_exprt{take, cand_val, best_val}},
          "rf-tree", r->source);
        add_constraint(
          equation, equal_exprt{nb_clk, if_exprt{take, cand_clk, best_clk}},
          "rf-tree", r->source);
        best_ex = nb_ex;
        best_val = nb_val;
        best_clk = nb_clk;
      }

      if(!have_best)
        continue; // no write can precede r: as read_from, no constraint
      add_constraint(
        equation,
        implies_exprt{r->guard, and_exprt{best_ex, equal_exprt{r->ssa_lhs, best_val}}},
        "rf-tree", r->source);
      ++reads_done;
    }

    rf_tree_addresses.insert(address.first);
    ++objects;
  }

  log.statistics() << "Read-from tree: " << objects << " objects, " << reads_done
                   << " reads, " << chain_steps << " chain steps" << messaget::eom;
}
