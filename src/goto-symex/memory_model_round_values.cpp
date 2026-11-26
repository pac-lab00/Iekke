/*******************************************************************\

Module: Memory model for partial order concurrency

\*******************************************************************/

/// \file
/// --hybrid-round-values: under --round-clock, a scalar shared object read
/// and written often gets the round-robin encoding -- one value per (round,
/// thread) slot -- instead of read-from with from-read constraints.

#include "memory_model_sc.h"

#include <util/arith_tools.h>
#include <util/bitvector_types.h>
#include <util/std_expr.h>

#include <cstdlib>
#include <map>
#include <set>
#include <vector>

/// CBMC's memory model answers a read r by a choice among the writes w and
/// forbids any write between w and r: for an object with R reads and W
/// writes that is R x W x W from-read constraints (25_stack_longer-1: 1.2 M
/// for one mutex with 45 reads and 64 writes).
///
/// Under the round clock the order of events is (round, thread, program
/// order), so the value of an object is fixed at the end of each slot (k, t):
///
///   S(k, t) = the value of t's last write in round k, if t writes in round k,
///             else the value at the end of the previous slot,
///
/// with the slots in the order (0, t0), (0, t1), ..., (1, t0), ... over the
/// threads that write the object. A read r of thread t in round k sees t's
/// latest earlier write in program order if that write is in round k, else
/// the value at the end of the slot before (k, t). Each read costs one
/// choice over its rounds and its thread's earlier writes, each slot one
/// choice over its thread's writes: R x (rounds + W) + rounds x W in total.
///
/// The value before any write is a fresh symbol, as the write CBMC adds
/// without a value (add_init_writes); a program that initialises the object
/// writes it first, in round 0.
void memory_model_sct::round_values(
  symex_target_equationt &equation,
  message_handlert &message_handler)
{
  messaget log{message_handler};
  const std::size_t width = to_unsignedbv_type(clock_type).get_width();
  const std::size_t rounds = std::size_t{1} << width; // every clock value

  for(const auto &address : address_map)
  {
    const auto &reads = address.second.reads;
    const auto &writes = address.second.writes;
    if(reads.empty() || writes.empty())
      continue;
    if(elementwise_addresses.count(address.first) != 0)
      continue;
    const typet &type = writes.front()->ssa_lhs.type();
    if(type.id() == ID_array)
      continue;
    // cost model: from-read grows as R W^2, slots as R (rounds + W)
    const std::size_t r_n = reads.size(), w_n = writes.size();
    // LAZYPO_ROUND_VALUES_ALL: every scalar object (tests)
    if(
      getenv("LAZYPO_ROUND_VALUES_ALL") == nullptr &&
      r_n * w_n * w_n < 4 * (r_n * (rounds + w_n) + rounds * w_n))
      continue;

    // writes of each thread, in program order (the event lists are)
    std::map<unsigned, std::vector<event_it>> writes_of;
    for(const auto &w : writes)
      writes_of[w->source.thread_nr].push_back(w);

    const auto clk = [&](event_it e) { return clock(e, AX_PROPAGATION); };
    const auto round_is = [&](event_it e, std::size_t k) {
      return equal_exprt{clk(e), from_integer(k, clock_type)};
    };

    // the value at the end of each slot, in slot order
    const symbol_exprt initial(
      "memory_model::initial_" + id2string(address.first), type);
    std::map<std::pair<std::size_t, unsigned>, exprt> slot_end;
    exprt previous = initial;
    std::size_t slot_symbols = 0;
    for(std::size_t k = 0; k < rounds; ++k)
    {
      for(const auto &tw : writes_of)
      {
        // the last write of the thread in round k: program order, reversed
        exprt value = previous;
        for(const auto &w : tw.second)
          value = if_exprt{and_exprt{w->guard, round_is(w, k)}, w->ssa_lhs, value};
        const symbol_exprt s(
          "memory_model::slot_" + id2string(address.first) + "_" +
            std::to_string(k) + "_" + std::to_string(tw.first),
          type);
        ++slot_symbols;
        add_constraint(equation, equal_exprt{s, value}, "round-value", tw.second.front()->source);
        slot_end[{k, tw.first}] = s;
        previous = s;
      }
    }

    // the value at the start of slot (k, t): the end of the last writing
    // slot before it
    const auto slot_start = [&](std::size_t k, unsigned t) -> exprt {
      for(std::size_t kk = k + 1; kk-- > 0;)
      {
        for(auto it = writes_of.rbegin(); it != writes_of.rend(); ++it)
          if(kk < k || it->first < t)
            return slot_end.at({kk, it->first});
      }
      return initial;
    };

    for(const auto &r : reads)
    {
      const unsigned t = r->source.thread_nr;
      // the value at the start of r's slot, chosen by r's round
      exprt start = slot_start(rounds - 1, t);
      for(std::size_t k = rounds - 1; k-- > 0;)
        start = if_exprt{round_is(r, k), slot_start(k, t), start};

      // t's latest earlier write, if it is in r's round
      exprt value = start;
      const auto own = writes_of.find(t);
      if(own != writes_of.end())
        for(const auto &w : own->second)
          if(numbering.at(w) < numbering.at(r))
            value = if_exprt{
              w->guard,
              if_exprt{equal_exprt{clk(w), clk(r)}, w->ssa_lhs, start},
              value};

      add_constraint(
        equation,
        implies_exprt{r->guard, equal_exprt{r->ssa_lhs, value}},
        "round-value",
        r->source);
    }

    round_value_addresses.insert(address.first);
    log.statistics() << "Round values: " << address.first << ", " << r_n
                     << "R/" << w_n << "W, " << slot_symbols << " slots"
                     << messaget::eom;
  }
}
