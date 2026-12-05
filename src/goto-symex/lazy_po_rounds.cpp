/// \file
/// lazy_po: the round count -- static round bound (round_bound.h) and the
/// empty-round symbols --infer-rounds chooses the round count with.

#include "lazy_po.h"

#include <cstdlib>
#include <algorithm>
#include <iostream>

#include <util/bitvector_expr.h>
#include <util/bitvector_types.h>
#include <util/std_expr.h>

#include "lazy_po_internal.h"
#include "round_bound.h"

std::vector<round_bound_eventt> lazy_pot::round_bound_events() const
{
  std::vector<round_bound_eventt> events;
  for(const auto &entry : reads)
    for(const auto &e : entry.second)
      events.push_back({entry.first, e.thread, e.label, false});
  for(const auto &entry : writes)
    for(const auto &e : entry.second)
      events.push_back({entry.first, e.thread, e.label, true});
  return events;
}

round_boundt lazy_pot::bound_from_events(std::size_t max_rounds) const
{
  return compute_round_bound(round_bound_events(), spawn_points, max_rounds);
}

property_conet lazy_pot::property_cone_events() const
{
  // Every assertion gets a block of its own (collect_reads_and_writes), so
  // the property blocks are those of the blocking events that assert.
  std::map<unsigned, unsigned> property_blocks;
  for(const auto &e : blocking_events)
    if(e.s_it->is_assert())
    {
      unsigned &last = property_blocks[e.thread];
      last = std::max(last, e.label);
    }
  return property_cone(round_bound_events(), spawn_points, property_blocks);
}

std::size_t lazy_pot::static_round_bound(
  symex_target_equationt &equation,
  std::size_t max_rounds,
  bool &at_cap)
{
  // Exactly the first two steps of operator(): the labels, the blocks and the
  // spawn points are the ones the real construction will see.
  handling_active_threads(equation);
  collect_reads_and_writes(equation.SSA_steps);
  const round_boundt bound = bound_from_events(max_rounds);
  at_cap = bound.at_max_rounds;
  if(std::getenv("IEKKE_BOUND_DEBUG"))
    report_bound_sources(bound);
  return bound.path;
}

// Research instrument (IEKKE_BOUND_DEBUG): what the bound is made of. Prints
// the bound used (path), the cruder count, whether the path search was exact,
// the bound over the property cone only, and the best bound over every
// renumbering of the threads (up to 8 threads), uncapped.
void lazy_pot::report_bound_sources(const round_boundt &used) const
{
  const auto events = round_bound_events();
  const round_boundt full = compute_round_bound(events, spawn_points, 0);
  const property_conet cone = property_cone_events();
  const round_boundt in_cone =
    compute_round_bound(cone.events, spawn_points, 0);
  std::vector<unsigned> ids;
  for(const auto &e : events)
    if(std::find(ids.begin(), ids.end(), e.thread) == ids.end())
      ids.push_back(e.thread);
  std::sort(ids.begin(), ids.end());
  std::size_t best = full.path, perms = 0;
  bool all_exact = full.path_exact;
  if(ids.size() <= 8)
  {
    std::vector<unsigned> perm = ids;
    do
    {
      std::map<unsigned, unsigned> to;
      for(std::size_t k = 0; k < ids.size(); ++k)
        to[ids[k]] = perm[k];
      const auto m = [&to](unsigned t) {
        const auto it = to.find(t);
        return it == to.end() ? t : it->second;
      };
      std::vector<round_bound_eventt> pe = events;
      for(auto &e : pe)
        e.thread = m(e.thread);
      spawn_pointst ps;
      for(const auto &sp : spawn_points)
        ps[m(sp.first)] = {m(sp.second.first), sp.second.second};
      const round_boundt r = compute_round_bound(pe, ps, 0);
      all_exact = all_exact && r.path_exact;
      best = std::min(best, r.path);
      ++perms;
    } while(std::next_permutation(perm.begin(), perm.end()));
  }
  std::cerr << "BOUND_DEBUG used=" << used.path << " path=" << full.path
            << " count=" << full.count << " exact=" << full.path_exact
            << " threads=" << ids.size() << " cone_path=" << in_cone.path
            << " cone_exact=" << in_cone.path_exact
            << " cone_blocks=" << cone.blocks << "/" << cone.total_blocks
            << " best_perm=" << best << " perms=" << perms
            << " perms_all_exact=" << all_exact << "\n";
}

// Empty_r <=> no thread makes progress in round r. "cs order monotonicity
// (round)" already gives GE(t,r-1,i) => GE(t,r,i), so the converse over the
// same thresholds -- those create_cs_constraint emits, 1..labels[t]+1 -- is
// cs(t,r) = cs(t,r-1) for every t. Round 1 is never switched off: R >= 1.
void lazy_pot::create_empty_round_literals(symex_target_equationt &equation)
{
  for(std::size_t round = 2; round <= rounds; ++round)
  {
    exprt::operandst unchanged;
    for(unsigned thread = 0; thread <= threads; ++thread)
    {
      const unsigned max_num = labels[thread];
      for(unsigned i = 1; i <= max_num + 1; ++i)
        unchanged.push_back(implies_exprt{
          create_ge_symbol(thread, round, i),
          create_ge_symbol(thread, round - 1, i)});
    }
    equation.constraint(
      equal_exprt{empty_round_symbol(round), conjunction(unchanged)},
      "empty round",
      equation.SSA_steps.begin()->source);
  }
}
