/*******************************************************************\

Module: Clause order (measurement)

\*******************************************************************/

/// \file
/// LAZYPO_INTERLEAVE: the SAT backend hands clauses to the solver sorted by
/// the position, in the SSA equation, of the statement they come from; a
/// constraint of the concurrency encoding gets the position of the last
/// statement defining a symbol it mentions. Measurement of clause-order
/// sensitivity only: the formula is unchanged.

#ifndef CPROVER_UTIL_CLAUSE_ORDER_H
#define CPROVER_UTIL_CLAUSE_ORDER_H

#include <cstdlib>

namespace clause_order
{
/// position of the statement being converted
extern double key;
/// the clauses being produced come from the hybrid POR constraints
extern bool por;
/// origin of the clauses being produced: the thread of the statement, or -1
/// for a constraint of the concurrency encoding (LAZYPO_THREAD_SPLIT)
extern int thread;
/// number of the statement being converted (LAZYPO_LAZY_GROUP)
extern unsigned long step;
inline bool enabled()
{
  static const bool on = getenv("LAZYPO_INTERLEAVE") != nullptr;
  return on;
}
} // namespace clause_order

#endif // CPROVER_UTIL_CLAUSE_ORDER_H
