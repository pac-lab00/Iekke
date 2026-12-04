/*******************************************************************\

Module: Shared accesses that commute with every other thread

\*******************************************************************/

/// \file
/// --cs-reduction: which shared accesses commute with every step of every
/// other thread. The round-robin encoding lets them join the previous block
/// instead of opening a context-switch point (lazy_po_collect.cpp); the
/// partial-order encoding leaves them out of the race-adjacency "between"
/// check (memory_model.cpp).

#ifndef CPROVER_GOTO_SYMEX_CS_REDUCTION_H
#define CPROVER_GOTO_SYMEX_CS_REDUCTION_H

#include "symex_target_equation.h"

#include <set>
#include <unordered_map>
#include <unordered_set>

class cs_reductiont
{
public:
  /// mode: 0 off, 1 conflict, 2 lock (implies conflict).
  /// prologue_end: thread 0's accesses before it are made before any other
  /// thread exists and are ignored (steps.end() when there is no prologue).
  cs_reductiont(
    const symex_target_equationt::SSA_stepst &steps,
    unsigned mode,
    symex_target_equationt::SSA_stepst::const_iterator prologue_end);

  /// The shared access \p step commutes with every step of every other
  /// thread: conflict, no other thread has a conflicting access (same object,
  /// one of the two a write) to its object; lock, every access to its object,
  /// in every thread, holds the same mutex.
  bool commutes(const SSA_stept &step) const;

  /// Thread 0's last shared access before the first spawn, or steps.end().
  static symex_target_equationt::SSA_stepst::const_iterator
  prologue_end(const symex_target_equationt::SSA_stepst &steps);

private:
  const unsigned mode;
  using threadst = std::unordered_set<std::size_t>;
  std::unordered_map<irep_idt, threadst> writers, readers;
  /// object -> the mutexes every access to it holds
  std::unordered_map<irep_idt, std::set<irep_idt>> protected_by;

  static bool other_than(
    const std::unordered_map<irep_idt, threadst> &m,
    const irep_idt &id,
    std::size_t t);
};

#endif // CPROVER_GOTO_SYMEX_CS_REDUCTION_H
