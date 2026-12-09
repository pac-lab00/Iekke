/*******************************************************************\

Module: Sequential-prefix folding (--fold-prefix)

Author: Gennaro Parlato, gennaro.parlato@unimol.it

\*******************************************************************/

/// \file
/// Sequential-prefix folding.
///
/// Before main creates its first thread no other thread exists, so the code
/// that runs up to the first spawn has one interleaving only. Its shared
/// writes are visible to the threads only through the state it leaves at the
/// spawn. --fold-prefix therefore records no shared-write events while main is
/// alone and the prefix is deterministic: every assigned value evaluates to a
/// constant (constant propagation, plus expansion of small array_of so that
/// array updates fold) and every branch condition is constant. At the first
/// spawn (or at the first assignment or branch that is not constant: the
/// tactic is then refused for the rest of the prefix) it emits one write per
/// object written so far, carrying the object's current value: the prefix's
/// final state. The assignments of the prefix stay in the equation, so their
/// assertions (overflow, bounds, user assertions) are checked as before; the
/// ones nothing reads afterwards are removed by the thread-aware slice
/// restricted to the prefix (see thread_aware_slice).
///
/// Why exact: a write of the prefix that is overwritten before the spawn can
/// be read by no other thread (none exists), and the last one is represented
/// by the flushed write, which takes the same value and is program-ordered
/// before every event of every thread. The path condition is true throughout
/// the folded prefix (only constant branches were taken), so the flush holds
/// on every path that later creates a thread.

#ifndef CPROVER_GOTO_SYMEX_PREFIX_FOLD_H
#define CPROVER_GOTO_SYMEX_PREFIX_FOLD_H

#include <string>

class exprt;
class goto_symex_statet;
class namespacet;
class symex_target_equationt;
struct symex_configt;

/// Loop iterations --fold-prefix runs past the unwinding bound, in total over
/// the prefix (see symex_goto); beyond them folding ends
const unsigned max_exact_prefix_iterations = 100000;

/// Rewrite \p rhs (L2) to a constant if the prefix can evaluate it: small
/// array_of terms are expanded to array literals and the result simplified.
/// \return true if the result is constant (then \p rhs is replaced)
bool fold_prefix_evaluate(exprt &rhs, const namespacet &ns);

/// End folding: emit one write for every object folded so far, with its
/// current value, and stop folding. \p why says what ended the prefix.
/// Does nothing if folding is not active.
void end_prefix_folding(
  goto_symex_statet &state,
  const namespacet &ns,
  const symex_configt &symex_config,
  const std::string &why);

#endif // CPROVER_GOTO_SYMEX_PREFIX_FOLD_H
