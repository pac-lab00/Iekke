/*******************************************************************\

Module: Race cutoff

\*******************************************************************/

/// \file
/// --race-cutoff: prove race freedom for any number of threads of a family
/// by checking two of them. See race_cutoff.cpp.

#ifndef CPROVER_GOTO_SYMEX_RACE_CUTOFF_H
#define CPROVER_GOTO_SYMEX_RACE_CUTOFF_H

/// the symbol race_cutoff adds when the conditions hold
#define RACE_CUTOFF_MARK "__CPROVER_race_cutoff_applies"

class goto_modelt;
class message_handlert;

/// Checks the conditions under which a data race of the program is a race
/// of the program with two threads per family, and, when they hold, turns
/// every branch and assumption that depends on shared data into a
/// nondeterministic choice (keeping its reads). Returns whether the
/// conditions hold; the program is unchanged when they do not.
/// With \p assertions (--assert-cutoff), the assertions must moreover be
/// checks "counter = 0" under the counter discipline (counter_check).
bool race_cutoff(
  goto_modelt &goto_model,
  message_handlert &message_handler,
  bool assertions = false);

#endif // CPROVER_GOTO_SYMEX_RACE_CUTOFF_H
