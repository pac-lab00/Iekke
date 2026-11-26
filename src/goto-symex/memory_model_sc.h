/*******************************************************************\

Module: Memory models for partial order concurrency

Author: Michael Tautschnig, michael.tautschnig@cs.ox.ac.uk

\*******************************************************************/

/// \file
/// Memory models for partial order concurrency

#ifndef CPROVER_GOTO_SYMEX_MEMORY_MODEL_SC_H
#define CPROVER_GOTO_SYMEX_MEMORY_MODEL_SC_H

#include "memory_model.h"

class memory_model_sct:public memory_model_baset
{
public:
  /// LAZYPO_CHECK_AFTER=K with --round-clock: see check_after_rounds
  void check_after_rounds(symex_target_equationt &equation);

  /// --clock-por-rf: the paper's RC/WC-AS/WC-PS rules on round clocks
  void clock_canonical_rf(
    symex_target_equationt &equation,
    message_handlert &message_handler);

  /// --hybrid-array-rf with --round-clock: element reads answered by the
  /// latest write to the element (memory_model_elem_rf.cpp)
  void element_read_from(
    symex_target_equationt &equation,
    message_handlert &message_handler);

  /// --hybrid-array-rf with a Deagle solver: one virtual address per element
  /// read (memory_model_cells.cpp)
  void virtual_cells(
    symex_target_equationt &equation,
    message_handlert &message_handler);

  /// --hybrid-rf-tree with --round-clock: the latest write before a read in
  /// two levels, per thread then across threads (memory_model_rf_tree.cpp)
  void rf_tree(
    symex_target_equationt &equation,
    message_handlert &message_handler);

  /// --hybrid-round-values with --round-clock: one value per (round, thread)
  /// slot for objects read and written often (memory_model_round_values.cpp)
  void round_values(
    symex_target_equationt &equation,
    message_handlert &message_handler);

  /// --clock-por with --round-clock: earliest-round representatives
  void clock_partial_order_reduction(
    symex_target_equationt &equation,
    message_handlert &message_handler);

  explicit memory_model_sct(const namespacet &_ns):
    memory_model_baset(_ns)
  {
  }

  virtual void operator()(symex_target_equationt &equation, message_handlert &);

protected:
  virtual exprt before(event_it e1, event_it e2);
  virtual bool program_order_is_relaxed(
    partial_order_concurrencyt::event_it e1,
    partial_order_concurrencyt::event_it e2) const;

  void thread_spawn(
    symex_target_equationt &equation,
    const per_thread_mapt &per_thread_map);
  void program_order(symex_target_equationt &equation);
  void from_read(symex_target_equationt &equation);
  void write_serialization_external(symex_target_equationt &equation);
};

#endif // CPROVER_GOTO_SYMEX_MEMORY_MODEL_SC_H
