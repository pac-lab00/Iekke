/*******************************************************************\

Module: Memory models for partial order concurrency

Author: Michael Tautschnig, michael.tautschnig@cs.ox.ac.uk

\*******************************************************************/

/// \file
/// Memory models for partial order concurrency

#ifndef CPROVER_GOTO_SYMEX_MEMORY_MODEL_H
#define CPROVER_GOTO_SYMEX_MEMORY_MODEL_H

#include "partial_order_concurrency.h"

bool rf_prune_enabled();

class memory_model_baset : public partial_order_concurrencyt
{
public:
  explicit memory_model_baset(const namespacet &_ns);
  virtual ~memory_model_baset();

  virtual void operator()(symex_target_equationt &, message_handlert &) = 0;

  // __SZH_ADD_BEGIN__

  // Inspired from CAAT: this tells whether a memory model is locally consistent.
  // For example, TSO is locally consistent.
  // Even if W-R can be reordered into R-W in the view of another thread,
  // in the view of the thread itself, W-R is not reordered (thanks to store buffer)
  bool assume_local_consistency = true;

  bool use_deagle;
  std::map<std::string, exprt> id_to_guard;
  void build_guard_map_write(symex_target_equationt &equation);
  void build_guard_map_all(symex_target_equationt &equation);
  bool is_apo(event_it e1, event_it e2);
  bool is_apo(std::set<std::pair<std::string, std::string>>& array_update_set, event_it e1, event_it e2); // this apo considers whether e1 and e2 belong to the same array update operation
  std::string get_name(event_it e);
  void add_oc_edge(symex_target_equationt &equation, event_it e1, event_it e2, std::string kind, exprt guard_expr);
  void add_oc_edge(symex_target_equationt &equation, std::string e1_str, std::string e2_str, std::string kind, exprt guard_expr);

  void add_oc_label(symex_target_equationt &equation, event_it e, std::string label, exprt guard_expr);
  void add_oc_label(symex_target_equationt &equation, std::string e_str, std::string label, exprt guard_expr);

  std::string fill_name(const event_it& event);

  bool enable_datarace;
  void data_race(symex_target_equationt &equation);
  void add_adjacency(
    symex_target_equationt &equation,
    const symbol_exprt &adj,
    event_it x,
    event_it y,
    const event_listt &shared_events);
  exprt array_find_index(symex_target_equationt &equation, event_it event);
  /// race slots: "thread u has an event in round k", per (k, u)
  std::map<std::pair<std::size_t, unsigned>, symbol_exprt> slot_occupied;
  /// race slots: per (event, after?), whether the nearest event of its
  /// thread that happens after (before) it exists, and its clock
  std::map<std::pair<const void *, bool>, std::pair<symbol_exprt, symbol_exprt>>
    race_neighbour;
  /// race slots: a thread's shared events in program order (or reversed)
  std::map<std::pair<unsigned, bool>, std::vector<event_it>> race_thread_line;
  /// race slots: per (event f, direction), the first event from f on (f
  /// included) that happens: exists, clock
  std::map<std::pair<const void *, bool>, std::pair<symbol_exprt, symbol_exprt>>
    race_from;
  // __SZH_ADD_END__

  // __WP_ADD_BEGIN__
  bool enable_deadlock;
  // __WP_ADD_END__

protected:
  /// In-thread program order
  /// \param e1: preceding event
  /// \param e2: following event
  /// \return true if e1 precedes e2 in program order
  bool po(event_it e1, event_it e2);

  // produce fresh symbols
  unsigned var_cnt;
  symbol_exprt nondet_bool_symbol(const std::string &prefix);

  // This gives us the choice symbol for an R-W pair;
  // built by the method below.
  struct rf_statst
  {
    std::size_t candidates = 0;
    std::size_t pruned = 0;
  };
  static rf_statst &rf_stats();

  typedef std::map<std::pair<event_it, event_it>, symbol_exprt> choice_symbolst;
  choice_symbolst choice_symbols;

  /// addresses whose reads element_read_from answers: read_from skips them
  std::set<irep_idt> elementwise_addresses;

  /// addresses whose reads round_values answers: read_from and the write
  /// serialisation skip them
  std::set<irep_idt> round_value_addresses;

  /// addresses whose reads rf_tree answers: read_from and the write
  /// serialisation skip them
  std::set<irep_idt> rf_tree_addresses;

  /// For each read `r` from every address we collect the choice symbols `S`
  ///   via \ref register_read_from_choice_symbol (for potential read-write
  ///   pairs) and add a constraint r.guard => \/S.
  /// \param equation: symex equation where the new constraint should be added
  void read_from(symex_target_equationt &equation);

  /// Introduce a new choice symbol `s` for the pair (\p r, \p w)
  /// add constraint s => (w.guard /\ r.lhs=w.lhs)
  /// add constraint s => before(w,r) [if \p w is from another thread]
  /// \param r: read event
  /// \param w: write event
  /// \param equation: symex equation where the new constraints should be added
  /// \return the new choice symbol
  symbol_exprt register_read_from_choice_symbol(
    const event_it &r,
    const event_it &w,
    symex_target_equationt &equation);

  // maps thread numbers to an event list
  typedef std::map<unsigned, event_listt> per_thread_mapt;
  typedef std::map<std::string, event_listt> per_loc_mapt;

  void build_per_thread_map(const symex_target_equationt &equation, per_thread_mapt &dest, bool skip_init = false) const;
  void build_per_loc_map(const symex_target_equationt &equation, per_loc_mapt &dest) const;
};

#endif // CPROVER_GOTO_SYMEX_MEMORY_MODEL_H
