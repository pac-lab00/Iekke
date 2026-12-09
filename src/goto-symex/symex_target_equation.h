/*******************************************************************\

Module: Generate Equation using Symbolic Execution

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Generate Equation using Symbolic Execution

#ifndef CPROVER_GOTO_SYMEX_SYMEX_TARGET_EQUATION_H
#define CPROVER_GOTO_SYMEX_SYMEX_TARGET_EQUATION_H

#include <algorithm>
#include <iosfwd>
#include <list>
#include <unordered_set>
#include <unordered_map>

#include <util/invariant.h>
#include <util/merge_irep.h>
#include <util/message.h>
#include <util/narrow.h>

#include <cat/cat_module.h>

#include "ssa_step.h"
#include "symex_target.h"

/// IEKKE_POR_LAST experiment knob, see symex_target_equation.cpp
bool iekke_por_last();
// #include "partial_order_concurrency.h"

class decision_proceduret;
class namespacet;
class symbolt;

// __SZH_ADD_BEGIN__
struct oc_edget
{
    std::string e1_str;
    std::string e2_str;
    std::string kind;
    exprt expr;

    oc_edget(std::string _e1_str, std::string _e2_str, std::string _kind, exprt _expr):
            e1_str(_e1_str), e2_str(_e2_str), kind(_kind), expr(_expr) {}

    bool operator<(const oc_edget& right) const
    {
        if(e1_str != right.e1_str)
            return e1_str < right.e1_str;
        if(e2_str != right.e2_str)
            return e2_str < right.e2_str;
        return kind < right.kind;
    }
};

struct oc_labelt
{
    std::string e_str;
    std::string label;
    exprt expr;

    oc_labelt(std::string _e_str, std::string _label, exprt _expr):
            e_str(_e_str), label(_label), expr(_expr){}

    bool operator<(const oc_labelt& right) const
    {
        if(e_str != right.e_str)
            return e_str < right.e_str;
        return label < right.label;
    }
};
// __SZH_ADD_END__

/// Inheriting the interface of symex_targett this class represents the SSA
/// form of the input program as a list of \ref SSA_stept. It further extends
/// the base class by providing a conversion interface for decision procedures.
class symex_target_equationt:public symex_targett
{
public:
  /// --fold-prefix: steps before this index belong to main's folded prefix;
  /// the prefix slice may remove the unread assignments among them
  std::size_t prefix_end_step = 0;

  explicit symex_target_equationt(message_handlert &message_handler)
    : log(message_handler)
  {
  }

  virtual ~symex_target_equationt() = default;

  /// \copydoc symex_targett::shared_read()
  virtual void shared_read(
    const exprt &guard,
    const ssa_exprt &ssa_object,
    unsigned atomic_section_id,
    const sourcet &source);

  /// \copydoc symex_targett::shared_write()
  virtual void shared_write(
    const exprt &guard,
    const ssa_exprt &ssa_object,
    unsigned atomic_section_id,
    const sourcet &source);

  /// \copydoc symex_targett::assignment()
  virtual void assignment(
    const exprt &guard,
    const ssa_exprt &ssa_lhs,
    const exprt &ssa_full_lhs,
    const exprt &original_full_lhs,
    const exprt &ssa_rhs,
    const sourcet &source,
    assignment_typet assignment_type);

  /// \copydoc symex_targett::decl()
  virtual void decl(
    const exprt &guard,
    const ssa_exprt &ssa_lhs,
    const exprt &initializer,
    const sourcet &source,
    assignment_typet assignment_type);

  /// \copydoc symex_targett::dead()
  virtual void dead(
    const exprt &guard,
    const ssa_exprt &ssa_lhs,
    const sourcet &source);

  /// \copydoc symex_targett::function_call()
  virtual void function_call(
    const exprt &guard,
    const irep_idt &function_id,
    const std::vector<renamedt<exprt, L2>> &ssa_function_arguments,
    const sourcet &source,
    bool hidden);

  /// \copydoc symex_targett::function_return()
  virtual void function_return(
    const exprt &guard,
    const irep_idt &function_id,
    const sourcet &source,
    bool hidden);

  /// \copydoc symex_targett::location()
  virtual void location(
    const exprt &guard,
    const sourcet &source);

  /// \copydoc symex_targett::output()
  virtual void output(
    const exprt &guard,
    const sourcet &source,
    const irep_idt &output_id,
    const std::list<renamedt<exprt, L2>> &args);

  /// \copydoc symex_targett::output_fmt()
  virtual void output_fmt(
    const exprt &guard,
    const sourcet &source,
    const irep_idt &output_id,
    const irep_idt &fmt,
    const std::list<exprt> &args);

  /// \copydoc symex_targett::input()
  virtual void input(
    const exprt &guard,
    const sourcet &source,
    const irep_idt &input_id,
    const std::list<exprt> &args);

  /// \copydoc symex_targett::assumption()
  virtual void assumption(
    const exprt &guard,
    const exprt &cond,
    const sourcet &source);

  /// \copydoc symex_targett::assertion()
  virtual void assertion(
    const exprt &guard,
    const exprt &cond,
    const std::string &msg,
    const sourcet &source);

  /// \copydoc symex_targett::goto_instruction()
  virtual void goto_instruction(
    const exprt &guard,
    const renamedt<exprt, L2> &cond,
    const sourcet &source);

  /// \copydoc symex_targett::constraint()
  virtual void constraint(
    const exprt &cond,
    const std::string &msg,
    const sourcet &source);

  /// \copydoc symex_targett::spawn()
  virtual void spawn(
    const exprt &guard,
    const sourcet &source,
    std::size_t thread_nr);

  /// \copydoc symex_targett::memory_barrier()
  virtual void memory_barrier(
    const exprt &guard,
    const sourcet &source);

  /// \copydoc symex_targett::atomic_begin()
  virtual void atomic_begin(
    const exprt &guard,
    unsigned atomic_section_id,
    const sourcet &source);

  /// \copydoc symex_targett::atomic_end()
  virtual void atomic_end(
    const exprt &guard,
    unsigned atomic_section_id,
    const sourcet &source);

  /// Interface method to initiate the conversion into a decision procedure
  /// format. The method iterates over the equation, i.e. over the SSA steps and
  /// converts each type of step separately.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert(decision_proceduret &decision_procedure);

  /// Interface method to initiate the conversion into a decision procedure
  /// format. The method iterates over the equation, i.e. over the SSA steps and
  /// converts each type of step separately, except assertions.
  /// This enables the caller to handle assertion conversion differently,
  /// e.g. for incremental solving.
  /// \param decision_procedure: A handle to a particular decision procedure
  ///   interface
  void convert_without_assertions(decision_proceduret &decision_procedure);

  /// Converts assignments: set the equality _lhs==rhs_ to _True_.
  /// \param decision_procedure: A handle to a decision procedure
  ///  interface
  void convert_assignments(decision_proceduret &decision_procedure);

  /// Converts declarations: these are effectively ignored by the decision
  /// procedure.
  /// \param decision_procedure: A handle to a decision procedure
  ///  interface
  void convert_decls(decision_proceduret &decision_procedure);

  /// Converts assumptions: convert the expression the assumption represents.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert_assumptions(decision_proceduret &decision_procedure);

  /// Converts assertions: build a disjunction of negated assertions.
  /// \param decision_procedure: A handle to a decision procedure interface
  /// \param optimized_for_single_assertions: Use an optimized encoding for
  ///   single assertions (unsound for incremental conversions)
  void convert_assertions(
    decision_proceduret &decision_procedure,
    bool optimized_for_single_assertions = true);

  /// Converts constraints: set the represented condition to _True_.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert_constraints(decision_proceduret &decision_procedure);

  /// Converts only the canonical constraints (atomic_block_canonical, abr,
  /// abw, lw/winr canonical from lazy_po) into the given decision
  /// procedure, after convert_constraints has skipped them.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert_canonical_constraints(decision_proceduret &decision_procedure);

  /// Converts goto instructions: convert the expression representing the
  /// condition of this goto.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert_goto_instructions(decision_proceduret &decision_procedure);

  /// Converts guards: convert the expression the guard represents.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert_guards(decision_proceduret &decision_procedure);

  /// Converts function calls: for each argument build an equality between its
  /// symbol and the argument itself.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert_function_calls(decision_proceduret &decision_procedure);

  /// Converts I/O: for each argument build an equality between its
  /// symbol and the argument itself.
  /// \param decision_procedure: A handle to a decision procedure interface
  void convert_io(decision_proceduret &decision_procedure);

  exprt make_expression() const;

  std::size_t count_assertions() const
  {
    return narrow_cast<std::size_t>(std::count_if(
      SSA_steps.begin(), SSA_steps.end(), [](const SSA_stept &step) {
        return step.is_assert() && !step.ignore && !step.converted;
      }));
  }

  std::size_t count_ignored_SSA_steps() const
  {
    return narrow_cast<std::size_t>(std::count_if(
      SSA_steps.begin(), SSA_steps.end(), [](const SSA_stept &step) {
        return step.ignore;
      }));
  }

  typedef std::list<SSA_stept> SSA_stepst;
  SSA_stepst SSA_steps;

  SSA_stepst::iterator get_SSA_step(std::size_t s)
  {
    SSA_stepst::iterator it=SSA_steps.begin();
    for(; s!=0; s--)
    {
      PRECONDITION(it != SSA_steps.end());
      it++;
    }
    return it;
  }

  void output(std::ostream &out) const;

  void clear()
  {
    SSA_steps.clear();
  }

  bool has_threads() const
  {
    return std::any_of(
      SSA_steps.begin(), SSA_steps.end(), [](const SSA_stept &step) {
        return step.source.thread_nr != 0;
      });
  }

  void validate(const namespacet &ns, const validation_modet vm) const
  {
    for(const SSA_stept &step : SSA_steps)
      step.validate(ns, vm);
  }

  // __SZH_ADD_BEGIN__
  typedef SSA_stepst::const_iterator event_it;
  std::set<event_it> oc_guard_map;
  std::vector<oc_edget> oc_edges;
  std::vector<oc_labelt> oc_labels;

  std::map<std::string, int> oc_result_order;

  std::set<std::string> preserved_accesses;

  std::vector<std::pair<event_it, event_it>> numbered_dataraces;
  /// Steps added by the partial-order memory model (bmc_util.cpp). Experiment
  /// IEKKE_MM_SPLIT: they are treated like POR constraints by IEKKE_POR_LAST /
  /// IEKKE_DROP_POR_ALL, so the DIMACS is the formula without the memory
  /// model (A) followed by its clauses (B), for the SAT-modulo-SAT probe.
  std::unordered_set<const SSA_stept *> memory_model_steps;
  bool split_suffix(const SSA_stept &step) const;
  std::map<event_it, exprt> read_dirties;
  // __SZH_ADD_END__

  /// \return \p expr with every subtree equal to one already stored in the
  ///   equation replaced by the stored one: the same value, sharing nodes
  exprt merged(exprt expr)
  {
    merge_irep(expr);
    return expr;
  }

protected:
  /// LAZYPO_INTERLEAVE (util/clause_order.h): the clause key of each step
  std::unordered_map<const SSA_stept *, double> clause_keys;
  std::unordered_map<const SSA_stept *, int> constraint_location;
  void compute_clause_keys();
  void set_clause_key(const SSA_stept &step) const;

  messaget log;

  // for enforcing sharing in the expressions stored
  merge_irept merge_irep;
  void merge_ireps(SSA_stept &SSA_step);

  // for unique I/O identifiers
  std::size_t io_count = 0;

  // for unique function call argument identifiers
  std::size_t argument_count = 0;

  // __SZH_ADD_BEGIN__ for datarace information
public:
  bool enable_datarace = false;
  std::set<std::string> datarace_lines;
  void build_available_cond_map(std::map<std::string, exprt>& available_cond_map, const namespacet& ns);
  int get_byte_length(const exprt& expr);
  void build_byte_update_map(std::map<std::string, std::pair<exprt, exprt>>& byte_update_map, const namespacet& ns);
  void build_with_map(std::map<std::string, exprt>& with_map, const namespacet& ns);
  void build_array_update_set(std::set<std::pair<std::string, std::string>>& apo_set);
  void build_same_pointer_set(std::set<std::pair<std::string, std::string>>& apo_set);
  void apply_same_line_atomic_set(const namespacet& ns, std::vector<symex_target_equationt::event_it>& same_line_events, std::set<std::pair<std::string, std::string>>& apo_set);
  void build_same_line_atomic_set(const namespacet& ns, std::set<std::pair<std::string, std::string>>& apo_set);
  void build_datarace(const namespacet& ns, bool filter);
  bool choose_datarace();

  std::set<std::string> atomic_dynamic_objects;
  void dynamic_object_atomicity(const namespacet& ns);
  bool symbol_is_atomic(const namespacet& ns, irep_idt symbol_name);
  std::map<irep_idt, bool> union_atomicity;
  bool union_accessed_atomically(const namespacet &ns, const symbolt &symbol);

  void remove_dummy_accesses();

  struct race_identifier_t
  {
    std::string var_name;
    std::string first_linenumber;
    std::string second_linenumber;
    bool first_is_write;
    bool second_is_write;

    race_identifier_t(std::string v, std::string fl, std::string sl, bool fw, bool sw) :
        var_name(v), first_linenumber(fl), second_linenumber(sl), first_is_write(fw), second_is_write(sw)
        {}

    bool operator<(const race_identifier_t& right) const
    {
        if(var_name != right.var_name)
            return var_name < right.var_name;
        if(first_linenumber != right.first_linenumber)
            return first_linenumber < right.first_linenumber;
        if(second_linenumber != right.second_linenumber)
            return second_linenumber < right.second_linenumber;
        if(first_is_write != right.first_is_write)
            return first_is_write < right.first_is_write;
        return second_is_write < right.second_is_write;
    }
  };
  
  std::map<race_identifier_t, std::vector<std::pair<event_it, event_it>>> linenumbers_to_races; //all filtered races
  std::map<race_identifier_t, std::vector<std::pair<event_it, event_it>>>::iterator next_races;

  std::vector<std::pair<event_it, event_it>> datarace_pairs; //chosen races in this solving procedure
  // __SZH_ADD_END__

  // __WP_ADD_BEGIN__ for deadlock information
  std::map<unsigned, std::vector<event_it>> per_thread_lock_writes;
  std::map<unsigned, std::vector<event_it>> per_thread_lock_begins;
  std::vector<event_it> program_returns;
  std::vector<event_it> loop_asserts_in_critical;
  void build_deadlock();
  // __SZH_ADD_END__

  // __SZH_ADD_BEGIN__
  bool use_cat = false;
  cat_modulet cat;
  /// --infer-rounds: convert() gives every assertion its handle (cond_handle,
  /// which the goals are built on) but asserts no "some assertion fails"
  /// disjunction, so the formula says nothing about the property until a
  /// checker adds the goal constraint in a context of its own -- the
  /// completeness question it also asks must be free of the property.
  bool assertion_handles_only = false;
  bool use_deagle_closure = false;
  bool use_deagle_icd = false;
  bool use_deagle_segment = false;
  // __SZH_ADD_END__
};

inline bool operator<(
  const symex_target_equationt::SSA_stepst::const_iterator a,
  const symex_target_equationt::SSA_stepst::const_iterator b)
{
  return &(*a)<&(*b);
}

#endif // CPROVER_GOTO_SYMEX_SYMEX_TARGET_EQUATION_H
