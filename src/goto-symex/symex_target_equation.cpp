/*******************************************************************\

Module: Symbolic Execution

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Symbolic Execution
/// Implementation of functions to build SSA equation.

#include "symex_target_equation.h"

#include <cstdlib>
#include <iostream>

#include <string>

#include <cstdlib>

#include <chrono>

#include <unordered_set>
#include <util/clause_order.h>
#include <util/find_symbols.h>
#include <util/std_expr.h>
#include <util/find_symbols.h>
#include <util/byte_operators.h>

#include "solver_hardness.h"
#include <solvers/prop/prop_conv_solver.h>
#include <util/ssa_expr.h>
#include <algorithm>
#include <vector>
#include <map>
#include <set>
#include "ssa_step.h"

static std::function<void(solver_hardnesst &)>
hardness_register_ssa(std::size_t step_index, const SSA_stept &step)
{
  return [step_index, &step](solver_hardnesst &hardness) {
    hardness.register_ssa(step_index, step.cond_expr, step.source.pc);
  };
}

void symex_target_equationt::shared_read(
  const exprt &guard,
  const ssa_exprt &ssa_object,
  unsigned atomic_section_id,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::SHARED_READ);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.ssa_lhs=ssa_object;
  SSA_step.atomic_section_id=atomic_section_id;

  merge_ireps(SSA_step);
}

void symex_target_equationt::shared_write(
  const exprt &guard,
  const ssa_exprt &ssa_object,
  unsigned atomic_section_id,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::SHARED_WRITE);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.ssa_lhs=ssa_object;
  SSA_step.atomic_section_id=atomic_section_id;

  merge_ireps(SSA_step);
}

/// spawn a new thread
void symex_target_equationt::spawn(
  const exprt &guard,
  const sourcet &source,
  std::size_t thread_nr)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::SPAWN);
  SSA_stept &SSA_step=SSA_steps.back();
  SSA_step.guard=guard;
  SSA_step.spawned_thread_nr = thread_nr;

  merge_ireps(SSA_step);
}

void symex_target_equationt::memory_barrier(
  const exprt &guard,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::MEMORY_BARRIER);
  SSA_stept &SSA_step=SSA_steps.back();
  SSA_step.guard=guard;

  merge_ireps(SSA_step);
}

/// start an atomic section
void symex_target_equationt::atomic_begin(
  const exprt &guard,
  unsigned atomic_section_id,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::ATOMIC_BEGIN);
  SSA_stept &SSA_step=SSA_steps.back();
  SSA_step.guard=guard;
  SSA_step.atomic_section_id=atomic_section_id;

  merge_ireps(SSA_step);
}

/// end an atomic section
void symex_target_equationt::atomic_end(
  const exprt &guard,
  unsigned atomic_section_id,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::ATOMIC_END);
  SSA_stept &SSA_step=SSA_steps.back();
  SSA_step.guard=guard;
  SSA_step.atomic_section_id=atomic_section_id;

  merge_ireps(SSA_step);
}

void symex_target_equationt::assignment(
  const exprt &guard,
  const ssa_exprt &ssa_lhs,
  const exprt &ssa_full_lhs,
  const exprt &original_full_lhs,
  const exprt &ssa_rhs,
  const sourcet &source,
  assignment_typet assignment_type)
{
  PRECONDITION(ssa_lhs.is_not_nil());

  SSA_steps.emplace_back(SSA_assignment_stept{source,
                                              guard,
                                              ssa_lhs,
                                              ssa_full_lhs,
                                              original_full_lhs,
                                              ssa_rhs,
                                              assignment_type});

  merge_ireps(SSA_steps.back());
}

void symex_target_equationt::decl(
  const exprt &guard,
  const ssa_exprt &ssa_lhs,
  const exprt &initializer,
  const sourcet &source,
  assignment_typet assignment_type)
{
  PRECONDITION(ssa_lhs.is_not_nil());

  SSA_steps.emplace_back(source, goto_trace_stept::typet::DECL);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.ssa_lhs=ssa_lhs;
  SSA_step.ssa_full_lhs = initializer;
  SSA_step.original_full_lhs=ssa_lhs.get_original_expr();
  SSA_step.hidden=(assignment_type!=assignment_typet::STATE);

  // the condition is trivially true, and only
  // there so we see the symbols
  SSA_step.cond_expr=equal_exprt(SSA_step.ssa_lhs, SSA_step.ssa_lhs);

  merge_ireps(SSA_step);
}

/// declare a fresh variable
void symex_target_equationt::dead(
  const exprt &,
  const ssa_exprt &,
  const sourcet &)
{
  // we currently don't record these
}

void symex_target_equationt::location(
  const exprt &guard,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::LOCATION);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;

  merge_ireps(SSA_step);
}

void symex_target_equationt::function_call(
  const exprt &guard,
  const irep_idt &function_id,
  const std::vector<renamedt<exprt, L2>> &function_arguments,
  const sourcet &source,
  const bool hidden)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::FUNCTION_CALL);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard = guard;
  SSA_step.called_function = function_id;
  for(const auto &arg : function_arguments)
    SSA_step.ssa_function_arguments.emplace_back(arg.get());
  SSA_step.hidden = hidden;

  merge_ireps(SSA_step);
}

void symex_target_equationt::function_return(
  const exprt &guard,
  const irep_idt &function_id,
  const sourcet &source,
  const bool hidden)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::FUNCTION_RETURN);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard = guard;
  SSA_step.called_function = function_id;
  SSA_step.hidden = hidden;

  merge_ireps(SSA_step);
}

void symex_target_equationt::output(
  const exprt &guard,
  const sourcet &source,
  const irep_idt &output_id,
  const std::list<renamedt<exprt, L2>> &args)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::OUTPUT);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  for(const auto &arg : args)
    SSA_step.io_args.emplace_back(arg.get());
  SSA_step.io_id=output_id;

  merge_ireps(SSA_step);
}

void symex_target_equationt::output_fmt(
  const exprt &guard,
  const sourcet &source,
  const irep_idt &output_id,
  const irep_idt &fmt,
  const std::list<exprt> &args)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::OUTPUT);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.io_args=args;
  SSA_step.io_id=output_id;
  SSA_step.formatted=true;
  SSA_step.format_string=fmt;

  merge_ireps(SSA_step);
}

void symex_target_equationt::input(
  const exprt &guard,
  const sourcet &source,
  const irep_idt &input_id,
  const std::list<exprt> &args)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::INPUT);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.io_args=args;
  SSA_step.io_id=input_id;

  merge_ireps(SSA_step);
}

void symex_target_equationt::assumption(
  const exprt &guard,
  const exprt &cond,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::ASSUME);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.cond_expr=cond;

  merge_ireps(SSA_step);
}

void symex_target_equationt::assertion(
  const exprt &guard,
  const exprt &cond,
  const std::string &msg,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::ASSERT);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.cond_expr=cond;
  SSA_step.comment=msg;

  merge_ireps(SSA_step);
}

void symex_target_equationt::goto_instruction(
  const exprt &guard,
  const renamedt<exprt, L2> &cond,
  const sourcet &source)
{
  SSA_steps.emplace_back(source, goto_trace_stept::typet::GOTO);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=guard;
  SSA_step.cond_expr = cond.get();

  merge_ireps(SSA_step);
}

void symex_target_equationt::constraint(
  const exprt &cond,
  const std::string &msg,
  const sourcet &source)
{
  // like assumption, but with global effect
  SSA_steps.emplace_back(source, goto_trace_stept::typet::CONSTRAINT);
  SSA_stept &SSA_step=SSA_steps.back();

  SSA_step.guard=true_exprt();
  SSA_step.cond_expr=cond;
  SSA_step.comment=msg;

  merge_ireps(SSA_step);
}


void symex_target_equationt::convert_without_assertions(
  decision_proceduret &decision_procedure)
{
  with_solver_hardness(decision_procedure, [&](solver_hardnesst &hardness) {
    hardness.register_ssa_size(SSA_steps.size());
  });

  convert_guards(decision_procedure);
  convert_assignments(decision_procedure);
  convert_decls(decision_procedure);
  convert_assumptions(decision_procedure);
  convert_goto_instructions(decision_procedure);
  convert_function_calls(decision_procedure);
  convert_io(decision_procedure);
  convert_constraints(decision_procedure);
}

void symex_target_equationt::convert(decision_proceduret &decision_procedure)
{
  compute_clause_keys();
  // Mark before either conversion pass runs: the POR/canonicality categories
  // are deliberately skipped by convert_constraints and placed by a later
  // pass, and both test !step.ignore.

  const auto convert_SSA_start = std::chrono::steady_clock::now();

  convert_without_assertions(decision_procedure);
  convert_assertions(decision_procedure, !assertion_handles_only);

  const auto convert_SSA_stop = std::chrono::steady_clock::now();
  std::chrono::duration<double> convert_SSA_runtime =
    std::chrono::duration<double>(convert_SSA_stop - convert_SSA_start);
  log.status() << "Runtime Convert SSA: " << convert_SSA_runtime.count() << "s"
               << messaget::eom;
}

void symex_target_equationt::convert_assignments(
  decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    if(step.is_assignment() && !step.ignore && !step.converted)
    {
      log.conditional_output(log.debug(), [&step](messaget::mstreamt &mstream) {
        step.output(mstream);
        mstream << messaget::eom;
      });

      decision_procedure.set_to_true(step.cond_expr);
      step.converted = true;
      with_solver_hardness(
        decision_procedure, hardness_register_ssa(step_index, step));
    }
    ++step_index;
  }
}

void symex_target_equationt::convert_decls(
  decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    if(step.is_decl() && !step.ignore && !step.converted)
    {
      // The result is not used, these have no impact on
      // the satisfiability of the formula.
      decision_procedure.handle(step.cond_expr);
      decision_procedure.handle(
        equal_exprt{step.ssa_full_lhs, step.ssa_full_lhs});
      step.converted = true;
      with_solver_hardness(
        decision_procedure, hardness_register_ssa(step_index, step));
    }
    ++step_index;
  }
}

void symex_target_equationt::convert_guards(
  decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    if(step.ignore)
      step.guard_handle = false_exprt();
    else
    {
      log.conditional_output(log.debug(), [&step](messaget::mstreamt &mstream) {
        step.output(mstream);
        mstream << messaget::eom;
      });

      step.guard_handle = decision_procedure.handle(step.guard);
      with_solver_hardness(
        decision_procedure, hardness_register_ssa(step_index, step));
    }
    ++step_index;
  }
}

void symex_target_equationt::convert_assumptions(
  decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    if(step.is_assume())
    {
      if(step.ignore)
        step.cond_handle = true_exprt();
      else
      {
        log.conditional_output(
          log.debug(), [&step](messaget::mstreamt &mstream) {
            step.output(mstream);
            mstream << messaget::eom;
          });

        step.cond_handle = decision_procedure.handle(step.cond_expr);

        with_solver_hardness(
          decision_procedure, hardness_register_ssa(step_index, step));
      }
    }
    ++step_index;
  }
}

void symex_target_equationt::convert_goto_instructions(
  decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    if(step.is_goto())
    {
      if(step.ignore)
        step.cond_handle = true_exprt();
      else
      {
        log.conditional_output(
          log.debug(), [&step](messaget::mstreamt &mstream) {
            step.output(mstream);
            mstream << messaget::eom;
          });

        step.cond_handle = decision_procedure.handle(step.cond_expr);
        with_solver_hardness(
          decision_procedure, hardness_register_ssa(step_index, step));
      }
    }
    ++step_index;
  }
}

namespace
{
// Experiment (POR as a formula plug-in): IEKKE_DROP_POR_ALL leaves out every
// constraint the POR adds, its support definitions included, to compare the
// remaining formula with the no-POR one.
bool is_por_constraint(const SSA_stept &step)
{
  return step.comment == "atomic_block_canonical" || step.comment == "abr" ||
         step.comment == "abw" || step.comment == "lw canonical" ||
         step.comment == "winr canonical" || step.comment == "nrp canonical" ||
         step.comment == "low canonical" || step.comment == "obs canonical" ||
         step.comment == "por range" || step.comment == "por first-read" ||
         step.comment == "clock-por" || step.comment == "clock-por-rf";
}
bool drop_por_all()
{
  static const bool b = getenv("IEKKE_DROP_POR_ALL") != nullptr;
  return b;
}
} // namespace

// Experiment (mixed POR/no-POR portfolio): IEKKE_POR_LAST converts every POR
// constraint after the goals, so the DIMACS is the no-POR formula followed by
// the POR clauses as a suffix, which a solver can leave out.
bool iekke_por_last()
{
  static const bool b = getenv("IEKKE_POR_LAST") != nullptr;
  return b;
}

bool symex_target_equationt::split_suffix(const SSA_stept &step) const
{
  static const bool mm = getenv("IEKKE_MM_SPLIT") != nullptr;
  return is_por_constraint(step) || step.comment == "cs-reduction constraint" ||
         step.comment == "hb lemma" || step.comment == "corr lemma" ||
      step.comment == "rmw lemma" ||
         (mm && memory_model_steps.count(&step) != 0);
}

void symex_target_equationt::convert_constraints(
  decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    // The canonicality constraints are left to convert_canonical_constraints.
    // The windowed encoding's support structure ("por range", "por
    // first-read") is converted here, next to the exec literals it depends
    // on: the formula is the same either way, but the SAT variable numbering
    // is not, and Glucose is sensitive to it.
    if(iekke_por_last() && step.is_constraint() && split_suffix(step))
    {
      ++step_index;
      continue;
    }
    if(drop_por_all() && step.is_constraint() && split_suffix(step))
    {
      step.converted = true;
      ++step_index;
      continue;
    }
    if(step.is_constraint() && !step.ignore && !step.converted
       && step.comment != "atomic_block_canonical"
       && step.comment != "abr"
       && step.comment != "abw"
       && step.comment != "lw canonical"
       && step.comment != "winr canonical"
       && step.comment != "nrp canonical"
       && step.comment != "low canonical"
       && step.comment != "obs canonical")
    {
      log.conditional_output(log.debug(), [&step](messaget::mstreamt &mstream) {
        step.output(mstream);
        mstream << messaget::eom;
      });

      decision_procedure.set_to_true(step.cond_expr);
      step.converted = true;

      with_solver_hardness(
        decision_procedure, hardness_register_ssa(step_index, step));
    }
    ++step_index;
  }
}

void symex_target_equationt::convert_canonical_constraints(
  decision_proceduret &decision_procedure)
{
  std::size_t dropped_canonical = 0;
  // Three passes: the POR constraints, then the cs-reduction constraints
  // (IEKKE_CS_CONSTRAINT), then the static ordering lemmas (IEKKE_HB_LEMMA,
  // IEKKE_CORR), so each is a contiguous range of the DIMACS.
  // IEKKE_DROP_CS leaves the cs-reduction constraints out.
  static const bool drop_cs = getenv("IEKKE_DROP_CS") != nullptr;
  for(int pass = 0; pass < 3; ++pass)
  {
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    const bool cs_step = step.comment == "cs-reduction constraint";
    const bool lemma_step =
      step.comment == "hb lemma" || step.comment == "corr lemma" ||
      step.comment == "rmw lemma";
    if((cs_step ? 1 : lemma_step ? 2 : 0) != pass)
    {
      ++step_index;
      continue;
    }
    if(cs_step && drop_cs)
    {
      step.converted = true;
      ++step_index;
      continue;
    }
    if(step.is_constraint() && !step.ignore && !step.converted
       && split_suffix(step))
    {
      log.conditional_output(log.debug(), [&step](messaget::mstreamt &mstream) {
        step.output(mstream);
        mstream << messaget::eom;
      });

      // Experiment (mixed POR/no-POR portfolio): IEKKE_DROP_CANONICAL keeps
      // the POR support definitions but drops the pruning itself.
      static const bool drop_canonical =
        getenv("IEKKE_DROP_CANONICAL") != nullptr;
      if(drop_canonical && step.comment == "atomic_block_canonical")
      {
        step.converted = true;
        ++dropped_canonical;
        ++step_index;
        continue;
      }
      decision_procedure.set_to_true(step.cond_expr);
      step.converted = true;

      with_solver_hardness(
        decision_procedure, hardness_register_ssa(step_index, step));
    }
    ++step_index;
  }
  }
  if(dropped_canonical != 0)
    std::cerr << "IEKKE_DROP_CANONICAL: dropped " << dropped_canonical
              << " canonicality constraints\n";
}

void symex_target_equationt::convert_assertions(
  decision_proceduret &decision_procedure,
  bool optimized_for_single_assertions)
{
  // we find out if there is only _one_ assertion,
  // which allows for a simpler formula

  std::size_t number_of_assertions=count_assertions();

  if(number_of_assertions==0)
    return;

  if(number_of_assertions == 1 && optimized_for_single_assertions)
  {
    std::size_t step_index = 0;
    for(auto &step : SSA_steps)
    {
      set_clause_key(step);
      // hide already converted assertions in the error trace
      if(step.is_assert() && step.converted)
        step.hidden = true;

      if(step.is_assert() && !step.ignore && !step.converted)
      {
        step.converted = true;
        decision_procedure.set_to_false(step.cond_expr);
        step.cond_handle = false_exprt();

        with_solver_hardness(
          decision_procedure, hardness_register_ssa(step_index, step));
        return; // prevent further assumptions!
      }
      else if(step.is_assume())
      {
        decision_procedure.set_to_true(step.cond_expr);

        with_solver_hardness(
          decision_procedure, hardness_register_ssa(step_index, step));
      }
      ++step_index;
    }

    UNREACHABLE; // unreachable
  }

  // We do (NOT a1) OR (NOT a2) ...
  // where the a's are the assertions
  or_exprt::operandst disjuncts;
  disjuncts.reserve(number_of_assertions);

  exprt assumption=true_exprt();

  std::vector<goto_programt::const_targett> involved_steps;

  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    // hide already converted assertions in the error trace
    if(step.is_assert() && step.converted)
      step.hidden = true;

    if(step.is_assert() && !step.ignore && !step.converted)
    {
      step.converted = true;

      log.conditional_output(log.debug(), [&step](messaget::mstreamt &mstream) {
        step.output(mstream);
        mstream << messaget::eom;
      });

      implies_exprt implication(
        assumption,
        step.cond_expr);

      // do the conversion
      step.cond_handle = decision_procedure.handle(implication);

      with_solver_hardness(
        decision_procedure,
        [&involved_steps, &step](solver_hardnesst &hardness) {
          involved_steps.push_back(step.source.pc);
        });

      // store disjunct
      disjuncts.push_back(not_exprt(step.cond_handle));
    }
    else if(step.is_assume())
    {
      // the assumptions have been converted before
      // avoid deep nesting of ID_and expressions
      if(assumption.id()==ID_and)
        assumption.copy_to_operands(step.cond_handle);
      else
        assumption = and_exprt(assumption, step.cond_handle);

      with_solver_hardness(
        decision_procedure,
        [&involved_steps, &step](solver_hardnesst &hardness) {
          involved_steps.push_back(step.source.pc);
        });
    }
  }

  const auto assertion_disjunction = disjunction(disjuncts);
  // the below is 'true' if there are no assertions
  if(!assertion_handles_only)
    decision_procedure.set_to_true(assertion_disjunction);

  with_solver_hardness(
    decision_procedure,
    [&assertion_disjunction, &involved_steps](solver_hardnesst &hardness) {
      hardness.register_assertion_ssas(assertion_disjunction, involved_steps);
    });
}

void symex_target_equationt::convert_function_calls(
  decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    if(!step.ignore)
    {
      and_exprt::operandst conjuncts;
      step.converted_function_arguments.reserve(step.ssa_function_arguments.size());

      for(const auto &arg : step.ssa_function_arguments)
      {
        if(arg.is_constant() ||
           arg.id()==ID_string_constant)
          step.converted_function_arguments.push_back(arg);
        else
        {
          const irep_idt identifier="symex::args::"+std::to_string(argument_count++);
          symbol_exprt symbol(identifier, arg.type());

          // Symbol on the left: set_to binds the fresh symbol to the
          // argument's own literals instead of giving it new bits and
          // asserting a bitwise equality. It is only read back for the trace.
          equal_exprt eq(symbol, arg);
          merge_irep(eq);

          decision_procedure.set_to(eq, true);
          conjuncts.push_back(eq);
          step.converted_function_arguments.push_back(symbol);
        }
      }
      with_solver_hardness(
        decision_procedure,
        [step_index, &conjuncts, &step](solver_hardnesst &hardness) {
          hardness.register_ssa(
            step_index, conjunction(conjuncts), step.source.pc);
        });
    }
    ++step_index;
  }
}

void symex_target_equationt::convert_io(decision_proceduret &decision_procedure)
{
  std::size_t step_index = 0;
  for(auto &step : SSA_steps)
  {
    set_clause_key(step);
    if(!step.ignore)
    {
      and_exprt::operandst conjuncts;
      for(const auto &arg : step.io_args)
      {
        if(arg.is_constant() ||
           arg.id()==ID_string_constant)
          step.converted_io_args.push_back(arg);
        else
        {
          const irep_idt identifier =
            "symex::io::" + std::to_string(io_count++);
          symbol_exprt symbol(identifier, arg.type());

          // Symbol on the left: set_to binds the fresh symbol to the
          // argument's own literals instead of giving it new bits and
          // asserting a bitwise equality. It is only read back for the trace.
          equal_exprt eq(symbol, arg);
          merge_irep(eq);

          decision_procedure.set_to(eq, true);
          conjuncts.push_back(eq);
          step.converted_io_args.push_back(symbol);
        }
      }
      with_solver_hardness(
        decision_procedure,
        [step_index, &conjuncts, &step](solver_hardnesst &hardness) {
          hardness.register_ssa(
            step_index, conjunction(conjuncts), step.source.pc);
        });
    }
    ++step_index;
  }
}

/// Merging causes identical ireps to be shared.
/// This is only enabled if the definition SHARING is defined.
/// \param SSA_step The step you want to have shared values.
void symex_target_equationt::merge_ireps(SSA_stept &SSA_step)
{
  merge_irep(SSA_step.guard);

  merge_irep(SSA_step.ssa_lhs);
  merge_irep(SSA_step.ssa_full_lhs);
  merge_irep(SSA_step.original_full_lhs);
  merge_irep(SSA_step.ssa_rhs);

  merge_irep(SSA_step.cond_expr);

  for(auto &step : SSA_step.io_args)
    merge_irep(step);

  for(auto &arg : SSA_step.ssa_function_arguments)
    merge_irep(arg);

  // converted_io_args is merged in convert_io
}

void symex_target_equationt::output(std::ostream &out) const
{
  for(const auto &step : SSA_steps)
  {
    step.output(out);
    out << "--------------\n";
  }
}

void symex_target_equationt::compute_clause_keys()
{
  clause_keys.clear();
  constraint_location.clear();
  // LAZYPO_SPLIT_LOCATION: a constraint whose event symbols all name one shared
  // location (x#3, x#3$rclk$8 -> x) gets origin 1000 + that location's index;
  // several locations, or none: -1. Guards, choice and spawn symbols are neutral.
  // LAZYPO_SPLIT_PAIR: a constraint's origin is the set of threads of the
  // events it relates (symbols defined by those threads' steps; a clock symbol
  // stands for its event): one thread t -> t; two threads t < u -> the pair
  // 3000 + 100t + u; three or more -> -1 (global); none -> -1.
  if(getenv("LAZYPO_SPLIT_PAIR") != nullptr)
  {
    // the initial state -- what main writes before it creates any thread -- is
    // common knowledge, ordered before everything: it links no components, so its
    // symbols get no thread (LAZYPO_SPLIT_PAIR_WITH_INIT keeps them as thread 0)
    static const bool with_init = getenv("LAZYPO_SPLIT_PAIR_WITH_INIT") != nullptr;
    // LAZYPO_OBSERVER: main's steps after its last thread creation (joins, the
    // final check) observe the result and link no components either
    static const bool observer = getenv("LAZYPO_OBSERVER") != nullptr;
    const SSA_stept *last_spawn = nullptr;
    for(const auto &step : SSA_steps)
      if(step.is_spawn() && step.source.thread_nr == 0)
        last_spawn = &step;
    std::unordered_map<irep_idt, unsigned> thread_of;
    bool spawned = false, after_last_spawn = false;
    for(const auto &step : SSA_steps)
    {
      if(step.is_spawn())
        spawned = true;
      if(&step == last_spawn)
        after_last_spawn = true;
      if(step.ssa_lhs.is_not_nil() && !step.is_constraint())
      {
        if(!with_init && !spawned && step.source.thread_nr == 0)
          continue;
        if(observer && after_last_spawn && step.source.thread_nr == 0)
          continue;
        thread_of[step.ssa_lhs.get_identifier()] = step.source.thread_nr;
      }
    }
    // the threads of an event symbol (a clock stands for its event)
    auto event_thread = [&](const irep_idt &id, unsigned &t) {
      std::string n = id2string(id);
      for(const char *suffix : {"$wclk$", "$rclk$"})
      {
        const auto p = n.find(suffix);
        if(p != std::string::npos)
          n = n.substr(0, p);
      }
      const auto it = thread_of.find(n);
      if(it == thread_of.end())
        return false;
      t = it->second;
      return true;
    };
    // a read-from or write-order choice belongs to the threads of the events
    // that the constraints defining it relate (rf(r, w): r's and w's threads);
    // a constraint naming only choices then gets the union of those threads
    std::unordered_map<irep_idt, std::set<unsigned>> choice_threads;
    for(const auto &step : SSA_steps)
    {
      if(!step.is_constraint())
        continue;
      find_symbols_sett symbols;
      find_symbols(step.cond_expr, symbols);
      std::set<unsigned> threads;
      std::vector<irep_idt> choices;
      for(const auto &id : symbols)
      {
        unsigned t;
        if(id2string(id).rfind("memory_model::choice_", 0) == 0)
          choices.push_back(id);
        else if(event_thread(id, t))
          threads.insert(t);
      }
      // only the constraint that defines the choice: rf/rfi for rf(r, w),
      // ws for a write order -- they relate exactly the two events
      const bool defining =
        step.comment == "rf" || step.comment == "rfi" || step.comment == "ws";
      if(defining && choices.size() == 1 && !threads.empty())
        choice_threads[choices.front()].insert(threads.begin(), threads.end());
    }
    std::map<int, std::size_t> census;
    for(const auto &step : SSA_steps)
    {
      if(!step.is_constraint())
        continue;
      find_symbols_sett symbols;
      find_symbols(step.cond_expr, symbols);
      std::set<unsigned> threads;
      for(const auto &id : symbols)
      {
        const auto c = choice_threads.find(id);
        if(c != choice_threads.end())
        {
          threads.insert(c->second.begin(), c->second.end());
          continue;
        }
        std::string n = id2string(id);
        for(const char *suffix : {"$wclk$", "$rclk$"})
        {
          const auto p = n.find(suffix);
          if(p != std::string::npos)
            n = n.substr(0, p);
        }
        const auto it = thread_of.find(n);
        if(it != thread_of.end())
          threads.insert(it->second);
      }
      int origin = -1;
      if(threads.size() == 1)
        origin = (int)*threads.begin();
      else if(threads.size() == 2)
        origin = 3000 + 100 * (int)*threads.begin() + (int)*threads.rbegin();
      constraint_location[&step] = origin;
      ++census[origin];
      if(getenv("LAZYPO_PROBE_LIST") != nullptr)
        std::cerr << "pair-origin " << origin << " " << step.comment << "\n";
    }
  }
  else
  // LAZYPO_SPLIT_CATEGORY: the origin of a constraint is 2000 + the index of
  // its category (its comment: po, rf, fr, ws, ...), to measure each share
  if(getenv("LAZYPO_SPLIT_CATEGORY") != nullptr)
  {
    std::map<std::string, int> index;
    for(const auto &step : SSA_steps)
    {
      if(!step.is_constraint())
        continue;
      const auto ins = index.emplace(step.comment, (int)index.size());
      constraint_location[&step] = 2000 + ins.first->second;
      if(ins.second)
        std::cerr << "category " << 2000 + ins.first->second << " " << step.comment
                  << "\n";
    }
  }
  else if(getenv("LAZYPO_SPLIT_LOCATION") != nullptr)
  {
    std::map<std::string, int> index;
    for(const auto &step : SSA_steps)
    {
      if(!step.is_constraint())
        continue;
      find_symbols_sett symbols;
      find_symbols(step.cond_expr, symbols);
      std::string loc;
      bool multi = false;
      for(const auto &id : symbols)
      {
        const std::string n = id2string(id);
        if(n.find("spwnclk") != std::string::npos || n.find("guard") != std::string::npos ||
           n.rfind("memory_model::", 0) == 0 || n.rfind("goto_symex::", 0) == 0)
          continue;
        const auto h = n.find('#');
        if(h == std::string::npos)
          continue;
        const std::string base = n.substr(0, h);
        if(loc.empty())
          loc = base;
        else if(loc != base)
          multi = true;
      }
      if(loc.empty() || multi)
      {
        if(getenv("LAZYPO_PROBE_LIST") != nullptr)
          std::cerr << "unlocated " << (multi ? "multi " : "none ") << step.comment << "\n";
        continue;
      }
      const auto ins = index.emplace(loc, (int)index.size());
      constraint_location[&step] = 1000 + ins.first->second;
      if(getenv("LAZYPO_PROBE_LIST") != nullptr && ins.second)
        std::cerr << "location " << 1000 + ins.first->second << " " << loc << "\n";
    }
  }
  if(!clause_order::enabled())
    return;
  // a statement's key is its position; a constraint's is just after the last
  // statement defining a symbol it mentions (a clock symbol stands for its
  // event's SSA name), or its own position when it mentions none
  std::unordered_map<irep_idt, double> defined_at;
  double i = 0;
  for(const auto &step : SSA_steps)
  {
    clause_keys[&step] = i;
    if(step.ssa_lhs.is_not_nil())
      defined_at[step.ssa_lhs.get_identifier()] = i;
    i += 1;
  }
  for(const auto &step : SSA_steps)
  {
    if(!step.is_constraint())
      continue;
    // LAZYPO_INTERLEAVE=first: just after the FIRST statement defining a
    // symbol it mentions, instead of the last
    static const bool first = [] {
      const char *v = getenv("LAZYPO_INTERLEAVE");
      return v != nullptr && std::string(v) == "first";
    }();
    double anchor = -1;
    find_symbols_sett symbols;
    find_symbols(step.cond_expr, symbols);
    for(const auto &id : symbols)
    {
      std::string name = id2string(id);
      for(const char *suffix : {"$wclk$", "$rclk$", "$spwnclk$"})
      {
        const auto p = name.find(suffix);
        if(p != std::string::npos)
          name = name.substr(0, p);
      }
      const auto it = defined_at.find(name);
      if(
        it != defined_at.end() &&
        (anchor < 0 || (first ? it->second < anchor : it->second > anchor)))
        anchor = it->second;
    }
    if(anchor >= 0)
      clause_keys[&step] = anchor + 0.5;
  }
}

void symex_target_equationt::set_clause_key(const SSA_stept &step) const
{
  clause_order::por =
    step.is_constraint() && step.comment.rfind("clock-por", 0) == 0;
  clause_order::thread = step.is_constraint() ? -1 : (int)step.source.thread_nr;
  ++clause_order::step;
  if(step.is_constraint())
  {
    const auto it = constraint_location.find(&step);
    if(it != constraint_location.end())
      clause_order::thread = it->second;
  }
  const auto it = clause_keys.find(&step);
  if(it != clause_keys.end())
    clause_order::key = it->second;
}
