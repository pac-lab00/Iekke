/*******************************************************************\

Module: Sequential-prefix folding (--fold-prefix)

Author: Gennaro Parlato, gennaro.parlato@unimol.it

\*******************************************************************/

/// \file
/// Sequential-prefix folding; see prefix_fold.h

#include "prefix_fold.h"

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/namespace.h>
#include <util/pointer_offset_size.h>
#include <util/exception_utils.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>

#include "goto_symex_is_constant.h"
#include "goto_symex_state.h"
#include "symex_config.h"
#include "symex_target_equation.h"

/// array_of with a constant size up to this many elements is expanded to an
/// array literal, so that updates of it simplify to a constant
static const mp_integer max_expanded_elements = 4096;

/// A byte update at offset 0 of a union with a value of one of its member
/// types that is as wide as the union overwrites every byte: it is that
/// member's union value, whatever the old bytes were. The C front end
/// initialises a static union this way (nondet bytes, then the first member),
/// so pthread_mutex_t globals need it to fold.
static bool covering_union_update(exprt &expr, const namespacet &ns)
{
  if(
    expr.id() != ID_byte_update_little_endian &&
    expr.id() != ID_byte_update_big_endian)
    return false;
  const byte_update_exprt &update = to_byte_update_expr(expr);
  const typet &type = ns.follow(update.op().type());
  if(type.id() != ID_union)
    return false;
  const auto offset = numeric_cast<mp_integer>(update.offset());
  if(!offset.has_value() || *offset != 0)
    return false;
  const auto union_bits = pointer_offset_bits(type, ns);
  const auto value_bits = pointer_offset_bits(update.value().type(), ns);
  if(!union_bits.has_value() || union_bits != value_bits)
    return false;
  for(const auto &component : to_union_type(type).components())
  {
    if(component.type() == update.value().type())
    {
      expr =
        union_exprt{component.get_name(), update.value(), update.op().type()};
      return true;
    }
  }
  return false;
}

static void expand_array_of(exprt &expr, const namespacet &ns)
{
  for(auto &op : expr.operands())
    expand_array_of(op, ns);

  if(covering_union_update(expr, ns))
    return;

  if(expr.id() != ID_array_of || expr.type().id() != ID_array)
    return;
  const auto size =
    numeric_cast<mp_integer>(to_array_type(expr.type()).size());
  if(!size.has_value() || *size < 0 || *size > max_expanded_elements)
    return;
  const exprt element = to_array_of_expr(expr).what();
  exprt::operandst elements(
    numeric_cast_v<std::size_t>(*size), element);
  expr = array_exprt{std::move(elements), to_array_type(expr.type())};
}

bool fold_prefix_evaluate(exprt &rhs, const namespacet &ns)
{
  if(goto_symex_is_constantt()(rhs))
    return true;
  exprt evaluated = rhs;
  expand_array_of(evaluated, ns);
  evaluated = simplify_expr(std::move(evaluated), ns);
  if(!goto_symex_is_constantt()(evaluated))
    return false;
  rhs = std::move(evaluated);
  return true;
}

void end_prefix_folding(
  goto_symex_statet &state,
  const namespacet &ns,
  const symex_configt &symex_config,
  const std::string &why)
{
  if(!state.fold_prefix)
    return;
  symex_target_equationt &target = *state.symex_target;
  state.fold_prefix = false;

  // Every folded write was made under a true path condition (see
  // l2_thread_write_encoding) and only constant branches were taken, so the
  // flush holds on every path. Anything else is a bug: refuse loudly rather
  // than emit a write only some paths see.
  if(!state.guard.is_true())
    throw unsupported_operation_exceptiont(
      "--fold-prefix: path condition not true at the end of the prefix");

  const exprt saved_cond = state.shared_write_cond;
  state.shared_write_cond = true_exprt{};
  state.record_events.push(true);
  for(const ssa_exprt &l1 : state.folded_prefix_writes)
  {
    exprt rhs = state.rename(exprt{l1}, ns).get();
    const ssa_exprt l2_lhs =
      state
        .assignment(
          l1,
          rhs,
          ns,
          symex_config.simplify_opt,
          symex_config.constant_propagation,
          symex_config.allow_pointer_unsoundness)
        .get();
    target.assignment(
      state.guard.as_expr(),
      l2_lhs,
      l2_lhs,
      l2_lhs.get_original_expr(),
      rhs,
      state.source,
      symex_targett::assignment_typet::HIDDEN);
  }
  state.record_events.pop();
  state.shared_write_cond = saved_cond;

  target.prefix_end_step = target.SSA_steps.size();
  state.fold_prefix_report =
    std::to_string(state.folded_prefix_count) + " shared writes to " +
    std::to_string(state.folded_prefix_writes.size()) +
    " objects folded, " + std::to_string(state.unfolded_prefix_count) +
    " kept, " + std::to_string(state.symbolic_prefix_values) +
    " symbolic values, " + std::to_string(state.exact_prefix_iterations) +
    " prefix loop iterations; prefix " + why;
  state.folded_prefix_writes.clear();
  state.folded_prefix_ids.clear();
}
