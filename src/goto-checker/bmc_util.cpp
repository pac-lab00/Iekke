/*******************************************************************\

Module: Bounded Model Checking Utilities

Author: Daniel Kroening, Peter Schrammel

\*******************************************************************/

/// \file
/// Bounded Model Checking Utilities

#include <regex>
#include <algorithm>
#include <string>
#include "bmc_util.h"

#include <solvers/sat/satcheck_mallob.h>
#include <util/pointer_expr.h>
#include <functional>
#include <unordered_set>
#include <fstream>
#include <sstream>
#include <util/config.h>

#include <util/json_stream.h>
#include <util/cprover_prefix.h>
#include <util/prefix.h>
#include <util/std_expr.h>
#include <util/ui_message.h>

#include <goto-programs/graphml_witness.h>
#include <goto-programs/yaml_witness.h>
#include <goto-programs/json_goto_trace.h>
#include <goto-programs/xml_goto_trace.h>

#include <goto-symex/build_goto_trace.h>
#include <goto-symex/lazy_po.h>
#include <goto-symex/memory_model_pso.h>
#include <goto-symex/memory_model_general.h>
#include <goto-symex/slice.h>
#include <goto-symex/thread_aware_slice.h>
#include <goto-symex/symex_target_equation.h>

#include <linking/static_lifetime_init.h>

#include <solvers/decision_procedure.h>
#include <solvers/flattening/boolbv.h>

#include <cstdlib>

#include <util/json_stream.h>
#include <util/make_unique.h>
#include <util/ui_message.h>

#include <cat/cat_parsing_driver.h>

#include "goto_symex_property_decider.h"
#include "symex_bmc.h"

#include "util/std_code.h"

#include <iostream>

void message_building_error_trace(messaget &log)
{
  log.status() << "Building error trace" << messaget::eom;
}

void build_error_trace(
  goto_tracet &goto_trace,
  const namespacet &ns,
  const symex_target_equationt &symex_target_equation,
  const decision_proceduret &decision_procedure,
  ui_message_handlert &ui_message_handler)
{
  messaget log(ui_message_handler);
  message_building_error_trace(log);

  build_goto_trace(symex_target_equation, decision_procedure, ns, goto_trace);
}

ssa_step_predicatet
ssa_step_matches_failing_property(const irep_idt &property_id)
{
  return [property_id](
           symex_target_equationt::SSA_stepst::const_iterator step,
           const decision_proceduret &decision_procedure) {
    return step->is_assert() && step->get_property_id() == property_id &&
           decision_procedure.get(step->cond_handle).is_false();
  };
}

void output_error_trace(
  const goto_tracet &goto_trace,
  const namespacet &ns,
  const trace_optionst &trace_options,
  ui_message_handlert &ui_message_handler)
{
  messaget msg(ui_message_handler);
  switch(ui_message_handler.get_ui())
  {
  case ui_message_handlert::uit::PLAIN:
    msg.result() << "Counterexample:" << messaget::eom;
    show_goto_trace(msg.result(), ns, goto_trace, trace_options);
    msg.result() << messaget::eom;
    break;

  case ui_message_handlert::uit::XML_UI:
  {
    const goto_trace_stept &last_step = goto_trace.get_last_step();
    property_infot info{
      last_step.pc, last_step.comment, property_statust::FAIL};
    xmlt xml_result = xml(last_step.property_id, info);
    convert(ns, goto_trace, xml_result.new_element());
    msg.result() << xml_result;
  }
  break;

  case ui_message_handlert::uit::JSON_UI:
  {
    json_stream_objectt &json_result =
      ui_message_handler.get_json_stream().push_back_stream_object();
    const goto_trace_stept &step = goto_trace.get_last_step();
    json_result["property"] = json_stringt(step.property_id);
    json_result["description"] = json_stringt(step.comment);
    json_result["status"] = json_stringt("failed");
    json_stream_arrayt &json_trace =
      json_result.push_back_stream_array("trace");
    convert<json_stream_arrayt>(ns, goto_trace, json_trace, trace_options);
  }
  break;
  }
}

/// The `content` of a YAML violation witness (goto-programs/yaml_witness.h);
/// the caller writes the entry and its metadata around it. Nothing is written
/// when the trace gives no violation a witness can point to.
void output_yaml_witness(
  const goto_tracet &goto_trace,
  const namespacet &ns,
  const optionst &options)
{
  const std::string yaml = options.get_option("yaml-witness");
  if(yaml.empty())
    return;

  std::ostringstream content;
  if(!yaml_violation_content(
       goto_trace, ns, content, options.get_bool_option("yaml-witness-values")))
    return;
  if(yaml == "-")
    std::cout << content.str();
  else
    std::ofstream(yaml) << content.str();
}

/// outputs an error witness in graphml format
void output_graphml(
  const goto_tracet &goto_trace,
  const namespacet &ns,
  const optionst &options)
{
  const std::string graphml = options.get_option("graphml-witness");
  if(graphml.empty())
    return;

  // __SZH_ADD_BEGIN__
  // FALSE proof not required in no-data-race
  //bool enable_datarace = options.get_bool_option("datarace");
  //if(enable_datarace)
  //  return;
  // __SZH_ADD_END__

  graphml_witnesst graphml_witness(ns);
  graphml_witness(goto_trace);

  std::string filename = options.get_option("filename");

  if(graphml == "-")
    write_graphml(graphml_witness.graph(), std::cout, filename, options);
  else
  {
    std::ofstream out(graphml);
    write_graphml(graphml_witness.graph(), out, filename, options);
  }
}

/// outputs a proof in graphml format
void output_graphml(
  const symex_target_equationt &symex_target_equation,
  const namespacet &ns,
  const optionst &options)
{
  const std::string graphml = options.get_option("graphml-witness");
  if(graphml.empty())
    return;

  // __SZH_ADD_BEGIN__
  // TRUE proof only required in no-overflow
  bool enable_overflow_check = options.get_bool_option("signed-overflow-check") || options.get_bool_option("unsigned-overflow-check");
  if(!enable_overflow_check)
    return;
  // __SZH_ADD_END__

  graphml_witnesst graphml_witness(ns);
  graphml_witness(symex_target_equation);

  std::string filename = options.get_option("filename");

  if(graphml == "-")
    write_graphml(graphml_witness.graph(), std::cout, filename, options);
  else
  {
    std::ofstream out(graphml);
    write_graphml(graphml_witness.graph(), out, filename, options);
  }
}

/// Hand the POR provenance to the SAT backend: for every auxiliary symbol the
/// reduction created, mark the SAT variables it was flattened into. The mapping
/// symbol -> literals is read from the flattening layer (boolean symbols from
/// prop_conv_solvert, bitvector symbols from the boolbv map), never guessed from
/// names at SAT level: after bit-blasting one symbol is several variables and
/// ordinary constraints introduce helpers of their own. Backends that ignore the
/// classification are unaffected.
void mark_por_variables(
  decision_proceduret &decision_procedure,
  propt &prop,
  message_handlert &message_handler)
{
  // IEKKE_VARMAP=file: write "var symbol bit" for every SAT variable that
  // carries a program symbol (conflict-heat measurement; changes nothing)
  if(const char *vm = getenv("IEKKE_VARMAP"))
  {
    if(auto *bb = dynamic_cast<boolbvt *>(&decision_procedure))
    {
      std::ofstream out(vm);
      for(const auto &m : bb->get_map().get_mapping())
      {
        std::size_t bit = 0;
        for(const auto &l : m.second.literal_map)
        {
          if(!l.is_constant())
            out << l.var_no() << ' ' << m.first << ' ' << bit << '\n';
          ++bit;
        }
      }
      for(const auto &s : bb->get_symbols())
        if(!s.second.is_constant())
          out << s.second.var_no() << ' ' << s.first << " b\n";
    }
  }
  // LAZYPO_PROBE_CLASSES: label clock bits and read-from choices for the
  // solver's statistics (measurement only, branching unchanged)
  if(getenv("LAZYPO_PROBE_CLASSES") != nullptr)
  {
    if(auto *bb = dynamic_cast<boolbvt *>(&decision_procedure))
    {
      std::size_t clock_bits = 0, rf_choices = 0;
      for(const auto &m : bb->get_map().get_mapping())
      {
        const std::string n = id2string(m.first);
        // shared-memory values (class 3): global or heap SSA symbols, not
        // locals (name::...), not internal or encoding symbols
        // local values (class 4): SSA symbols of a function's locals
        if(
          n.find('#') != std::string::npos && n.find("::") != std::string::npos &&
          n.find('$') == std::string::npos && n.rfind("goto_symex", 0) != 0 &&
          n.rfind("__CPROVER", 0) != 0)
        {
          if(getenv("LAZYPO_PROBE_LIST") != nullptr)
            std::cerr << "probe-label local " << n << "\n";
          for(const auto &l : m.second.literal_map)
            if(!l.is_constant())
              prop.set_probe_class(l, 4);
          continue;
        }
        if(
          n.find('#') != std::string::npos && n.find("::") == std::string::npos &&
          n.find('$') == std::string::npos && n.find('!') == std::string::npos &&
          n.find('\'') == std::string::npos && n.rfind("__CPROVER", 0) != 0 &&
          n.rfind("goto_symex", 0) != 0 && n.rfind("cs_T", 0) != 0)
        {
          // LAZYPO_PROBE_LIST: print what gets each label (mechanism check)
          if(getenv("LAZYPO_PROBE_LIST") != nullptr)
            std::cerr << "probe-label shared " << n << "\n";
          for(const auto &l : m.second.literal_map)
            if(!l.is_constant())
              prop.set_probe_class(l, 3);
          continue;
        }
        // the schedule: clocks of the hybrid, context-switch counters of the
        // round-robin encoding
        if(
          n.find("$wclk$") == std::string::npos &&
          n.find("$rclk$") == std::string::npos &&
          n.find("$spwnclk$") == std::string::npos && n.rfind("cs_T", 0) != 0)
          continue;
        if(getenv("LAZYPO_PROBE_LIST") != nullptr)
          std::cerr << "probe-label schedule " << n << "\n";
        for(const auto &l : m.second.literal_map)
          if(!l.is_constant())
          {
            prop.set_probe_class(l, 1);
            // LAZYPO_CLOCK_LAST: clock bits in the solver's fallback tier,
            // decided only when nothing else is left (measurement)
            if(getenv("LAZYPO_CLOCK_LAST") != nullptr)
              prop.set_por_variable(l);
            ++clock_bits;
          }
      }
      for(const auto &sym : bb->get_symbols())
      {
        if(sym.second.is_constant())
          continue;
        const std::string n = id2string(sym.first);
        if(n.rfind("memory_model::choice_rf", 0) == 0)
        {
          prop.set_probe_class(sym.second, 2);
          ++rf_choices;
        }
        else if(n.rfind("csge_T", 0) == 0)
        {
          prop.set_probe_class(sym.second, 1);
          ++clock_bits;
        }
      }
      messaget(message_handler).statistics()
        << "probe classes: " << clock_bits << " clock bits, " << rf_choices
        << " read-from choices" << messaget::eom;
      // LAZYPO_SPLIT_PAIR: the initial state -- version 1 of a global and its
      // write clock -- is common to all components (owner -5)
      if(getenv("LAZYPO_SPLIT_PAIR") != nullptr &&
         getenv("LAZYPO_SPLIT_PAIR_WITH_INIT") == nullptr)
      {
        for(const auto &m : bb->get_map().get_mapping())
        {
          const std::string n = id2string(m.first);
          const auto h = n.find('#');
          // LAZYPO_COMMON_SETUP: also the library's internal initial state and
          // the thread-creation clocks (setup, ordered before the threads run)
          static const bool setup = getenv("LAZYPO_COMMON_SETUP") != nullptr;
          if(setup && n.find("spwnclk") != std::string::npos)
          {
            for(const auto &l : m.second.literal_map)
              prop.set_owner(l, -5);
            continue;
          }
          if(h == std::string::npos || n.find("::") != std::string::npos ||
             (!setup && n.rfind("__CPROVER", 0) == 0) || n.rfind("goto_symex", 0) == 0)
            continue;
          const std::string rest = n.substr(h + 1);
          if(rest == "1" || rest.rfind("1$wclk$", 0) == 0)
            for(const auto &l : m.second.literal_map)
              prop.set_owner(l, -5);
        }
      }
      // LAZYPO_RR_SLOTS: round-robin variables (names ..._T<t>_L<l>[_N<n>]_R<r>...)
      // belong to the slot (round r, thread t)
      if(getenv("LAZYPO_RR_SLOTS") != nullptr)
      {
        static const std::regex slot("_T([0-9]+)_L[0-9]+(_N[0-9]+)?_R([0-9]+)");
        std::size_t labelled = 0;
        for(const auto &m : bb->get_map().get_mapping())
        {
          const std::string n = id2string(m.first);
          std::smatch g;
          static const bool list = std::string(getenv("LAZYPO_RR_SLOTS")) == "list";
          if(!std::regex_search(n, g, slot))
          {
            if(list) std::cerr << "rr-unlabelled " << n << "\n";
            continue;
          }
          if(list) std::cerr << "rr-slot " << n << "\n";
          const int t = std::stoi(g[1]), r = std::stoi(g[3]);
          if(t >= 100)
            continue;
          for(const auto &l : m.second.literal_map)
            prop.set_owner(l, 10000 + 100 * r + t);
          ++labelled;
        }
        // boolean symbols (the Ex_ execution flags) live in a separate map
        std::size_t flags = 0;
        for(const auto &sym : bb->get_symbols())
        {
          const std::string n = id2string(sym.first);
          std::smatch g;
          if(!std::regex_search(n, g, slot))
            continue;
          const int t = std::stoi(g[1]), r = std::stoi(g[3]);
          if(t < 100)
          {
            prop.set_owner(sym.second, 10000 + 100 * r + t);
            ++flags;
          }
        }
        messaget(message_handler).statistics()
          << "round-robin slots: " << flags << " flags, " << labelled << " symbols labelled" << messaget::eom;
      }
      if(getenv("LAZYPO_THREAD_SPLIT") != nullptr && getenv("LAZYPO_PROBE_LIST") != nullptr)
      {
        for(const auto &m : bb->get_map().get_mapping())
          if(!m.second.literal_map.empty())
            std::cerr << "owner " << m.first << " "
                      << prop.get_owner(m.second.literal_map.front()) << "\n";
        for(const auto &sym : bb->get_symbols())
          std::cerr << "owner " << sym.first << " " << prop.get_owner(sym.second) << "\n";
      }
    }
  }
  const auto &por_symbols = por_auxiliary_symbols();
  if(por_symbols.empty())
    return;

  messaget log(message_handler);

  auto *boolbv = dynamic_cast<boolbvt *>(&decision_procedure);
  if(boolbv == nullptr)
  {
    log.warning() << "POR provenance: flattening layer does not expose a "
                     "literal map, variables left unclassified"
                  << messaget::eom;
    return;
  }

  std::size_t marked_symbols = 0, marked_variables = 0;

  for(const auto &sym : por_symbols)
  {
    const irep_idt &identifier = sym.get_identifier();

    if(sym.type().id() == ID_bool)
    {
      const auto &symbols = boolbv->get_symbols();
      const auto it = symbols.find(identifier);
      if(it == symbols.end())
        continue;
      if(it->second.is_constant())
        continue;
      prop.set_por_variable(it->second);
      ++marked_symbols;
      ++marked_variables;
    }
    else
    {
      const auto entry = boolbv->get_map().get_map_entry(identifier);
      if(!entry.has_value())
        continue;
      ++marked_symbols;
      for(const auto &literal : entry->get().literal_map)
      {
        if(literal.is_constant())
          continue;
        prop.set_por_variable(literal);
        ++marked_variables;
      }
    }
  }

  log.statistics() << "POR provenance: " << marked_variables
                   << " SAT variables classified from " << marked_symbols
                   << " of " << por_symbols.size() << " auxiliary symbols"
                   << messaget::eom;
}

void convert_symex_target_equation(
  symex_target_equationt &equation,
  decision_proceduret &decision_procedure,
  message_handlert &message_handler)
{
  messaget msg(message_handler);
  msg.status() << "converting SSA" << messaget::eom;

  equation.convert(decision_procedure);
}

std::unique_ptr<memory_model_baset>
get_memory_model(const optionst &options, const namespacet &ns)
{
  const std::string mm = options.get_option("mm");

  if(mm.empty() || mm == "sc")
    return util_make_unique<memory_model_sct>(ns);
  else if(mm == "tso")
    return util_make_unique<memory_model_tsot>(ns);
  else if(mm == "pso")
    return util_make_unique<memory_model_psot>(ns);
// __SZH_ADD_BEGIN__
  else // is this a .cat file?
  {
    cat_parsing_drivert cat_parser;
    cat_parser.mm_flag = options.get_bool_option("mm-flag");

    if(cat_parser.parse(mm))
    {
      std::cout << "cat parsing failed: " << mm << "\n";
      std::exit(1);
    }
    cat_parser.get_module().remove_unnecessary();
    cat_parser.get_module().build_propagate_map_all();

    bool strict_guard = options.get_bool_option("mm-strict-guard");
    bool enable_cutting = options.get_bool_option("mm-cutting");

    return util_make_unique<memory_model_generalt>(ns, cat_parser.get_module(), strict_guard, enable_cutting);
  }
// __SZH_ADD_END__
}

void setup_symex(
  symex_bmct &symex,
  const namespacet &ns,
  const optionst &options,
  ui_message_handlert &ui_message_handler)
{
  messaget msg(ui_message_handler);
  const symbolt *init_symbol;
  if(!ns.lookup(INITIALIZE_FUNCTION, init_symbol))
    symex.language_mode = init_symbol->mode;

  msg.status() << "Starting Bounded Model Checking" << messaget::eom;

  symex.last_source_location.make_nil();

  symex.unwindset.parse_unwind(options.get_option("unwind"));
  symex.unwindset.parse_unwindset(
    options.get_list_option("unwindset"), ui_message_handler);
}

void slice(
  symex_bmct &symex,
  symex_target_equationt &symex_target_equation,
  const namespacet &ns,
  const optionst &options,
  ui_message_handlert &ui_message_handler)
{
  messaget msg(ui_message_handler);

  // any properties to check at all?
  if(symex_target_equation.has_threads())
  {
    // The sequential slicers are not safe here. ::slice follows intra-thread
    // data dependence only, and --full-slice runs on the goto program before
    // symex with no thread awareness at all -- on
    // 28-race_reach_81-list_racing it turns a two-second FAILED into
    // SUCCESSFUL, because a write whose only reader is another thread has no
    // local use and looks dead. So this used to decline to slice, which left
    // --slice-formula a silent no-op on every concurrent benchmark.
    //
    // thread_aware_slice keeps the property, every shared access, and
    // everything feeding one; see its header for why that is exactly what the
    // round-robin encoding requires, lazy_po having already emitted
    // constraints that name those symbols.
    if(options.get_bool_option("slice-formula"))
    {
      const std::size_t removed = thread_aware_slice(symex_target_equation);
      msg.statistics() << "thread-aware slicing removed " << removed
                       << " assignments" << messaget::eom;
    }
    else if(options.get_bool_option("fold-prefix"))
    {
      // the folded prefix's assignments nothing reads any more
      const std::size_t removed = thread_aware_slice(
        symex_target_equation, symex_target_equation.prefix_end_step);
      msg.statistics() << "prefix slicing removed " << removed
                       << " assignments" << messaget::eom;
    }
    else
    {
      msg.statistics() << "no slicing due to threads" << messaget::eom;
    }
  }
  else
  {
    if(options.get_bool_option("slice-formula"))
    {
      ::slice(symex_target_equation);
      msg.statistics() << "slicing removed "
                       << symex_target_equation.count_ignored_SSA_steps()
                       << " assignments" << messaget::eom;
    }
    else
    {
      if(options.get_bool_option("simple-slice"))
      {
        simple_slice(symex_target_equation);
        msg.statistics() << "simple slicing removed "
                         << symex_target_equation.count_ignored_SSA_steps()
                         << " assignments" << messaget::eom;
      }
    }
  }
  msg.statistics() << "Generated " << symex.get_total_vccs() << " VCC(s), "
                   << symex.get_remaining_vccs()
                   << " remaining after simplification" << messaget::eom;
}

void update_properties_status_from_symex_target_equation(
  propertiest &properties,
  std::unordered_set<irep_idt> &updated_properties,
  const symex_target_equationt &equation)
{
  for(const auto &step : equation.SSA_steps)
  {
    if(!step.is_assert())
      continue;

    irep_idt property_id = step.get_property_id();
    CHECK_RETURN(!property_id.empty());

    // Don't update status of properties that are constant 'false';
    // we wouldn't have traces for them.
    const auto status = step.cond_expr.is_true() ? property_statust::PASS
                                                 : property_statust::UNKNOWN;
    auto emplace_result = properties.emplace(
      property_id, property_infot{step.source.pc, step.comment, status});

    if(emplace_result.second)
    {
      updated_properties.insert(property_id);
    }
    else
    {
      property_infot &property_info = emplace_result.first->second;
      property_statust old_status = property_info.status;
      property_info.status |= status;

      if(property_info.status != old_status)
        updated_properties.insert(property_id);
    }
  }
}

void update_status_of_not_checked_properties(
  propertiest &properties,
  std::unordered_set<irep_idt> &updated_properties)
{
  for(auto &property_pair : properties)
  {
    if(property_pair.second.status == property_statust::NOT_CHECKED)
    {
      // This could be a NOT_CHECKED, NOT_REACHABLE or PASS,
      // but the equation doesn't give us precise information.
      property_pair.second.status = property_statust::PASS;
      updated_properties.insert(property_pair.first);
    }
  }
}

void update_status_of_unknown_properties(
  propertiest &properties,
  std::unordered_set<irep_idt> &updated_properties)
{
  for(auto &property_pair : properties)
  {
    if(property_pair.second.status == property_statust::UNKNOWN)
    {
      // This could have any status except NOT_CHECKED.
      // We consider them PASS because we do verification modulo bounds.
      property_pair.second.status = property_statust::PASS;
      updated_properties.insert(property_pair.first);
    }
  }
}

void output_coverage_report(
  const std::string &cov_out,
  const abstract_goto_modelt &goto_model,
  const symex_bmct &symex,
  ui_message_handlert &ui_message_handler)
{
  if(
    !cov_out.empty() &&
    symex.output_coverage_report(goto_model.get_goto_functions(), cov_out))
  {
    messaget log(ui_message_handler);
    log.error() << "Failed to write symex coverage report to '" << cov_out
                << "'" << messaget::eom;
  }
}


/// Number of distinct objects the pointer encoding will have to register.
///
/// \ref pointer_logict::add_object strips index and member expressions and
/// numbers what is left, so the objects are the distinct bases of the
/// address-of expressions occurring in the equation. Counting them here, before
/// flattening, is what lets object_bits be sized to the program rather than
/// left at the language default.
///
/// Iterative rather than recursive, and keyed on the irep hash rather than a
/// rendered string: this runs over the whole equation, which on the benchmarks
/// that actually need it is upwards of 180000 steps.
static std::size_t count_addressed_objects(const symex_target_equationt &equation)
{
  std::unordered_set<exprt, irep_hash> objects;
  std::vector<const exprt *> work;

  const auto walk = [&](const exprt &root) {
    work.push_back(&root);
    while(!work.empty())
    {
      const exprt &expr = *work.back();
      work.pop_back();

      if(expr.id() == ID_address_of && expr.operands().size() == 1)
      {
        // strip index/member exactly as pointer_logict::add_object does
        const exprt *base = &expr.operands().front();
        while(
          (base->id() == ID_index || base->id() == ID_member) &&
          !base->operands().empty())
        {
          base = &base->operands().front();
        }
        objects.insert(*base);
      }

      for(const auto &op : expr.operands())
        work.push_back(&op);
    }
  };

  for(const auto &step : equation.SSA_steps)
  {
    if(step.ignore)
      continue;
    if(step.cond_expr.is_not_nil())
      walk(step.cond_expr);
    if(step.ssa_rhs.is_not_nil())
      walk(step.ssa_rhs);
    if(step.ssa_lhs.is_not_nil())
      walk(step.ssa_lhs);
    walk(step.guard);
    // Converted as they are by convert_function_calls and convert_io. Without
    // slicing an address passed to a function is also in the assignment to the
    // parameter; with the formula sliced that assignment can be gone.
    for(const auto &arg : step.ssa_function_arguments)
      walk(arg);
    for(const auto &arg : step.io_args)
      walk(arg);
  }

  return objects.size();
}

/// Raise object_bits to the smallest value that fits this program's objects.
static void size_object_bits(
  const symex_target_equationt &equation,
  messaget &log)
{
  // An explicit --object-bits is the user's decision; leave it alone.
  if(!config.bv_encoding.is_object_bits_default)
    return;

  const std::size_t needed = count_addressed_objects(equation);

  // NULL and the invalid object are registered too, plus a little slack for
  // objects the flattener introduces that are not visible as address-of here.
  const std::size_t with_slack = needed + 8;

  std::size_t bits = 1;
  while((std::size_t(1) << bits) < with_slack &&
        bits + 1 < config.ansi_c.pointer_width)
  {
    ++bits;
  }

  if(bits <= config.bv_encoding.object_bits)
    return; // the default already fits

  if(bits >= config.ansi_c.pointer_width)
  {
    log.warning() << "program addresses " << needed
                  << " objects, which does not fit in a "
                  << config.ansi_c.pointer_width << "-bit pointer"
                  << messaget::eom;
    return;
  }

  log.statistics() << "object bits: " << needed
                   << " addressed objects need " << bits << " bits, raising from "
                   << config.bv_encoding.object_bits << " (offset bits "
                   << config.ansi_c.pointer_width - config.bv_encoding.object_bits
                   << " -> " << config.ansi_c.pointer_width - bits << ")"
                   << messaget::eom;

  config.bv_encoding.object_bits = bits;
}


static lazy_pot make_lazy_po(
  const optionst &options,
  const namespacet &ns,
  std::size_t rounds)
{
  return lazy_pot(ns, rounds, options.get_bool_option("datarace"), options.get_bool_option("por"), options.get_bool_option("read-implication"), options.get_bool_option("narrow-shared"), options.get_bool_option("thread-private"), options.get_bool_option("array-rf"), options.get_unsigned_int_option("thread-symmetry"), options.get_bool_option("array-rf-bytes"), options.get_bool_option("index-chain"), options.get_unsigned_int_option("cs-reduction"));
}

void apply_lazy_po(
  symex_target_equationt &equation,
  const optionst &options,
  const namespacet &ns,
  ui_message_handlert &ui_message_handler,
  std::size_t rounds,
  bool empty_round_literals)
{
  lazy_pot lazy_po = make_lazy_po(options, ns, rounds);
  lazy_po.empty_round_literals = empty_round_literals;
  lazy_po(equation, ui_message_handler);
}

/// --round-clock R|auto: the number of rounds the clock ranges over, 0 for
/// CBMC's clock. An explicit R is taken as given. auto takes the static round
/// bound B (round_bound.h) of `equation`, computed on a copy as for
/// --infer-rounds: every SC execution of the unwound program has an
/// equivalent round-robin schedule of at most B rounds, so the clock loses no
/// execution. A data race needs two more rounds (the two accesses have to be
/// adjacent, which may take a round of their own each), so --datarace takes
/// B+2. When the bound search reaches its cap of 64 the bound is not known and
/// CBMC's clock is kept.
static std::size_t round_clock_from_options(
  const symex_target_equationt &equation,
  const optionst &options,
  const namespacet &ns,
  ui_message_handlert &ui_message_handler)
{
  const std::string value = options.get_option("round-clock");
  if(value.empty())
    return 0;
  messaget log(ui_message_handler);
  if(value != "auto")
  {
    const std::size_t rounds = std::stoul(value);
    log.status() << "Round clock: " << rounds << " rounds (given)"
                 << messaget::eom;
    return rounds;
  }
  const std::size_t cap = 64;
  symex_target_equationt probe_equation{equation};
  bool at_cap = false;
  // The bound is taken without --cs-reduction: it is not validated with
  // round clocks (see the memory model set-up in run_property_decider).
  optionst bound_options{options};
  if(!std::getenv("IEKKE_RC_CS_BOUND")) bound_options.set_option("cs-reduction", 0);
  const std::size_t bound = std::max<std::size_t>(
    1,
    make_lazy_po(bound_options, ns, 1)
      .static_round_bound(probe_equation, cap, at_cap));
  if(at_cap)
  {
    log.warning() << "Round clock: the static round bound reaches the cap of "
                  << cap << " rounds; keeping CBMC's clock" << messaget::eom;
    return 0;
  }
  const bool race = options.get_bool_option("datarace");
  const std::size_t rounds = race ? bound + 2 : bound;
  log.status() << "Round clock: " << rounds << " rounds (static round bound "
               << bound << (race ? ", +2 for data races" : "") << ")"
               << messaget::eom;
  return rounds;
}

void infer_rounds_prepare(
  const symex_target_equationt &equation,
  const optionst &options,
  const namespacet &ns,
  ui_message_handlert &ui_message_handler)
{
  // B is the static bound (round_bound.h) capped at --max-rounds. It comes
  // from the event collection lazy_po itself runs, done on a copy because that
  // collection rewrites and annotates the steps.
  symex_target_equationt probe_equation{equation};
  bool at_cap = false;
  const std::size_t bound = std::max<std::size_t>(
    1,
    make_lazy_po(options, ns, 1)
      .static_round_bound(
        probe_equation, options.get_unsigned_int_option("max-rounds"), at_cap));
  infer_rounds_bound() = bound;
  infer_rounds_bound_is_static() = !at_cap;
  messaget(ui_message_handler).status()
    << "Infer rounds: static round bound " << bound
    << (at_cap ? " (the --max-rounds cap)" : "") << messaget::eom;
}

void postprocess_equation(
  symex_bmct &symex,
  symex_target_equationt &equation,
  const optionst &options,
  const namespacet &ns,
  ui_message_handlert &ui_message_handler)
{
  const auto postprocess_equation_start = std::chrono::steady_clock::now();
  // add a partial ordering, if required

  if(equation.has_threads())
  {
    if(options.get_unsigned_int_option("rounds") > 0)
    {
      if(options.get_bool_option("infer-rounds"))
      {
        // --infer-rounds: only compute B here. The round_incremental checker
        // applies lazy_po itself, once per block of rounds, on copies of this
        // equation as symex left it -- so neither lazy_po nor the slicing
        // after it may run on it now.
        infer_rounds_prepare(equation, options, ns, ui_message_handler);
        return;
      }
      apply_lazy_po(
        equation,
        options,
        ns,
        ui_message_handler,
        options.get_unsigned_int_option("rounds"),
        false);
    }
    else
    {
      // This build's concurrency support is the round-robin encoding, chosen
      // with --rounds N. Without it we fall back to the stock memory-model
      // path below, which on this fork reports violations on safe concurrent
      // programs -- 12 of the 46 regression/cbmc-concurrency tests fail that
      // way and all of them pass with --rounds 3. Don't let that happen
      // silently.
      messaget rounds_log(ui_message_handler);
      rounds_log.warning()
        << "no --rounds given for a concurrent program: falling back to the "
           "memory-model encoding, which is known to report violations on "
           "race-free programs in this build. Pass --rounds N (e.g. 3) for "
           "the round-robin encoding this tool is validated with."
        << messaget::eom;

      std::unique_ptr<memory_model_baset> memory_model =
      get_memory_model(options, ns);
      memory_model->round_clock =
        round_clock_from_options(equation, options, ns, ui_message_handler);
      round_clock_rounds() = memory_model->round_clock;
      memory_model->clock_por = options.get_bool_option("clock-por");
      // --cs-reduction is validated with the round-robin encoding and with
      // CBMC's clock; under --round-clock it made the race check report races
      // on race-free programs (regressions memory-model-round-clock-mutex-
      // racefree, race-cutoff-family-racefree), so round clocks run without it.
      memory_model->cs_reduction =
        (memory_model->round_clock == 0 || std::getenv("IEKKE_RC_CS_ADJ"))
          ? options.get_unsigned_int_option("cs-reduction")
          : 0;
      memory_model->clock_por_rf = options.get_bool_option("clock-por-rf");
      memory_model->hybrid_array_rf = options.get_bool_option("hybrid-array-rf");
      memory_model->hybrid_round_values =
        options.get_bool_option("hybrid-round-values");
      memory_model->hybrid_rf_tree = options.get_bool_option("hybrid-rf-tree");

      // __SZH_ADD_BEGIN__
      if(options.get_bool_option("deagle-closure"))
      {
        memory_model->use_deagle = true;
        equation.use_deagle_closure = true;
      }
      if(options.get_bool_option("deagle-icd"))
      {
        memory_model->use_deagle = true;
        equation.use_deagle_icd = true;
      }
      if(options.get_bool_option("deagle-segment"))
      {
        memory_model->use_deagle = true;
        equation.use_deagle_segment = true;
      }
      if(options.get_bool_option("datarace"))
        memory_model->enable_datarace = true;
      // __SZH_ADD_END__

      // __WP_ADD_BEGIN__
      if(options.get_bool_option("deadlock"))
        memory_model->enable_deadlock = true;
      // __WP_ADD_END__

      const auto before_memory_model =
        equation.SSA_steps.empty() ? equation.SSA_steps.end()
                                   : std::prev(equation.SSA_steps.end());
      (*memory_model)(equation, ui_message_handler);
      for(auto it = before_memory_model == equation.SSA_steps.end()
                      ? equation.SSA_steps.begin()
                      : std::next(before_memory_model);
          it != equation.SSA_steps.end();
          ++it)
        equation.memory_model_steps.insert(&*it);
    }
  }

  messaget log(ui_message_handler);
  log.statistics() << "size of program expression: "
                   << equation.SSA_steps.size() << " steps" << messaget::eom;

  slice(symex, equation, ns, options, ui_message_handler);

  if(options.get_bool_option("validate-ssa-equation"))
  {
    symex.validate(validation_modet::INVARIANT);
  }

  const auto postprocess_equation_stop = std::chrono::steady_clock::now();
  std::chrono::duration<double> postprocess_equation_runtime =
    std::chrono::duration<double>(
      postprocess_equation_stop - postprocess_equation_start);
  log.status() << "Runtime Postprocess Equation: "
               << postprocess_equation_runtime.count() << "s" << messaget::eom;
}

#include <solvers/sat/satcheck_minisat2.h>
#include <solvers/prop/prop_conv_solver.h>
#include <solvers/flattening/boolbv.h>

static symex_target_equationt *por_last_equation = nullptr;

std::chrono::duration<double> prepare_property_decider(
  propertiest &properties,
  symex_target_equationt &equation,
  goto_symex_property_decidert &property_decider,
  ui_message_handlert &ui_message_handler)
{
  auto solver_start = std::chrono::steady_clock::now();

  messaget log(ui_message_handler);
  log.status()
    << "Passing problem to "
    << property_decider.get_decision_procedure().decision_procedure_text()
    << messaget::eom;

  // bv_pointerst reads config.bv_encoding.object_bits while flattening, so
  // sizing it here -- after symex, before conversion -- is what takes effect.
  size_object_bits(equation, log);

  convert_symex_target_equation(
    equation, property_decider.get_decision_procedure(), ui_message_handler);

  if(!iekke_por_last())
    equation.convert_canonical_constraints(
      property_decider.get_decision_procedure());

  property_decider.update_properties_goals_from_symex_target_equation(
    properties);
  property_decider.convert_goals();

  // IEKKE_POR_LAST: converted in run_property_decider, after the goal
  // disjunction, so that they are the last clauses of the formula.
  if(iekke_por_last())
    por_last_equation = &equation;

  mark_por_variables(
    property_decider.get_decision_procedure(),
    property_decider.get_solver()->prop(),
    ui_message_handler);

  // __SZH_ADD_BEGIN__
  // This whole block references Deagle-family solver types that only exist
  // when built with sat_impl=minisat2 (see solvers/CMakeLists.txt). Guarded
  // locally to unblock sat_impl=glucose; equation.use_cat/use_deagle_* are
  // never true in that configuration anyway.
#ifdef HAVE_MINISAT2
  auto &prop_solver = property_decider.get_solver()->prop();

  // memory-model solver (se presente)
  if (auto *memory_model_solver = dynamic_cast<memory_model_solvert*>(&prop_solver))
  {
    if(equation.use_cat)
    {
      auto *decision_procedure =
        dynamic_cast<prop_conv_solvert*>(&property_decider.get_decision_procedure());
      if(!decision_procedure)
        throw std::runtime_error("Expected prop_conv_solvert for decision_procedure");

      std::cout << "Set Deagle memory model solver's graph\n";

      oc_edge_tablet oc_edge_table;
      for(const auto &edge : equation.oc_edges)
      {
        literalt expr = decision_procedure->convert(edge.expr);
        Minisat::Lit expr_final = Minisat::mkLit(expr.var_no(), expr.sign());
        oc_edge_table.push_back(
          std::make_pair(std::make_pair(edge.e1_str, edge.e2_str),
                         std::make_pair(expr_final, edge.kind)));
      }

      oc_label_tablet oc_label_table;
      for(const auto &label : equation.oc_labels)
      {
        literalt expr = decision_procedure->convert(label.expr);
        Minisat::Lit expr_final = Minisat::mkLit(expr.var_no(), expr.sign());
        oc_label_table.push_back(
          std::make_pair(label.e_str, std::make_pair(expr_final, label.label)));
      }

      // Usare -> perché memory_model_solver è pointer
      memory_model_solver->save_raw_graph(oc_edge_table, oc_label_table, equation.cat);
    }

  }
    else if(equation.use_deagle_closure)
    {
      auto& deagle_closure_solver = *(deagle_closure_solvert*)(&(property_decider.get_solver()->prop()));
      auto& decision_procedure = *(prop_conv_solvert*)(&(property_decider.get_decision_procedure()));

      std::cout << "Set Deagle closure solver's graph\n";

      //set graph
      oc_edge_tablet oc_edge_table;

      for(auto& edge: equation.oc_edges)
      {
        literalt expr = decision_procedure.convert(edge.expr);
        Minisat::Lit expr_final = Minisat::mkLit(expr.var_no(), expr.sign());
        oc_edge_table.push_back(std::make_pair(std::make_pair(edge.e1_str, edge.e2_str), std::make_pair(expr_final, edge.kind)));

        //std::cout << edge.e1_str << " " << edge.e2_str << ": " << edge.kind << "\n";
      }

      oc_guard_mapt oc_guard_map;
      oc_location_mapt oc_location_map;
      for(auto& e_it: equation.oc_guard_map)
      {
          std::string name = id2string(e_it->ssa_lhs.get_identifier());
          int location = std::atoi(e_it->source.pc->source_location().get_line().c_str());
          literalt guard = decision_procedure.convert(e_it->guard);
          Minisat::Lit guard_final = Minisat::mkLit(guard.var_no(), guard.sign());
          oc_guard_map.insert(std::make_pair(name, guard_final));
          oc_location_map.insert(std::make_pair(name, location));
      }

      deagle_closure_solver.save_raw_graph(oc_edge_table, oc_guard_map, oc_location_map, equation.oc_result_order);
    }
    else if(equation.use_deagle_icd)
    {
    auto& deagle_icd_solver = *(deagle_icd_solvert*)(&(property_decider.get_solver()->prop()));
    auto& decision_procedure = *(prop_conv_solvert*)(&(property_decider.get_decision_procedure()));

    std::cout << "Set Deagle ICD solver's graph\n";

    //set graph
    oc_edge_tablet oc_edge_table;

    for(auto& edge: equation.oc_edges)
    {
      literalt expr = decision_procedure.convert(edge.expr);
      Minisat::Lit expr_final = Minisat::mkLit(expr.var_no(), expr.sign());
      oc_edge_table.push_back(std::make_pair(std::make_pair(edge.e1_str, edge.e2_str), std::make_pair(expr_final, edge.kind)));

      //std::cout << edge.e1_str << " " << edge.e2_str << ": " << edge.kind << "\n";
    }

    deagle_icd_solver.save_raw_graph(oc_edge_table, equation.oc_result_order);
  }
  else if(equation.use_deagle_segment)
  {
    auto& deagle_segment_solver = *(deagle_segment_solvert*)(&(property_decider.get_solver()->prop()));
    auto& decision_procedure = *(prop_conv_solvert*)(&(property_decider.get_decision_procedure()));

    std::cout << "Set Deagle segment solver's graph\n";

    //set graph
    oc_edge_tablet oc_edge_table;

    for(auto& edge: equation.oc_edges)
    {
      literalt expr = decision_procedure.convert(edge.expr);
      Minisat::Lit expr_final = Minisat::mkLit(expr.var_no(), expr.sign());
      oc_edge_table.push_back(std::make_pair(std::make_pair(edge.e1_str, edge.e2_str), std::make_pair(expr_final, edge.kind)));

      //std::cout << edge.e1_str << " " << edge.e2_str << ": " << edge.kind << "\n";
    }

    oc_guard_mapt oc_guard_map;
    oc_location_mapt oc_location_map;
    for(auto& e_it: equation.oc_guard_map)
    {
      std::string name = id2string(e_it->ssa_lhs.get_identifier());
      int location = std::atoi(e_it->source.pc->source_location().get_line().c_str());
      literalt guard = decision_procedure.convert(e_it->guard);
      Minisat::Lit guard_final = Minisat::mkLit(guard.var_no(), guard.sign());
      oc_guard_map.insert(std::make_pair(name, guard_final));
      oc_location_map.insert(std::make_pair(name, location));
    }

    deagle_segment_solver.save_raw_graph(oc_edge_table, oc_guard_map, oc_location_map, equation.oc_result_order);
  }
#endif
    // __SZH_ADD_END__

    auto solver_stop = std::chrono::steady_clock::now();
    return std::chrono::duration<double>(solver_stop - solver_start);
}

void run_property_decider(
  incremental_goto_checkert::resultt &result,
  propertiest &properties,
  goto_symex_property_decidert &property_decider,
  ui_message_handlert &ui_message_handler,
  std::chrono::duration<double> solver_runtime,
  bool set_pass)
{
  auto solver_start = std::chrono::steady_clock::now();

  messaget log(ui_message_handler);
  log.status()
    << "Running "
    << property_decider.get_decision_procedure().decision_procedure_text()
    << messaget::eom;

  property_decider.add_constraint_from_goals(
    [&properties](const irep_idt &property_id) {
      return is_property_to_check(properties.at(property_id).status);
    });

  if(por_last_equation != nullptr)
  {
    auto *pcs = dynamic_cast<prop_conv_solvert *>(
      &property_decider.get_decision_procedure());
    INVARIANT(pcs != nullptr, "IEKKE_POR_LAST needs a propositional solver");
    symex_target_equationt *eq = por_last_equation;
    decision_proceduret *dp = &property_decider.get_decision_procedure();
    propt *p = &property_decider.get_solver()->prop();
    pcs->after_post_process = [eq, dp, p]() {
      if(auto *m = dynamic_cast<satcheck_mallobt *>(p))
        m->mark_suffix();
      eq->convert_canonical_constraints(*dp);
    };
    por_last_equation = nullptr;
  }

  auto const sat_solver_start = std::chrono::steady_clock::now();

  decision_proceduret::resultt dec_result = property_decider.solve();

  auto const sat_solver_stop = std::chrono::steady_clock::now();
  std::chrono::duration<double> sat_solver_runtime =
    std::chrono::duration<double>(sat_solver_stop - sat_solver_start);
  log.status() << "Runtime Solver: " << sat_solver_runtime.count() << "s"
               << messaget::eom;

  property_decider.update_properties_status_from_goals(
    properties, result.updated_properties, dec_result, set_pass);

  auto solver_stop = std::chrono::steady_clock::now();
  solver_runtime += std::chrono::duration<double>(solver_stop - solver_start);
  log.status() << "Runtime decision procedure: " << solver_runtime.count()
               << "s" << messaget::eom;

  if(dec_result == decision_proceduret::resultt::D_SATISFIABLE)
  {
    result.progress = incremental_goto_checkert::resultt::progresst::FOUND_FAIL;
  }
}
