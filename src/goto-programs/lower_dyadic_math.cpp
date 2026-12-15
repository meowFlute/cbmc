/*******************************************************************\

Module: Pre-library lowering of unary <math.h> calls for --refine-dyadic

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Pre-library GOTO pass lowering unary `<math.h>` calls for `--refine-dyadic`.

#include "lower_dyadic_math.h"

#include <util/c_types.h>
#include <util/ieee_float.h>
#include <util/mathematical_expr.h>
#include <util/mathematical_types.h>
#include <util/message.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/symbol.h>

#include "goto_model.h"

#include <optional>
#include <string>
#include <unordered_map>

namespace
{
struct math_func_infot
{
  const char *canonical_name;
  bool is_float32;
};

std::optional<math_func_infot> match_unary_math_function(const irep_idt &id)
{
  static const std::unordered_map<std::string, math_func_infot> table = {
    {"sin", {"sin", false}},    {"__builtin_sin", {"sin", false}},
    {"sinf", {"sinf", true}},   {"__builtin_sinf", {"sinf", true}},
    {"cos", {"cos", false}},    {"__builtin_cos", {"cos", false}},
    {"cosf", {"cosf", true}},   {"__builtin_cosf", {"cosf", true}},
    {"exp", {"exp", false}},    {"__builtin_exp", {"exp", false}},
    {"expf", {"expf", true}},   {"__builtin_expf", {"expf", true}},
    {"log", {"log", false}},    {"__builtin_log", {"log", false}},
    {"logf", {"logf", true}},   {"__builtin_logf", {"logf", true}},
    {"sqrt", {"sqrt", false}},  {"__builtin_sqrt", {"sqrt", false}},
    {"sqrtf", {"sqrtf", true}}, {"__builtin_sqrtf", {"sqrtf", true}},
    {"atan", {"atan", false}},  {"__builtin_atan", {"atan", false}},
    {"atanf", {"atanf", true}}, {"__builtin_atanf", {"atanf", true}},
  };

  const auto it = table.find(id2string(id));
  if(it == table.end())
    return std::nullopt;
  return it->second;
}

symbol_exprt get_or_create_dyadic_math_symbol(
  symbol_tablet &symbol_table,
  const math_func_infot &info)
{
  const irep_idt sym_id =
    std::string("__CPROVER_dyadic_math_") + info.canonical_name;

  const floatbv_typet arg_type =
    info.is_float32 ? ieee_float_spect::single_precision().to_type()
                    : ieee_float_spect::double_precision().to_type();

  const mathematical_function_typet fn_type({arg_type}, arg_type);

  const symbolt *existing = symbol_table.lookup(sym_id);
  if(existing == nullptr)
  {
    symbolt new_sym{sym_id, fn_type, ID_C};
    new_sym.base_name = sym_id;
    new_sym.pretty_name = sym_id;
    symbol_table.add(std::move(new_sym));
  }

  return symbol_exprt(sym_id, fn_type);
}
} // namespace

void lower_dyadic_math(
  goto_modelt &goto_model,
  message_handlert &message_handler)
{
  messaget log(message_handler);
  std::size_t rewritten_count = 0;

  for(auto &fn_entry : goto_model.goto_functions.function_map)
  {
    goto_programt &body = fn_entry.second.body;
    for(auto it = body.instructions.begin(); it != body.instructions.end();
        ++it)
    {
      if(!it->is_function_call())
        continue;

      const exprt &fn_expr = it->call_function();
      if(fn_expr.id() != ID_symbol)
        continue;

      const irep_idt &callee_id = to_symbol_expr(fn_expr).get_identifier();
      const auto info_opt = match_unary_math_function(callee_id);
      if(!info_opt.has_value())
        continue;

      // Never override user-defined implementations.
      const auto callee_it =
        goto_model.goto_functions.function_map.find(callee_id);
      if(
        callee_it != goto_model.goto_functions.function_map.end() &&
        callee_it->second.body_available())
      {
        continue;
      }

      if(it->call_arguments().size() != 1)
        continue;

      const exprt &raw_arg = it->call_arguments().front();
      if(raw_arg.type().id() != ID_floatbv)
        continue;

      const symbol_exprt math_sym =
        get_or_create_dyadic_math_symbol(goto_model.symbol_table, *info_opt);
      const typet &expected_type =
        to_mathematical_function_type(math_sym.type()).codomain();
      const exprt arg =
        typecast_exprt::conditional_cast(raw_arg, expected_type);

      if(it->call_lhs().is_nil())
      {
        *it = goto_programt::make_other(
          code_expressiont(arg), it->source_location());
      }
      else
      {
        const function_application_exprt app(math_sym, {arg});
        const exprt rhs =
          typecast_exprt::conditional_cast(app, it->call_lhs().type());
        *it = goto_programt::make_assignment(
          it->call_lhs(), rhs, it->source_location());
      }

      rewritten_count++;
    }
  }

  if(rewritten_count > 0)
  {
    goto_model.goto_functions.update();
    log.status() << "Lowered " << rewritten_count
                 << " unary <math.h> call(s) for dyadic MRA refinement"
                 << messaget::eom;
  }
}
