/*******************************************************************\

Module: Pre-library lowering of unary <math.h> calls for --refine-dyadic

Author: CBMC Contributors

\*******************************************************************/

/// \file
/// Lower calls to supported unary `<math.h>` functions without user-defined
/// bodies into `ID_function_application` expressions before `link_to_library`
/// replaces them with coarse `math.c` nondeterministic stubs.

#ifndef CPROVER_GOTO_PROGRAMS_LOWER_DYADIC_MATH_H
#define CPROVER_GOTO_PROGRAMS_LOWER_DYADIC_MATH_H

class goto_modelt;
class message_handlert;

/// Rewrite calls to standard `<math.h>` functions (`fabs`, `fabsf`, `sin`,
/// `sinf`, `cos`, `cosf`, `tan`, `tanf`, `exp`, `expf`, `log`, `logf`, `sqrt`,
/// `sqrtf`, `atan`, `atanf`, `asin`, `asinf`, `acos`, `acosf`, `atan2`,
/// `atan2f`, `hypot`, `hypotf`) lacking user-defined bodies into
/// `abs_exprt` or `function_application_exprt` assignments targeting
/// `__CPROVER_dyadic_math_<name>` symbols.
void lower_dyadic_math(
  goto_modelt &goto_model,
  message_handlert &message_handler);

#endif // CPROVER_GOTO_PROGRAMS_LOWER_DYADIC_MATH_H
