import { everyAsync } from "../../lang/ts/async"
import type { TsModule } from "../ast-utils"
import { PRIM_BIGINT, PRIM_BOOL, PRIM_INT, PRIM_STRING, UNKNOWN_TYPE } from "./lower-types"
import type { FnNode } from "./lower-stmt-decls"
import type { IrType, IrParam, IrConst } from "./types"
import type { ModuleValue } from "./module-context"

// An unannotated literal default widens to its primitive type. The body
// runs on the effective value, whether supplied by the caller or by the
// default. Calls still need to account for omitted arguments separately.
export const defaultParameter = (ts: TsModule, p: import("../../lang/ts").ParameterDeclaration): IrType => {
  const init = p.initializer
  if (!init || !ts.isIdentifier(p.name)) return UNKNOWN_TYPE
  if (init.kind === ts.SyntaxKind.TrueKeyword || init.kind === ts.SyntaxKind.FalseKeyword) return PRIM_BOOL
  if (ts.isStringLiteralLike(init)) return PRIM_STRING
  if (ts.isNumericLiteral(init)) return PRIM_INT
  if (ts.isBigIntLiteral(init)) return PRIM_BIGINT
  return UNKNOWN_TYPE
}

/** JSDoc writes a defaulted parameter as `[n=1]`, which also marks it optional.
 * The default removes undefined before the body runs. */
export const acceptsUndefined = (p: import("../../lang/ts").ParameterDeclaration): boolean => p.questionToken !== undefined && p.initializer === undefined

// Root postconditions relate the body to its effective parameter values.
// Quantifying the widened primitive already includes every default result.
// Calls to this function still need JS parameter binding and argument order.
export const inertDefaultBindings = async (
  ts: TsModule,
  fn: FnNode,
  params: readonly IrParam[],
  resolve: (init: import("../../lang/ts").Expression) => ModuleValue | undefined | Promise<ModuleValue | undefined>,
  constants: readonly IrConst[]
): Promise<boolean> => {
  if (!fn.parameters.some((p) => p.initializer)) return false
  return await everyAsync(fn.parameters, async (p, i) => {
    if (!ts.isIdentifier(p.name) || p.dotDotDotToken || acceptsUndefined(p)) return false
    const init = p.initializer
    if (!init) return true
    const effective = params[i]?.type
    if (effective?.kind !== "prim" || effective.name === "nat" || effective.name === "unit" || effective.mathematical) return false
    const ref = ts.isIdentifier(init) ? await resolve(init) : undefined
    const value = ref?.kind === "constant" ? constants.find((c) => c.name === ref.name)?.type : defaultParameter(ts, p)
    if (value?.kind !== "prim" || value.runtime !== effective.runtime) return false
    const number = (n: string) => n === "int" || n === "real"
    return effective.name === value.name || (number(effective.name) && number(value.name))
  })
}
