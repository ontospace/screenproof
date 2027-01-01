// Resolve the platform constructors and alias identities required by a defensive guard proof.
import type ts from "typescript"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram, DataflowState } from "../../verify/ts-dataflow"
import { constInitializer, declarationOf, moduleExportOf } from "../server-flow/source"

const PATH_MODULES = new Set(["path", "node:path", "path/posix", "node:path/posix"])
const SYNTHETIC_LIB = "/__sp_dataflow_lib/lib.sp-dataflow.d.ts"

export const pathModuleBinding = (prog: DataflowProgram, expr: ts.Expression): boolean => {
  const api = moduleExportOf(prog, expr)
  return api !== undefined && (api.name === "*" || api.name === "default") && PATH_MODULES.has(api.module)
}

export const standardConstructor = (prog: DataflowProgram, raw: ts.Expression, name: "URL" | "Set"): boolean => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  const api = moduleExportOf(prog, expr)
  if (name === "URL" && api?.name === "URL" && (api.module === "node:url" || api.module === "url")) return true
  if (!ts.isIdentifier(expr) || expr.text !== name) return false
  const decl = declarationOf(prog, expr)
  return decl === undefined || decl.getSourceFile().fileName === SYNTHETIC_LIB
}

/** Follow immutable aliases back to a WHATWG URL object. */
export const immutableParsedUrl = (prog: DataflowProgram, raw: ts.Expression, seen = new Set<ts.Node>()): boolean => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  if (seen.has(expr) || seen.size >= 12) return false
  seen.add(expr)
  if (ts.isNewExpression(expr)) return standardConstructor(prog, expr.expression, "URL")
  const init = constInitializer(prog, declarationOf(prog, expr))
  return init !== undefined && immutableParsedUrl(prog, init, seen)
}

const aliasOrigin = (prog: DataflowProgram, state: DataflowState, key: string, seen = new Set<string>()): string => {
  if (seen.has(key) || seen.size >= 16 || state.killed.get(key)?.some((kill) => kill.reason.startsWith("reassignment of ")) === true) return key
  seen.add(key)
  const defs = state.defs.get(key) ?? []
  const targets = defs.map((d) => {
    const expr = d.expr === undefined ? undefined : unwrapExpr(prog.ts, d.expr)
    return expr !== undefined && prog.ts.isIdentifier(expr) ? prog.symbolId(expr) : undefined
  })
  const consistent = targets[0]
  if (consistent === undefined || targets.some((target) => target !== consistent)) return key
  if (state.killed.get(consistent)?.some((kill) => kill.reason.startsWith("reassignment of ")) === true) return key
  return aliasOrigin(prog, state, consistent, seen)
}

export const matchIdentities = (prog: DataflowProgram, state: DataflowState, key: string, may: ReadonlySet<string>): ReadonlySet<string> => {
  const source = aliasOrigin(prog, state, key)
  return new Set([...may].filter((alias) => aliasOrigin(prog, state, alias) === source))
}

const FILESYSTEM_MODULES = new Set(["fs", "node:fs", "fs/promises", "node:fs/promises"])
const OUTBOUND_MODULES = new Set(["axios", "got", "node-fetch", "undici"])
const URL_METHODS = new Set(["fetch", "get", "post", "put", "patch", "delete", "head", "request"])
const FILESYSTEM_METHODS = new Set(["readFile", "readFileSync", "createReadStream", "writeFile", "writeFileSync", "open"])

export const standardFunction = (prog: DataflowProgram, raw: ts.Expression, name: string, seen = new Set<ts.Node>()): boolean => {
  const { ts } = prog
  const id = unwrapExpr(ts, raw)
  if (!ts.isIdentifier(id) || seen.has(id) || seen.size >= 10) return false
  seen.add(id)
  const decl = declarationOf(prog, id)
  if (id.text === name && (decl === undefined || decl.getSourceFile().fileName === SYNTHETIC_LIB)) return true
  const init = constInitializer(prog, decl)
  return init !== undefined && standardFunction(prog, init, name, seen)
}

export const isDeclaredOutbound = (prog: DataflowProgram, callee: ts.Expression): boolean => {
  const { ts } = prog
  if (standardFunction(prog, callee, "fetch")) return true
  const api = moduleExportOf(prog, callee)
  if (api !== undefined && OUTBOUND_MODULES.has(api.module) && (api.name === "default" || URL_METHODS.has(api.name))) return true
  if (!ts.isPropertyAccessExpression(callee) || !URL_METHODS.has(callee.name.text)) return false
  const receiver = moduleExportOf(prog, callee.expression)
  return receiver !== undefined && (receiver.module === "axios" || receiver.module === "got") && (receiver.name === "*" || receiver.name === "default")
}

export const isDeclaredFileOperation = (prog: DataflowProgram, callee: ts.Expression): boolean => {
  const { ts } = prog
  const api = moduleExportOf(prog, callee)
  if (api !== undefined && FILESYSTEM_MODULES.has(api.module) && FILESYSTEM_METHODS.has(api.name)) return true
  if (!ts.isPropertyAccessExpression(callee) || !FILESYSTEM_METHODS.has(callee.name.text)) return false
  const expr = unwrapExpr(ts, callee.expression)
  const receiver = moduleExportOf(prog, ts.isPropertyAccessExpression(expr) && expr.name.text === "promises" ? expr.expression : expr)
  return receiver !== undefined && FILESYSTEM_MODULES.has(receiver.module) && (receiver.name === "*" || receiver.name === "default" || receiver.name === "promises")
}
