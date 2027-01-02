// Resolve the platform constructors and alias identities required by a defensive guard proof.
import { filterAsync, mapAsync } from "../../lang/ts/async"
import type * as ts from "../../lang/ts"
import { unwrapExpr } from "../../verify/ast-utils"
import type { DataflowProgram, DataflowState } from "../../verify/ts-dataflow"
import { constInitializer, declarationOf, moduleExportOf } from "../server-flow/source"

const PATH_MODULES = new Set(["path", "node:path", "path/posix", "node:path/posix"])
const SYNTHETIC_LIB = "/__sp_dataflow_lib/lib.sp-dataflow.d.ts"

export const pathModuleBinding = async (prog: DataflowProgram, expr: ts.Expression): Promise<boolean> => {
  const api = await moduleExportOf(prog, expr)
  return api !== undefined && (api.name === "*" || api.name === "default") && PATH_MODULES.has(api.module)
}

export const standardConstructor = async (prog: DataflowProgram, raw: ts.Expression, name: "URL" | "Set"): Promise<boolean> => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  const api = await moduleExportOf(prog, expr)
  if (name === "URL" && api?.name === "URL" && (api.module === "node:url" || api.module === "url")) return true
  if (!ts.isIdentifier(expr) || expr.text !== name) return false
  const decl = await declarationOf(prog, expr)
  return decl === undefined || decl.getSourceFile().fileName === SYNTHETIC_LIB
}

/** Follow immutable aliases back to a WHATWG URL object. */
export const immutableParsedUrl = async (prog: DataflowProgram, raw: ts.Expression, seen = new Set<ts.Node>()): Promise<boolean> => {
  const { ts } = prog
  const expr = unwrapExpr(ts, raw)
  if (seen.has(expr) || seen.size >= 12) return false
  seen.add(expr)
  if (ts.isNewExpression(expr)) return await standardConstructor(prog, expr.expression, "URL")
  const init = constInitializer(prog, await declarationOf(prog, expr))
  return init !== undefined && (await immutableParsedUrl(prog, init, seen))
}

const aliasOrigin = async (prog: DataflowProgram, state: DataflowState, key: string, seen = new Set<string>()): Promise<string> => {
  if (seen.has(key) || seen.size >= 16 || state.killed.get(key)?.some((kill) => kill.reason.startsWith("reassignment of ")) === true) return key
  seen.add(key)
  const defs = state.defs.get(key) ?? []
  const targets = await mapAsync(defs, async (d) => {
    const expr = d.expr === undefined ? undefined : unwrapExpr(prog.ts, d.expr)
    return expr !== undefined && prog.ts.isIdentifier(expr) ? await prog.symbolId(expr) : undefined
  })
  const consistent = targets[0]
  if (consistent === undefined || targets.some((target) => target !== consistent)) return key
  if (state.killed.get(consistent)?.some((kill) => kill.reason.startsWith("reassignment of ")) === true) return key
  return await aliasOrigin(prog, state, consistent, seen)
}

export const matchIdentities = async (prog: DataflowProgram, state: DataflowState, key: string, may: ReadonlySet<string>): Promise<ReadonlySet<string>> => {
  const source = await aliasOrigin(prog, state, key)
  return new Set(await filterAsync([...may], async (alias) => (await aliasOrigin(prog, state, alias)) === source))
}

const FILESYSTEM_MODULES = new Set(["fs", "node:fs", "fs/promises", "node:fs/promises"])
const OUTBOUND_MODULES = new Set(["axios", "got", "node-fetch", "undici"])
const URL_METHODS = new Set(["fetch", "get", "post", "put", "patch", "delete", "head", "request"])
const FILESYSTEM_METHODS = new Set(["readFile", "readFileSync", "createReadStream", "writeFile", "writeFileSync", "open"])

export const standardFunction = async (prog: DataflowProgram, raw: ts.Expression, name: string, seen = new Set<ts.Node>()): Promise<boolean> => {
  const { ts } = prog
  const id = unwrapExpr(ts, raw)
  if (!ts.isIdentifier(id) || seen.has(id) || seen.size >= 10) return false
  seen.add(id)
  const decl = await declarationOf(prog, id)
  if (id.text === name && (decl === undefined || decl.getSourceFile().fileName === SYNTHETIC_LIB)) return true
  const init = constInitializer(prog, decl)
  return init !== undefined && (await standardFunction(prog, init, name, seen))
}

export const isDeclaredOutbound = async (prog: DataflowProgram, callee: ts.Expression): Promise<boolean> => {
  const { ts } = prog
  if (await standardFunction(prog, callee, "fetch")) return true
  const api = await moduleExportOf(prog, callee)
  if (api !== undefined && OUTBOUND_MODULES.has(api.module) && (api.name === "default" || URL_METHODS.has(api.name))) return true
  if (!ts.isPropertyAccessExpression(callee) || !URL_METHODS.has(callee.name.text)) return false
  const receiver = await moduleExportOf(prog, callee.expression)
  return receiver !== undefined && (receiver.module === "axios" || receiver.module === "got") && (receiver.name === "*" || receiver.name === "default")
}

export const isDeclaredFileOperation = async (prog: DataflowProgram, callee: ts.Expression): Promise<boolean> => {
  const { ts } = prog
  const api = await moduleExportOf(prog, callee)
  if (api !== undefined && FILESYSTEM_MODULES.has(api.module) && FILESYSTEM_METHODS.has(api.name)) return true
  if (!ts.isPropertyAccessExpression(callee) || !FILESYSTEM_METHODS.has(callee.name.text)) return false
  const expr = unwrapExpr(ts, callee.expression)
  const receiver = await moduleExportOf(prog, ts.isPropertyAccessExpression(expr) && expr.name.text === "promises" ? expr.expression : expr)
  return receiver !== undefined && FILESYSTEM_MODULES.has(receiver.module) && (receiver.name === "*" || receiver.name === "default" || receiver.name === "promises")
}
