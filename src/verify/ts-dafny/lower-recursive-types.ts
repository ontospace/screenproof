import { childrenOf } from "./ir-children"
import { collectExprsFromStmts } from "./lower-soundness"
import type { TypeEnv } from "./lower-types"
import type { IrExpr, IrFunction, IrStmt, IrType, IrTypeDecl, TrustBoundaryNote } from "./types"

const typeChildren = (type: IrType): readonly IrType[] => {
  switch (type.kind) {
    case "named":
      return type.typeArgs ?? []
    case "option":
      return [type.inner]
    case "result":
      return [type.ok, type.err]
    case "seq":
    case "set":
      return [type.elem]
    case "map":
      return [type.key, type.value]
    case "tuple":
      return type.elems
    default:
      return []
  }
}

const parameters = (decl: IrTypeDecl): ReadonlySet<string> => new Set(decl.kind === "opaque" ? [] : decl.typeParams)
const payloads = (decl: IrTypeDecl): readonly IrType[] => {
  if (decl.kind === "alias") return [decl.target]
  if (decl.kind === "record") return decl.fields.map((f) => f.type)
  if (decl.kind === "datatype") return decl.variants.flatMap((v) => v.fields.map((f) => f.type))
  return []
}

/** Datatypes without a finite inhabitant can still describe cyclic JavaScript
 * objects. In that case even finite selector paths need a different model. */
const productiveDecls = (env: TypeEnv): ReadonlySet<string> => {
  const ready = new Set<string>()
  const inhabited = (type: IrType, params: ReadonlySet<string>): boolean => {
    switch (type.kind) {
      case "named":
        return params.has(type.name) || !env.decls.has(type.name) || ready.has(type.name)
      case "tuple":
        return type.elems.every((t) => inhabited(t, params))
      case "result":
        return inhabited(type.ok, params) || inhabited(type.err, params)
      default:
        // The Option, sequence, set, and map carriers have empty inhabitants.
        return true
    }
  }
  let changed = true
  while (changed) {
    changed = false
    for (const decl of env.decls.values()) {
      if (ready.has(decl.name)) continue
      const params = parameters(decl)
      const finite = (type: IrType): boolean => inhabited(type, params)
      const ok = decl.kind === "datatype" ? decl.variants.some((v) => v.fields.every((f) => finite(f.type))) : payloads(decl).every(finite)
      if (ok) {
        ready.add(decl.name)
        changed = true
      }
    }
  }
  return ready
}

const shapeNames = (types: readonly IrType[], env: TypeEnv): { readonly reachable: ReadonlySet<string>; readonly cycle: boolean } => {
  const reachable = new Set<string>()
  const stack = new Set<string>()
  let cycle = false
  const visit = (type: IrType, params: ReadonlySet<string>): void => {
    if (type.kind === "named" && !params.has(type.name)) {
      if (stack.has(type.name)) cycle = true
      if (!reachable.has(type.name)) {
        const decl = env.decls.get(type.name)
        if (decl !== undefined) {
          stack.add(type.name)
          reachable.add(type.name)
          for (const child of payloads(decl)) visit(child, parameters(decl))
          stack.delete(type.name)
        }
      }
    }
    for (const child of typeChildren(type)) visit(child, params)
  }
  for (const type of types) visit(type, new Set())
  return { reachable, cycle }
}

const localTypes = (stmts: readonly IrStmt[]): readonly IrType[] =>
  stmts.flatMap((stmt) => {
    if (stmt.kind === "varDecl" || stmt.kind === "havoc") return stmt.type === undefined ? [] : [stmt.type]
    if (stmt.kind === "while") return [...localTypes(stmt.body), ...localTypes(stmt.step ?? [])]
    if (stmt.kind === "if") return [...localTypes(stmt.thenBranch), ...localTypes(stmt.elseBranch ?? [])]
    if (stmt.kind === "block") return localTypes(stmt.stmts)
    return []
  })

export const recursiveTypeBoundaries = (functions: readonly IrFunction[], env: TypeEnv): ReadonlyMap<string, TrustBoundaryNote> => {
  const notes = new Map<string, TrustBoundaryNote>()
  const productive = productiveDecls(env)
  const calls = new Map<string, ReadonlySet<string>>()
  for (const fn of functions) {
    const callees = new Set<string>()
    const visit = (e: IrExpr): void => {
      if (e.kind === "call") callees.add(e.name)
      childrenOf(e).forEach(visit)
    }
    collectExprsFromStmts(fn.body).forEach(visit)
    calls.set(fn.dafnyName, callees)
  }
  const recursiveCall = (name: string): boolean => {
    const pending = [...(calls.get(name) ?? [])]
    const visited = new Set<string>()
    for (const target of pending) {
      if (target === name) return true
      if (visited.has(target)) continue
      visited.add(target)
      pending.push(...(calls.get(target) ?? []))
    }
    return false
  }
  for (const fn of functions) {
    const { reachable, cycle } = shapeNames([...fn.params.map((p) => p.type), fn.returnType, ...localTypes(fn.body)], env)
    if (!cycle) continue
    const empty = [...reachable].find((name) => !productive.has(name))
    // A finite path into a productive recursive shape can be reproduced by
    // unfolding that path. Recursive execution might follow the cycle forever.
    const reason =
      empty !== undefined
        ? `Recursive type "${empty}" has no finite Dafny inhabitant. JavaScript can construct it with a cycle.`
        : recursiveCall(fn.dafnyName) && !(fn.recursiveMap && fn.hasReferenceModel && fn.postStateOutputs?.length)
          ? "Recursive execution over these reference-bearing types needs a termination argument that includes cyclic JavaScript values."
          : undefined
    if (reason !== undefined) notes.set(fn.dafnyName, { name: fn.name, kind: "unsupported-stmt", reason, line: fn.line, filePath: fn.filePath })
  }
  return notes
}
