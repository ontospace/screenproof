// Reachability tree-shaker for IrModule: keeps only declarations reachable from contract-bearing functions.
import type { IrConst, IrExpr, IrFunction, IrModule, IrStmt, IrType, IrTypeDecl } from "./types"

const IDENT_RE = /\b[A-Za-z_][A-Za-z0-9_]*\b/g

/** Prune unreachable types, constants, helpers, and sibling functions from `mod`, seeded by `hasContracts` functions. */
export const treeShakeIrModule = (mod: IrModule): IrModule => {
  const contractFns = mod.functions.filter((f) => f.hasContracts)
  if (contractFns.length === 0) return mod

  const fnByDafny = new Map<string, IrFunction>()
  const fnByName = new Map<string, IrFunction>()
  for (const fn of [...(mod.helperFunctions ?? []), ...mod.functions]) {
    fnByDafny.set(fn.dafnyName, fn)
    if (!fnByName.has(fn.name)) fnByName.set(fn.name, fn)
  }

  const constByName = new Map<string, IrConst>(mod.consts.map((c) => [c.name, c]))
  const typeByName = new Map<string, IrTypeDecl>(mod.types.map((t) => [t.name, t]))
  const ctorToType = new Map<string, string>()
  for (const t of mod.types) {
    if (t.kind === "record") ctorToType.set(t.name, t.name)
    else if (t.kind === "datatype") {
      for (const v of t.variants) ctorToType.set(v.name, t.name)
    }
  }

  const reachableFns = new Set<string>()
  const reachableTypes = new Set<string>()
  const reachableConsts = new Set<string>()
  const fnQueue: IrFunction[] = []
  const typeQueue: IrTypeDecl[] = []
  const constQueue: IrConst[] = []

  const enqueueFn = (fn: IrFunction | undefined): void => {
    if (fn === undefined || reachableFns.has(fn.dafnyName)) return
    reachableFns.add(fn.dafnyName)
    fnQueue.push(fn)
  }
  const enqueueType = (name: string): void => {
    if (reachableTypes.has(name)) return
    const decl = typeByName.get(name)
    if (decl === undefined) return
    reachableTypes.add(name)
    typeQueue.push(decl)
  }
  const enqueueConst = (name: string): void => {
    if (reachableConsts.has(name)) return
    const c = constByName.get(name)
    if (c === undefined) return
    reachableConsts.add(name)
    constQueue.push(c)
  }
  const enqueueSymbol = (name: string, locals?: ReadonlySet<string>): void => {
    const fn = fnByDafny.get(name) ?? fnByName.get(name)
    if (fn !== undefined && !locals?.has(name)) enqueueFn(fn)
    if (!locals?.has(name)) enqueueConst(name)
    enqueueType(name)
    const owner = ctorToType.get(name)
    if (owner !== undefined) enqueueType(owner)
  }

  const visitType = (t: IrType): void => {
    switch (t.kind) {
      case "option":
        visitType(t.inner)
        return
      case "result":
        visitType(t.ok)
        visitType(t.err)
        return
      case "seq":
      case "set":
        visitType(t.elem)
        return
      case "map":
        visitType(t.key)
        visitType(t.value)
        return
      case "tuple":
        for (const el of t.elems) visitType(el)
        return
      case "named":
        enqueueType(t.name)
        if (t.typeArgs !== undefined) for (const a of t.typeArgs) visitType(a)
        return
      case "prim":
      case "literal":
      case "unknown":
        return
    }
  }

  const scanRaw = (code: string, locals?: ReadonlySet<string>): void => {
    const hits = code.match(IDENT_RE)
    if (hits === null) return
    for (const id of hits) enqueueSymbol(id, locals)
  }

  const visitExpr = (e: IrExpr, locals?: ReadonlySet<string>): void => {
    switch (e.kind) {
      case "var":
        if (!locals?.has(e.name)) {
          enqueueConst(e.name)
          const owner = ctorToType.get(e.name)
          if (owner !== undefined) enqueueType(owner)
        }
        return
      case "call":
        enqueueFn(fnByDafny.get(e.name) ?? fnByName.get(e.name))
        if (ctorToType.has(e.name)) enqueueType(ctorToType.get(e.name)!)
        for (const a of e.args) visitExpr(a, locals)
        return
      case "binop":
        visitExpr(e.left, locals)
        visitExpr(e.right, locals)
        return
      case "unop":
      case "old":
        visitExpr(e.expr, locals)
        return
      case "ternary":
        visitExpr(e.cond, locals)
        visitExpr(e.thenExpr, locals)
        visitExpr(e.elseExpr, locals)
        return
      case "field":
      case "len":
        visitExpr(e.target, locals)
        return
      case "index":
        visitExpr(e.target, locals)
        visitExpr(e.index, locals)
        return
      case "indexUpdate":
        visitExpr(e.target, locals)
        visitExpr(e.index, locals)
        visitExpr(e.value, locals)
        return
      case "tupleItem":
        visitType(e.type)
        visitExpr(e.target, locals)
        return
      case "seqInit": {
        visitType(e.elemType)
        visitExpr(e.len, locals)
        const next = new Set(locals).add(e.name)
        visitExpr(e.guard, next)
        visitExpr(e.body, next)
        return
      }
      case "mapInit": {
        visitType(e.keyType)
        visitType(e.valueType)
        visitExpr(e.target, locals)
        visitExpr(e.body, new Set(locals).add(e.name))
        return
      }
      case "let": {
        if (e.bindingType !== undefined) visitType(e.bindingType)
        visitExpr(e.value, locals)
        const next = new Set(locals)
        next.add(e.name)
        for (const check of e.checks ?? []) visitExpr(check, next)
        visitExpr(e.body, next)
        return
      }
      case "quant": {
        const next = new Set(locals)
        for (const v of e.vars) {
          if (v.type !== undefined) visitType(v.type)
          next.add(v.name)
        }
        visitExpr(e.body, next)
        return
      }
      case "seq":
      case "set":
      case "tuple":
        for (const el of e.elems) visitExpr(el, locals)
        return
      case "map":
        for (const en of e.entries) {
          visitExpr(en.key, locals)
          visitExpr(en.value, locals)
        }
        return
      case "record":
        if (e.typeName.length > 0) enqueueType(e.typeName)
        for (const f of e.fields) visitExpr(f.value, locals)
        return
      case "recordUpdate":
        visitExpr(e.base, locals)
        for (const u of e.updates) visitExpr(u.value, locals)
        return
      case "datatypeCtor": {
        const owner = ctorToType.get(e.ctorName)
        if (owner !== undefined) enqueueType(owner)
        for (const a of e.args) visitExpr(a.value, locals)
        return
      }
      case "isVariant": {
        const owner = ctorToType.get(e.ctorName)
        if (owner !== undefined) enqueueType(owner)
        visitExpr(e.target, locals)
        return
      }
      case "raw":
        scanRaw(e.code, locals)
        return
      case "int":
      case "real":
      case "bool":
      case "string":
      case "null":
      case "result":
        return
    }
  }

  const visitStmts = (stmts: readonly IrStmt[], locals: Set<string>): void => {
    for (const s of stmts) {
      switch (s.kind) {
        case "varDecl":
          if (s.type !== undefined) visitType(s.type)
          if (s.init !== undefined) visitExpr(s.init, locals)
          locals.add(s.name)
          break
        case "assign":
          if (s.referenceTarget !== undefined) visitExpr(s.referenceTarget, locals)
          if (s.index !== undefined) visitExpr(s.index, locals)
          visitExpr(s.value, locals)
          break
        case "return":
          if (s.value !== undefined) visitExpr(s.value, locals)
          if (s.identity !== undefined) visitExpr(s.identity, locals)
          break
        case "assert":
        case "expr":
          visitExpr(s.expr, locals)
          break
        case "havoc":
          if (s.type !== undefined) visitType(s.type)
          locals.add(s.target)
          break
        case "ghost":
          visitExpr(s.expr, locals)
          if (s.declare) locals.add(s.name)
          break
        case "block":
          visitStmts(s.stmts, new Set(locals))
          break
        case "if":
          visitExpr(s.cond, locals)
          visitStmts(s.thenBranch, new Set(locals))
          if (s.elseBranch !== undefined) visitStmts(s.elseBranch, new Set(locals))
          break
        case "while":
          visitExpr(s.cond, locals)
          for (const e of [...s.invariants, ...s.decreases]) visitExpr(e, locals)
          {
            const bodyLocals = new Set(locals)
            visitStmts(s.body, bodyLocals)
            if (s.step !== undefined) visitStmts(s.step, bodyLocals)
          }
          break
        case "break":
        case "continue":
          break
      }
    }
  }

  for (const fn of contractFns) enqueueFn(fn)

  while (fnQueue.length > 0 || typeQueue.length > 0 || constQueue.length > 0) {
    while (fnQueue.length > 0) {
      const fn = fnQueue.shift()!
      for (const callee of fn.expandedCalls ?? []) {
        const dependency = fnByDafny.get(callee)
        if (dependency?.ensures.length) enqueueFn(dependency)
      }
      const locals = new Set(fn.params.map((p) => p.name))
      for (const p of fn.params) visitType(p.type)
      visitType(fn.returnType)
      for (const e of [...fn.requires, ...fn.ensures, ...fn.decreases]) visitExpr(e, locals)
      if (fn.bodyExpr !== undefined) visitExpr(fn.bodyExpr, locals)
      visitStmts(fn.body, locals)
    }
    while (constQueue.length > 0) {
      const c = constQueue.shift()!
      visitType(c.type)
      visitExpr(c.value)
    }
    while (typeQueue.length > 0) {
      const d = typeQueue.shift()!
      if (d.kind === "alias") visitType(d.target)
      else if (d.kind === "record") for (const f of d.fields) visitType(f.type)
      else if (d.kind === "datatype") for (const v of d.variants) for (const f of v.fields) visitType(f.type)
    }
  }

  return {
    ...mod,
    // A projected verification parameter can make its source declaration
    // unreachable to Dafny. Replay still constructs the full source value.
    ...(mod.sourceFunctions ? { sourceTypes: mod.sourceTypes ?? mod.types, sourceConsts: mod.sourceConsts ?? mod.consts } : {}),
    types: mod.types.filter((t) => reachableTypes.has(t.name)),
    consts: mod.consts.filter((c) => reachableConsts.has(c.name)),
    functions: mod.functions.filter((f) => reachableFns.has(f.dafnyName)),
    ...(mod.helperFunctions !== undefined ? { helperFunctions: mod.helperFunctions.filter((f) => reachableFns.has(f.dafnyName)) } : {}),
  }
}
