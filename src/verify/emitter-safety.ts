// Safe-integer / IEEE-754 soundness guards, state safety, frame constants, and arithmetic bounds emission for Dafny HIR.
import type { HirExpr, HirFunction, HirModule, HirType } from "./hir-types"
import { refTypeKey, type RefTypeEntry } from "./emitter-refs"

export const MAX_SAFE_INT = 9007199254740991

const hasNumberInType = (t: HirType, typeMap: ReadonlyMap<string, HirType>, seen = new Set<string>()): boolean => {
  if (t.kind === "int" || t.kind === "real") return true
  if (t.kind === "array") return hasNumberInType(t.element, typeMap, seen)
  if (t.kind === "record") return t.fields.some((f) => hasNumberInType(f.type, typeMap, seen))
  if (t.kind === "union") return t.variants.some((v) => v.fields.some((f) => hasNumberInType(f.type, typeMap, seen)))
  if (t.kind === "ref") {
    if (seen.has(t.name)) return false
    seen.add(t.name)
    const target = typeMap.get(t.name)
    return target !== undefined ? hasNumberInType(target, typeMap, seen) : false
  }
  return false
}

const accessPathKey = (expr: HirExpr): string | undefined => {
  if (expr.kind === "var") return expr.name
  if (expr.kind === "field") {
    const base = accessPathKey(expr.target)
    return base !== undefined ? `${base}.${expr.field}` : undefined
  }
  return undefined
}

const isNumberPath = (path: string, msgParam: string, msgType: HirType, typeMap: ReadonlyMap<string, HirType>): boolean => {
  const parts = path.split(".")
  if (parts[0] !== msgParam && parts[0]?.replace(/_\d+$/, "") !== msgParam) return false
  let cur: HirType | undefined = msgType
  for (let i = 1; i < parts.length; i += 1) {
    const field = parts[i]!
    const resolved: HirType | undefined = cur?.kind === "ref" ? typeMap.get(cur.name) : cur
    if (resolved?.kind === "record") cur = resolved.fields.find((f) => f.name === field)?.type
    else if (resolved?.kind === "union") {
      let found: HirType | undefined
      for (const v of resolved.variants) {
        const hit = v.fields.find((f) => f.name === field)
        if (hit !== undefined) found = hit.type
      }
      cur = found
    } else return false
  }
  return cur !== undefined && (cur.kind === "int" || cur.kind === "real")
}

const extractPositiveSafeGuards = (cond: HirExpr): readonly string[] => {
  if (cond.kind === "call" && cond.name === "Number.isSafeInteger" && cond.args.length === 1) {
    const p = accessPathKey(cond.args[0]!)
    return p !== undefined ? [p] : []
  }
  if (cond.kind === "binop" && cond.op === "&&") return [...extractPositiveSafeGuards(cond.left), ...extractPositiveSafeGuards(cond.right)]
  return []
}

const matchesMsgRoot = (path: string, msgParam: string): boolean => {
  const root = path.split(".")[0]!
  return root === msgParam || root.replace(/_\d+$/, "") === msgParam
}

const checkExprGuards = (
  expr: HirExpr,
  msgParam: string,
  msgType: HirType,
  typeMap: ReadonlyMap<string, HirType>,
  guarded: ReadonlySet<string>,
  unsupported: string[],
  checkWholeMsg: boolean
): void => {
  const failPath = (path: string): void => {
    unsupported.push(`message input '${path}' has JS type 'number' which can be fractional, NaN, Infinity, or outside safe integers; guard with Number.isSafeInteger(${path})`)
  }
  if (expr.kind === "call" && expr.name === "Number.isSafeInteger" && expr.args.length === 1) {
    const p = accessPathKey(expr.args[0]!)
    if (p !== undefined && isNumberPath(p, msgParam, msgType, typeMap)) return
  }
  const wholePath = accessPathKey(expr)
  if (wholePath !== undefined && matchesMsgRoot(wholePath, msgParam)) {
    if (isNumberPath(wholePath, msgParam, msgType, typeMap)) {
      if (!guarded.has(wholePath)) failPath(wholePath)
      return
    }
    if (checkWholeMsg && hasNumberInType(msgType, typeMap) && wholePath === msgParam && !guarded.has(wholePath)) {
      failPath(wholePath)
      return
    }
  }
  switch (expr.kind) {
    case "binop":
      if (expr.op === "&&") {
        checkExprGuards(expr.left, msgParam, msgType, typeMap, guarded, unsupported, checkWholeMsg)
        const next = new Set(guarded)
        for (const g of extractPositiveSafeGuards(expr.left)) next.add(g)
        checkExprGuards(expr.right, msgParam, msgType, typeMap, next, unsupported, checkWholeMsg)
        return
      }
      checkExprGuards(expr.left, msgParam, msgType, typeMap, guarded, unsupported, checkWholeMsg)
      checkExprGuards(expr.right, msgParam, msgType, typeMap, guarded, unsupported, checkWholeMsg)
      return
    case "if": {
      checkExprGuards(expr.cond, msgParam, msgType, typeMap, guarded, unsupported, checkWholeMsg)
      const next = new Set(guarded)
      for (const g of extractPositiveSafeGuards(expr.cond)) next.add(g)
      checkExprGuards(expr.thenExpr, msgParam, msgType, typeMap, next, unsupported, checkWholeMsg)
      checkExprGuards(expr.elseExpr, msgParam, msgType, typeMap, guarded, unsupported, checkWholeMsg)
      return
    }
    case "let":
      checkExprGuards(expr.value, msgParam, msgType, typeMap, guarded, unsupported, true)
      checkExprGuards(expr.body, msgParam, msgType, typeMap, guarded, unsupported, checkWholeMsg)
      return
    case "field":
      checkExprGuards(expr.target, msgParam, msgType, typeMap, guarded, unsupported, false)
      return
    case "len":
    case "unop":
      checkExprGuards(expr.kind === "unop" ? expr.expr : expr.target, msgParam, msgType, typeMap, guarded, unsupported, true)
      return
    case "index":
      checkExprGuards(expr.target, msgParam, msgType, typeMap, guarded, unsupported, true)
      checkExprGuards(expr.index, msgParam, msgType, typeMap, guarded, unsupported, true)
      return
    case "array":
      for (const item of expr.items) checkExprGuards(item, msgParam, msgType, typeMap, guarded, unsupported, true)
      return
    case "record":
      for (const f of expr.fields) checkExprGuards(f.value, msgParam, msgType, typeMap, guarded, unsupported, true)
      return
    case "update":
      checkExprGuards(expr.base, msgParam, msgType, typeMap, guarded, unsupported, true)
      for (const u of expr.updates) checkExprGuards(u.value, msgParam, msgType, typeMap, guarded, unsupported, true)
      return
    case "call":
      for (const a of expr.args) checkExprGuards(a, msgParam, msgType, typeMap, guarded, unsupported, true)
      return
    case "quant":
      checkExprGuards(expr.source, msgParam, msgType, typeMap, guarded, unsupported, true)
      checkExprGuards(expr.body, msgParam, msgType, typeMap, guarded, unsupported, true)
      return
    default:
      return
  }
}

/** Reject unguarded reads of JS `number` message inputs inside a UI machine's `update` function. */
export const checkMessageNumberGuards = (updateFn: HirFunction, typeMap: ReadonlyMap<string, HirType>): readonly string[] => {
  if (updateFn.params.length < 2) return []
  const msgParam = updateFn.params[1]!
  if (!hasNumberInType(msgParam.type, typeMap)) return []
  const unsupported: string[] = []
  checkExprGuards(updateFn.body, msgParam.name, msgParam.type, typeMap, new Set(), unsupported, true)
  return unsupported
}

/** Reject fractional numeric literals inside a UI machine when lowered to exact integer Dafny. */
export const checkNoRealLiterals = (hir: HirModule): readonly string[] => {
  const unsupported: string[] = []
  const visit = (e: HirExpr): void => {
    if (e.kind === "real") {
      unsupported.push(`fractional numeric literal '${e.value}' is not exact in safe-integer Dafny model`)
      return
    }
    switch (e.kind) {
      case "field":
      case "len":
      case "unop":
        visit(e.kind === "unop" ? e.expr : e.target)
        return
      case "index":
        visit(e.target)
        visit(e.index)
        return
      case "binop":
        visit(e.left)
        visit(e.right)
        return
      case "if":
        visit(e.cond)
        visit(e.thenExpr)
        visit(e.elseExpr)
        return
      case "let":
        visit(e.value)
        visit(e.body)
        return
      case "array":
        for (const item of e.items) visit(item)
        return
      case "record":
        for (const f of e.fields) visit(f.value)
        return
      case "update":
        visit(e.base)
        for (const u of e.updates) visit(u.value)
        return
      case "call":
        for (const a of e.args) visit(a)
        return
      case "quant":
        visit(e.source)
        visit(e.body)
        return
      default:
        return
    }
  }
  for (const fn of hir.functions) visit(fn.body)
  return unsupported
}

/** Render a Dafny expression asserting every `int` value reachable inside `exprDfy: t` is a safe integer. */
export const renderSafeStateExpr = (
  exprDfy: string,
  t: HirType,
  refs: ReadonlyMap<string, RefTypeEntry>,
  typeMap: ReadonlyMap<string, HirType>,
  sanitize: (raw: string) => string,
  seen = new Set<string>()
): string => {
  const key = refTypeKey(t)
  const valExpr = key !== undefined && refs.has(key) ? `${exprDfy}.val` : exprDfy
  if (t.kind === "int") return `SpIsSafeInt(${valExpr})`
  if (t.kind === "array") {
    const inner = renderSafeStateExpr("sp_el", t.element, refs, typeMap, sanitize, seen)
    return inner === "true" ? "true" : `(forall sp_el :: sp_el in ${valExpr} ==> ${inner})`
  }
  if (t.kind === "ref") {
    if (seen.has(t.name)) return "true"
    const nextSeen = new Set(seen)
    nextSeen.add(t.name)
    const resolved = typeMap.get(t.name)
    if (resolved?.kind === "record") {
      const checks = resolved.fields.map((f) => renderSafeStateExpr(`${valExpr}.${sanitize(f.name)}`, f.type, refs, typeMap, sanitize, nextSeen)).filter((c) => c !== "true")
      return checks.length === 0 ? "true" : checks.join(" && ")
    }
  }
  return "true"
}

const unwrapLetBody = (expr: HirExpr): HirExpr => (expr.kind === "let" ? unwrapLetBody(expr.body) : expr)

const collectInitIntConstants = (initFn: HirFunction, wrapsState: boolean): ReadonlyMap<string, number> => {
  const out = new Map<string, number>()
  const body = unwrapLetBody(initFn.body)
  if (body.kind !== "record") return out
  const target = wrapsState ? body.fields.find((f) => f.name === "state")?.value : body
  if (target?.kind !== "record") return out
  for (const f of target.fields) {
    if (f.value.kind === "int" && Number.isSafeInteger(f.value.value)) out.set(f.name, f.value.value)
  }
  return out
}

const collectPreservedFields = (expr: HirExpr, stateParam: string, wrapsState: boolean, candidateFields: ReadonlySet<string>): ReadonlySet<string> | undefined => {
  if (expr.kind === "if") {
    const l = collectPreservedFields(expr.thenExpr, stateParam, wrapsState, candidateFields)
    const r = collectPreservedFields(expr.elseExpr, stateParam, wrapsState, candidateFields)
    if (l === undefined || r === undefined) return undefined
    return new Set([...l].filter((f) => r.has(f)))
  }
  if (expr.kind === "let") return collectPreservedFields(expr.body, stateParam, wrapsState, candidateFields)
  const target = wrapsState ? (expr.kind === "record" ? expr.fields.find((f) => f.name === "state")?.value : undefined) : expr
  if (target === undefined) return undefined
  if (target.kind === "var" && target.name === stateParam) return candidateFields
  if (target.kind === "update" && target.base.kind === "var" && target.base.name === stateParam) {
    const updated = new Set(target.updates.map((u) => u.name))
    return new Set([...candidateFields].filter((f) => !updated.has(f)))
  }
  if (target.kind === "record") {
    const kept = new Set<string>()
    for (const f of target.fields) {
      if (candidateFields.has(f.name) && f.value.kind === "field" && f.value.target.kind === "var" && f.value.target.name === stateParam && f.value.field === f.name) {
        kept.add(f.name)
      }
    }
    return kept
  }
  return undefined
}

/**
 * Compute sound frame-constant integer fields (initialized to a safe literal in `init()` and
 * never mutated in `update()`). Dafny itself re-proves both base and step.
 */
export const collectFrameConstants = (initFn: HirFunction, updateFn: HirFunction, wrapsState: boolean): ReadonlyArray<{ readonly name: string; readonly value: number }> => {
  const initConsts = collectInitIntConstants(initFn, false)
  if (initConsts.size === 0 || updateFn.params.length < 1) return []
  const kept = collectPreservedFields(updateFn.body, updateFn.params[0]!.name, wrapsState, new Set(initConsts.keys()))
  if (kept === undefined || kept.size === 0) return []
  return [...kept].map((name) => ({ name, value: initConsts.get(name)! }))
}

/** Render a Dafny boolean expression checking `SpIsSafeInt` on every intermediate `+`, `-`, `*`, unary `-`. */
export const renderArithSafeExpr = (
  expr: HirExpr,
  renderSub: (e: HirExpr, exp?: HirType) => string,
  sanitize: (raw: string) => string,
  helperSafeNames: ReadonlySet<string>,
  expected?: HirType
): string => {
  const joinAnd = (parts: readonly string[]): string => {
    const kept = parts.filter((p) => p !== "true")
    if (kept.length === 0) return "true"
    return kept.length === 1 ? kept[0]! : `(${kept.join(" && ")})`
  }
  switch (expr.kind) {
    case "unop": {
      const inner = renderArithSafeExpr(expr.expr, renderSub, sanitize, helperSafeNames)
      return expr.op === "-" ? joinAnd([inner, `SpIsSafeInt(${renderSub(expr)})`]) : inner
    }
    case "binop": {
      const lSafe = renderArithSafeExpr(expr.left, renderSub, sanitize, helperSafeNames)
      const rSafe = renderArithSafeExpr(expr.right, renderSub, sanitize, helperSafeNames)
      if (expr.op === "&&") return joinAnd([lSafe, rSafe === "true" ? "true" : `(if ${renderSub(expr.left)} then ${rSafe} else true)`])
      if (expr.op === "||") return joinAnd([lSafe, rSafe === "true" ? "true" : `(if ${renderSub(expr.left)} then true else ${rSafe})`])
      if (expr.op === "+" || expr.op === "-" || expr.op === "*") return joinAnd([lSafe, rSafe, `SpIsSafeInt(${renderSub(expr)})`])
      return joinAnd([lSafe, rSafe])
    }
    case "if": {
      const cSafe = renderArithSafeExpr(expr.cond, renderSub, sanitize, helperSafeNames)
      const tSafe = renderArithSafeExpr(expr.thenExpr, renderSub, sanitize, helperSafeNames, expected)
      const eSafe = renderArithSafeExpr(expr.elseExpr, renderSub, sanitize, helperSafeNames, expected)
      const br = tSafe === "true" && eSafe === "true" ? "true" : `(if ${renderSub(expr.cond)} then ${tSafe} else ${eSafe})`
      return joinAnd([cSafe, br])
    }
    case "let": {
      const vSafe = renderArithSafeExpr(expr.value, renderSub, sanitize, helperSafeNames, expr.valueType)
      const bSafe = renderArithSafeExpr(expr.body, renderSub, sanitize, helperSafeNames, expected)
      const bound = bSafe === "true" ? "true" : `(var ${sanitize(expr.name)} := ${renderSub(expr.value, expr.valueType)}; ${bSafe})`
      return joinAnd([vSafe, bound])
    }
    case "record":
      return joinAnd(expr.fields.map((f) => renderArithSafeExpr(f.value, renderSub, sanitize, helperSafeNames)))
    case "update":
      return joinAnd([
        renderArithSafeExpr(expr.base, renderSub, sanitize, helperSafeNames, expected),
        ...expr.updates.map((u) => renderArithSafeExpr(u.value, renderSub, sanitize, helperSafeNames)),
      ])
    case "array":
      return joinAnd(expr.items.map((i) => renderArithSafeExpr(i, renderSub, sanitize, helperSafeNames, expected?.kind === "array" ? expected.element : undefined)))
    case "call": {
      const argsSafe = expr.args.map((a) => renderArithSafeExpr(a, renderSub, sanitize, helperSafeNames))
      if (helperSafeNames.has(expr.name)) {
        const callArgs = expr.args.map((a) => renderSub(a)).join(", ")
        return joinAnd([...argsSafe, `SpArithSafe_${sanitize(expr.name)}(${callArgs})`])
      }
      return joinAnd(argsSafe)
    }
    case "field":
    case "len":
      return renderArithSafeExpr(expr.target, renderSub, sanitize, helperSafeNames)
    case "index":
      return joinAnd([renderArithSafeExpr(expr.target, renderSub, sanitize, helperSafeNames), renderArithSafeExpr(expr.index, renderSub, sanitize, helperSafeNames)])
    case "quant": {
      const srcSafe = renderArithSafeExpr(expr.source, renderSub, sanitize, helperSafeNames)
      const bodySafe = renderArithSafeExpr(expr.body, renderSub, sanitize, helperSafeNames)
      const qSafe = bodySafe === "true" ? "true" : `(forall ${sanitize(expr.param)} :: ${sanitize(expr.param)} in ${renderSub(expr.source)} ==> ${bodySafe})`
      return joinAnd([srcSafe, qSafe])
    }
    default:
      return "true"
  }
}
