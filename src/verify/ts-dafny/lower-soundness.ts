// Soundness guards and IR helpers for ts-dafny lowering (aliasing, null/undefined, float/int accuracy, narrowing).
import type { TsModule, TsNode } from "./../ast-utils"
import type { IrExpr, TrustBoundaryNote } from "./types"

const MUTATING_ARRAY_METHODS = new Set(["push", "pop", "shift", "unshift", "reverse", "sort", "splice", "fill", "copyWithin"])
const MUTATING_COLL_METHODS = new Set(["set", "add", "delete", "clear"])

const extractAliasPath = (ts: TsModule, node: TsNode): string | undefined => {
  let cur: TsNode = node
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur)) cur = cur.expression
  if (ts.isIdentifier(cur)) return cur.text
  if (ts.isPropertyAccessExpression(cur)) {
    const base = extractAliasPath(ts, cur.expression)
    return base !== undefined ? `${base}.${cur.name.text}` : undefined
  }
  return undefined
}

const isMutatingCall = (ts: TsModule, n: TsNode): string | undefined => {
  if (!ts.isCallExpression(n) || !ts.isPropertyAccessExpression(n.expression)) return undefined
  const m = n.expression.name.text
  if (!MUTATING_ARRAY_METHODS.has(m) && !MUTATING_COLL_METHODS.has(m)) return undefined
  return extractAliasPath(ts, n.expression.expression)
}

const isMutatingAssign = (ts: TsModule, n: TsNode): string | undefined => {
  if (!ts.isBinaryExpression(n)) return undefined
  if (n.operatorToken.kind < ts.SyntaxKind.FirstAssignment || n.operatorToken.kind > ts.SyntaxKind.LastAssignment) return undefined
  if (ts.isElementAccessExpression(n.left)) return extractAliasPath(ts, n.left.expression)
  if (ts.isPropertyAccessExpression(n.left)) return extractAliasPath(ts, n.left.expression)
  return undefined
}

const isPathAliased = (path: string, aliasedSet: ReadonlySet<string>): boolean => {
  if (aliasedSet.has(path)) return true
  let dot = path.indexOf(".")
  while (dot > 0) {
    if (aliasedSet.has(path.slice(0, dot))) return true
    dot = path.indexOf(".", dot + 1)
  }
  return false
}

/** Detect aliased mutable array/object/collection locals (including property-access aliases) that are mutated in `body`. */
export const detectAliasedMutation = (ts: TsModule, body: TsNode): string | undefined => {
  const aliases = new Map<string, string>()
  const addAlias = (lhs: string, rhs: string): void => {
    const root = aliases.get(rhs) ?? rhs
    if (lhs !== root) aliases.set(lhs, root)
  }
  const collectAliases = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const rhs = extractAliasPath(ts, n.initializer)
      if (rhs !== undefined) addAlias(n.name.text, rhs)
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(n.left)) {
      const rhs = extractAliasPath(ts, n.right)
      if (rhs !== undefined) addAlias(n.left.text, rhs)
    }
    ts.forEachChild(n, collectAliases)
  }
  collectAliases(body)
  if (aliases.size === 0) return undefined

  const aliasedSet = new Set<string>([...aliases.keys(), ...aliases.values()])
  let hit: string | undefined
  const visit = (n: TsNode): void => {
    if (hit !== undefined) return
    const mutCall = isMutatingCall(ts, n)
    if (mutCall !== undefined && isPathAliased(mutCall, aliasedSet)) {
      hit = `Aliased mutable value "${mutCall}" is mutated.`
      return
    }
    const mutAssign = isMutatingAssign(ts, n)
    if (mutAssign !== undefined && isPathAliased(mutAssign, aliasedSet)) {
      hit = `Aliased mutable value "${mutAssign}" is mutated via assignment.`
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return hit
}

const typeMentionsBothNullAndUndefined = (ts: TsModule, typeNode: import("typescript").TypeNode | undefined): boolean => {
  if (typeNode === undefined) return false
  let sawNull = false
  let sawUndef = false
  const visit = (n: TsNode): void => {
    if (n.kind === ts.SyntaxKind.NullKeyword || (ts.isLiteralTypeNode(n) && n.literal.kind === ts.SyntaxKind.NullKeyword)) sawNull = true
    if (n.kind === ts.SyntaxKind.UndefinedKeyword) sawUndef = true
    ts.forEachChild(n, visit)
  }
  visit(typeNode)
  return sawNull && sawUndef
}

const scanExprFlags = (e: IrExpr, out: { hasNull: boolean; hasUndef: boolean; hasEq: boolean }): void => {
  switch (e.kind) {
    case "null":
      if (e.isUndefined) out.hasUndef = true
      else out.hasNull = true
      return
    case "binop":
      if (e.op === "==" || e.op === "!=") out.hasEq = true
      scanExprFlags(e.left, out)
      scanExprFlags(e.right, out)
      return
    case "unop":
    case "old":
      scanExprFlags(e.expr, out)
      return
    case "ternary":
      scanExprFlags(e.cond, out)
      scanExprFlags(e.thenExpr, out)
      scanExprFlags(e.elseExpr, out)
      return
    case "call":
      for (const a of e.args) scanExprFlags(a, out)
      return
    case "field":
    case "len":
      scanExprFlags(e.target, out)
      return
    case "index":
      scanExprFlags(e.target, out)
      scanExprFlags(e.index, out)
      return
    case "quant":
    case "let":
      if (e.kind === "let") scanExprFlags(e.value, out)
      scanExprFlags(e.body, out)
      return
    case "seq":
    case "set":
    case "tuple":
      for (const el of e.elems) scanExprFlags(el, out)
      return
    case "map":
      for (const en of e.entries) {
        scanExprFlags(en.key, out)
        scanExprFlags(en.value, out)
      }
      return
    case "record":
      for (const f of e.fields) scanExprFlags(f.value, out)
      return
    case "recordUpdate":
      scanExprFlags(e.base, out)
      for (const u of e.updates) scanExprFlags(u.value, out)
      return
    default:
      return
  }
}

/** Reject functions mixing both `null` and `undefined` in equality comparisons (Option<T> collapses both to None). */
export const detectNullUndefinedMix = (
  ts: TsModule,
  fn: import("typescript").FunctionDeclaration | import("typescript").ArrowFunction | import("typescript").FunctionExpression,
  reqs: readonly IrExpr[],
  enss: readonly IrExpr[],
  bodyExprs: readonly IrExpr[]
): string | undefined => {
  const flags = { hasNull: false, hasUndef: false, hasEq: false }
  const typeMix = fn.parameters.some((p) => typeMentionsBothNullAndUndefined(ts, p.type)) || typeMentionsBothNullAndUndefined(ts, fn.type)
  for (const e of [...reqs, ...enss, ...bodyExprs]) scanExprFlags(e, flags)
  if ((flags.hasNull && flags.hasUndef && flags.hasEq) || (typeMix && flags.hasEq)) {
    return "Cannot soundly distinguish null from undefined in equality comparison (Option<T> collapses both to None)."
  }
  return undefined
}

const exprKey = (e: IrExpr): string | undefined => {
  switch (e.kind) {
    case "var":
      return `v:${e.name}`
    case "result":
      return "result"
    case "field": {
      const t = exprKey(e.target)
      return t !== undefined ? `f:${t}.${e.field}` : undefined
    }
    case "index": {
      const t = exprKey(e.target)
      const i = exprKey(e.index)
      return t !== undefined && i !== undefined ? `i:${t}[${i}]` : undefined
    }
    default:
      return undefined
  }
}

const exprContainsReal = (e: IrExpr, realParams: ReadonlySet<string>): boolean => {
  switch (e.kind) {
    case "real":
      return true
    case "var":
      return realParams.has(e.name)
    case "unop":
    case "old":
      return exprContainsReal(e.expr, realParams)
    case "binop":
      return exprContainsReal(e.left, realParams) || exprContainsReal(e.right, realParams)
    case "ternary":
      return exprContainsReal(e.cond, realParams) || exprContainsReal(e.thenExpr, realParams) || exprContainsReal(e.elseExpr, realParams)
    case "call":
      return e.args.some((a) => exprContainsReal(a, realParams))
    default:
      return false
  }
}

const exprContainsFloatArith = (e: IrExpr, realParams: ReadonlySet<string>): boolean => {
  switch (e.kind) {
    case "real":
      return !Number.isInteger(e.value)
    case "var":
      return realParams.has(e.name)
    case "binop":
      return (e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/") && (exprContainsFloatArith(e.left, realParams) || exprContainsFloatArith(e.right, realParams))
    case "unop":
      return exprContainsFloatArith(e.expr, realParams)
    default:
      return false
  }
}

const MIN_SAFE_INT_VALUE = -9007199254740991
const MAX_SAFE_INT_VALUE = 9007199254740991
const INT_ROUND_HELPERS = new Set(["MathFloor", "MathCeil", "MathTrunc", "MathRound"])

const flattenConjuncts = (e: IrExpr, out: IrExpr[]): void => {
  if (e.kind === "binop" && e.op === "&&") {
    flattenConjuncts(e.left, out)
    flattenConjuncts(e.right, out)
  } else out.push(e)
}
const isSafeBound = (e: IrExpr, p: string, val: number, isLo: boolean): boolean => {
  if (e.kind !== "binop" || (e.op !== "<=" && e.op !== ">=")) return false
  const [lit, v] = (e.op === "<=") === isLo ? [e.left, e.right] : [e.right, e.left]
  return lit.kind === "int" && lit.value === val && v.kind === "var" && v.name === p
}

const collectExplicitIntParams = (reqs: readonly IrExpr[], numericVars: ReadonlySet<string>): ReadonlySet<string> => {
  const cs: IrExpr[] = []
  for (const r of reqs) flattenConjuncts(r, cs)
  const out = new Set<string>()
  for (const c of cs) {
    if (c.kind === "call" && (c.name === "IsSafeInt" || c.name === "isSafeInteger" || c.name === "isInteger")) {
      for (const a of c.args) if (a.kind === "var" && numericVars.has(a.name)) out.add(a.name)
    }
  }
  for (const p of numericVars) {
    if (!out.has(p) && cs.some((c) => isSafeBound(c, p, MIN_SAFE_INT_VALUE, true)) && cs.some((c) => isSafeBound(c, p, MAX_SAFE_INT_VALUE, false))) out.add(p)
  }
  return out
}

const isIntProvenExpr = (e: IrExpr, intVars: ReadonlySet<string>): boolean =>
  e.kind === "int" ||
  e.kind === "len" ||
  (e.kind === "var" && intVars.has(e.name)) ||
  (e.kind === "call" && INT_ROUND_HELPERS.has(e.name)) ||
  (e.kind === "unop" && e.op === "-" && isIntProvenExpr(e.expr, intVars))

const hasAnyParamBound = (reqs: readonly IrExpr[], paramName: string): boolean => {
  const mentions = (e: IrExpr): boolean => {
    if (e.kind === "call" && e.name === "IsSafeInt" && e.args.some((a) => a.kind === "var" && a.name === paramName)) return true
    if (e.kind === "binop") {
      if (e.op === "<" || e.op === "<=" || e.op === ">" || e.op === ">=") {
        if ((e.left.kind === "var" && e.left.name === paramName) || (e.right.kind === "var" && e.right.name === paramName)) return true
      }
      return mentions(e.left) || mentions(e.right)
    }
    return false
  }
  return reqs.some(mentions)
}

const collectArithParams = (e: IrExpr, numericVars: ReadonlySet<string>, out: Map<string, number>, inArith = false): void => {
  if (e.kind === "var" && inArith && numericVars.has(e.name)) {
    out.set(e.name, (out.get(e.name) ?? 0) + 1)
  } else if (e.kind === "binop") {
    const arith = inArith || e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/"
    collectArithParams(e.left, numericVars, out, arith)
    collectArithParams(e.right, numericVars, out, arith)
  } else if (e.kind === "unop") {
    collectArithParams(e.expr, numericVars, out, inArith)
  }
}

const collectLocalNumericTypes = (stmts: readonly import("./types").IrStmt[], realParams: Set<string>, numericVars: Set<string>): void => {
  const decls: import("./types").IrStmt[] = []
  const gather = (list: readonly import("./types").IrStmt[]): void => {
    for (const s of list) {
      if (s.kind === "varDecl") decls.push(s)
      else if (s.kind === "block") gather(s.stmts)
      else if (s.kind === "if") {
        gather(s.thenBranch)
        if (s.elseBranch !== undefined) gather(s.elseBranch)
      } else if (s.kind === "while") gather(s.body)
    }
  }
  gather(stmts)
  let changed = true
  while (changed) {
    changed = false
    for (const s of decls) {
      if (s.kind !== "varDecl") continue
      if (s.type?.kind === "prim" && s.type.name === "real" && !realParams.has(s.name)) {
        realParams.add(s.name)
        numericVars.add(s.name)
        changed = true
      } else if (s.init !== undefined && !realParams.has(s.name) && (exprContainsReal(s.init, realParams) || exprContainsFloatArith(s.init, realParams))) {
        realParams.add(s.name)
        numericVars.add(s.name)
        changed = true
      }
    }
  }
}

/** Detect in-place mutation of parameter arrays/collections/objects (e.g. `xs[0] = 1`, `xs.push(...)`). */
export const detectParamMutation = (ts: TsModule, paramNames: ReadonlySet<string>, body: TsNode): string | undefined => {
  if (paramNames.size === 0) return undefined
  let hit: string | undefined
  const rootOf = (path: string | undefined): string | undefined => {
    if (path === undefined) return undefined
    const dot = path.indexOf(".")
    return dot >= 0 ? path.slice(0, dot) : path
  }
  const visit = (n: TsNode): void => {
    if (hit !== undefined) return
    const mutCall = rootOf(isMutatingCall(ts, n))
    if (mutCall !== undefined && paramNames.has(mutCall)) {
      hit = `In-place mutation of parameter array "${mutCall}" is outside pure Dafny sequence semantics.`
      return
    }
    const mutAssign = rootOf(isMutatingAssign(ts, n))
    if (mutAssign !== undefined && paramNames.has(mutAssign)) {
      hit = `In-place mutation of parameter array "${mutAssign}" is outside pure Dafny sequence semantics.`
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return hit
}

const simpleExprKey = (e: IrExpr): string | undefined => (e.kind === "int" ? `n:${e.value}` : e.kind === "real" ? `r:${e.raw ?? e.value}` : exprKey(e))

const isExactJsIntDiv = (e: IrExpr): boolean =>
  e.kind === "binop" &&
  e.op === "/" &&
  e.left.kind === "binop" &&
  e.left.op === "-" &&
  e.left.right.kind === "binop" &&
  e.left.right.op === "%" &&
  simpleExprKey(e.left.left) !== undefined &&
  simpleExprKey(e.left.left) === simpleExprKey(e.left.right.left) &&
  simpleExprKey(e.right) !== undefined &&
  simpleExprKey(e.right) === simpleExprKey(e.left.right.right)

/** Detect IEEE-754 float exact equality, real division, NaN-unsound reflexivity, and non-integer-proven arithmetic. */
export const detectFloatIntSoundnessIssues = (
  name: string,
  line: number,
  filePath: string,
  varTypes: ReadonlyMap<string, string>,
  reqs: readonly IrExpr[],
  enss: readonly IrExpr[],
  bodyExprs: readonly IrExpr[],
  stmts: readonly import("./types").IrStmt[] = []
): readonly TrustBoundaryNote[] => {
  const notes: TrustBoundaryNote[] = []
  const realParams = new Set([...varTypes.entries()].filter(([, t]) => t === "real").map(([k]) => k))
  const numericVars = new Set([...varTypes.entries()].filter(([, t]) => t === "int" || t === "real").map(([k]) => k))
  if (stmts.length > 0) collectLocalNumericTypes(stmts, realParams, numericVars)
  const explicitIntVars = collectExplicitIntParams(reqs, numericVars)
  const seen = new Set<string>()
  const addNote = (key: string, reason: string): void => {
    if (seen.has(key)) return
    seen.add(key)
    notes.push({ name, reason, line, filePath, kind: "float-semantics" })
  }

  const scan = (e: IrExpr, inContract: boolean, inIntRound = false): void => {
    if (e.kind === "binop" && (e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/")) {
      if (e.op === "/" && !isExactJsIntDiv(e)) {
        if (exprContainsReal(e.left, realParams) || exprContainsReal(e.right, realParams)) {
          addNote("real-div", "IEEE-754 floating-point division rounds (e.g. (1/49)*49 !== 1); cannot be soundly proved over mathematical reals.")
        } else if (!inIntRound) {
          addNote(
            "raw-div",
            "IEEE-754 floating-point division on number returns a float (not integer division); use Math.floor/ceil/trunc/round or exact integer division (a - (a % b)) / b."
          )
        }
      }
      if (!inIntRound && (e.op !== "/" || !isExactJsIntDiv(e))) {
        const arithVars = new Map<string, number>()
        collectArithParams(e, numericVars, arithVars)
        for (const p of arithVars.keys()) {
          if (!explicitIntVars.has(p) && !(isIntProvenExpr(e.left, explicitIntVars) && isIntProvenExpr(e.right, explicitIntVars))) {
            addNote(
              `float-arith-${p}`,
              `Arithmetic on number "${p}" lacks an explicit integer precondition (Number.isSafeInteger/IsSafeInt/Number.isInteger); route through IEEE-754 Float64 verification.`
            )
          }
        }
      }
    }
    if (e.kind === "binop" && (e.op === "==" || e.op === "!=")) {
      const lk = exprKey(e.left)
      const rk = exprKey(e.right)
      if (lk !== undefined && lk === rk && (e.left.kind === "result" || (e.left.kind === "var" && numericVars.has(e.left.name)))) {
        addNote("nan-refl", "IEEE-754 NaN breaks reflexivity (NaN === NaN is false); add a non-NaN assumption or guard.")
      }
      if (
        (exprContainsFloatArith(e.left, realParams) || exprContainsFloatArith(e.right, realParams)) &&
        (exprContainsReal(e.left, realParams) || exprContainsReal(e.right, realParams))
      ) {
        addNote("float-eq", "Exact IEEE-754 floating-point equality cannot be soundly proved over mathematical reals.")
      }
      const eqArith = new Map<string, number>()
      collectArithParams(e.left, numericVars, eqArith)
      collectArithParams(e.right, numericVars, eqArith)
      for (const p of eqArith.keys()) {
        if (!explicitIntVars.has(p)) {
          addNote(`unbounded-arith-${p}`, `Arithmetic equality on number "${p}" lacks an explicit integer precondition; IEEE-754 Float64 rounding or NaN/Infinity can violate it.`)
        }
      }
    }
    if (inContract && e.kind === "binop" && (e.op === ">" || e.op === "<" || e.op === ">=" || e.op === "<=")) {
      const param =
        e.left.kind === "result" && e.right.kind === "var" && numericVars.has(e.right.name)
          ? e.right.name
          : e.right.kind === "result" && e.left.kind === "var" && numericVars.has(e.left.name)
            ? e.left.name
            : undefined
      if (param !== undefined) {
        if ((e.op === ">" || e.op === "<") && !explicitIntVars.has(param)) {
          addNote(`unbounded-${param}`, `Strict monotonicity against number "${param}" fails at IEEE-754 2^53 precision or NaN; add Number.isSafeInteger/IsSafeInt precondition.`)
        } else if ((e.op === ">=" || e.op === "<=") && !hasAnyParamBound(reqs, param)) {
          addNote(`unbounded-nonstrict-${param}`, `Comparison against unbounded number "${param}" fails on NaN; add numeric bounds in requires.`)
        }
      }
    }
    switch (e.kind) {
      case "binop":
        scan(e.left, inContract, inIntRound)
        scan(e.right, inContract, inIntRound)
        return
      case "unop":
      case "old":
        scan(e.expr, inContract, inIntRound)
        return
      case "ternary":
        scan(e.cond, inContract, inIntRound)
        scan(e.thenExpr, inContract, inIntRound)
        scan(e.elseExpr, inContract, inIntRound)
        return
      case "call": {
        const nextRound = inIntRound || INT_ROUND_HELPERS.has(e.name)
        for (const a of e.args) scan(a, inContract, nextRound)
        return
      }
      case "quant":
        scan(e.body, inContract, inIntRound)
        return
      case "let":
        scan(e.value, inContract, inIntRound)
        scan(e.body, inContract, inIntRound)
        return
      default:
        return
    }
  }
  for (const e of enss) scan(e, true)
  for (const e of bodyExprs) scan(e, false)
  const ensConstEq = enss.some(
    (e) => e.kind === "binop" && (e.op === "==" || e.op === "!=") && ((e.left.kind === "result" && e.right.kind === "int") || (e.right.kind === "result" && e.left.kind === "int"))
  )
  if (ensConstEq) {
    const bodyArith = new Map<string, number>()
    for (const e of bodyExprs) collectArithParams(e, numericVars, bodyArith)
    for (const [p, count] of bodyArith) {
      if (count >= 2 && !explicitIntVars.has(p)) {
        addNote(`unbounded-cancel-${p}`, `Arithmetic identity on number "${p}" lacks an explicit integer precondition; IEEE-754 Float64 rounding or NaN/Infinity can violate it.`)
      }
    }
  }
  return notes
}

export { collectExprsFromStmts, extractNotNullGuardPath, extractNotNullGuardPaths, substExprDeep } from "./lower-soundness-helpers"
