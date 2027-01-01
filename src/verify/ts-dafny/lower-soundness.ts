import { childrenOf as kidsOf } from "./ir-children"
import type { TsModule, TsNode } from "./../ast-utils"
import { detectExtraJsNumberIssues } from "./js-number-soundness"
import { collectLoopSafeRanges } from "./lower-soundness-helpers"
import type { IrExpr, IrType, TrustBoundaryNote } from "./types"

const MUTATING_ARRAY_METHODS = new Set(["push", "pop", "shift", "unshift", "reverse", "sort", "splice", "fill", "copyWithin"])
const MUTATING_COLL_METHODS = new Set(["set", "add", "delete", "clear"])
const extractAliasPath = (ts: TsModule, node: TsNode): string | undefined => {
  let cur: TsNode = node
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isNonNullExpression(cur)) cur = cur.expression
  if (ts.isIdentifier(cur)) return cur.text
  if (!ts.isPropertyAccessExpression(cur)) return undefined
  const base = extractAliasPath(ts, cur.expression)
  return base !== undefined ? `${base}.${cur.name.text}` : undefined
}
const isMutatingCall = (ts: TsModule, n: TsNode): string | undefined => {
  if (!ts.isCallExpression(n) || !ts.isPropertyAccessExpression(n.expression)) return undefined
  const m = n.expression.name.text
  return MUTATING_ARRAY_METHODS.has(m) || MUTATING_COLL_METHODS.has(m) ? extractAliasPath(ts, n.expression.expression) : undefined
}
const isMutatingAssign = (ts: TsModule, n: TsNode): string | undefined =>
  ts.isBinaryExpression(n) &&
  n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
  n.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
  (ts.isElementAccessExpression(n.left) || ts.isPropertyAccessExpression(n.left))
    ? extractAliasPath(ts, n.left.expression)
    : undefined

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
export const detectAliasedMutation = (ts: TsModule, body: TsNode, modeled: ReadonlySet<number>): string | undefined => {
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
    const mutCall = modeled.has(n.getStart()) ? undefined : isMutatingCall(ts, n)
    if (mutCall !== undefined && isPathAliased(mutCall, aliasedSet)) {
      hit = `Aliased mutable value "${mutCall}" is mutated.`
      return
    }
    const mutAssign = modeled.has(n.getStart()) ? undefined : isMutatingAssign(ts, n)
    if (mutAssign !== undefined && isPathAliased(mutAssign, aliasedSet)) {
      hit = `Aliased mutable value "${mutAssign}" is mutated via assignment.`
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return hit
}

const exprKey = (e: IrExpr): string | undefined => {
  if (e.kind === "var") return `v:${e.name}`
  if (e.kind === "result") return "result"
  if (e.kind === "field") {
    const t = exprKey(e.target)
    return t !== undefined ? `f:${t}.${e.field}` : undefined
  }
  if (e.kind === "index") {
    const t = exprKey(e.target),
      i = exprKey(e.index)
    return t !== undefined && i !== undefined ? `i:${t}[${i}]` : undefined
  }
  return undefined
}
const exprContainsReal = (e: IrExpr, realParams: ReadonlySet<string>): boolean =>
  e.kind === "real" ||
  (e.kind === "var" && realParams.has(e.name)) ||
  ((e.kind === "unop" || e.kind === "old") && exprContainsReal(e.expr, realParams)) ||
  (e.kind === "binop" && (exprContainsReal(e.left, realParams) || exprContainsReal(e.right, realParams))) ||
  (e.kind === "ternary" && (exprContainsReal(e.cond, realParams) || exprContainsReal(e.thenExpr, realParams) || exprContainsReal(e.elseExpr, realParams))) ||
  (e.kind === "call" && e.args.some((a) => exprContainsReal(a, realParams)))
const exprContainsFloatArith = (e: IrExpr, realParams: ReadonlySet<string>): boolean =>
  (e.kind === "real" && !Number.isInteger(e.value)) ||
  (e.kind === "var" && realParams.has(e.name)) ||
  (e.kind === "binop" &&
    (e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/") &&
    (exprContainsFloatArith(e.left, realParams) || exprContainsFloatArith(e.right, realParams))) ||
  (e.kind === "unop" && exprContainsFloatArith(e.expr, realParams))

const MAX_SAFE_INT_VALUE = 9007199254740991
const SAFE_BIG = BigInt(MAX_SAFE_INT_VALUE)
type IntRange = readonly [bigint, bigint]
const INT_ROUND_HELPERS = new Set(["MathFloor", "MathCeil", "MathTrunc", "MathRound"])
const IEEE_INTRINSICS = new Set(["MathSqrt", "IsFinite", "IsInteger", "IsNaN", "JsSameValue"])

const flattenConjuncts = (e: IrExpr, out: IrExpr[]): void => {
  if (e.kind === "binop" && e.op === "&&") {
    flattenConjuncts(e.left, out)
    flattenConjuncts(e.right, out)
  } else out.push(e)
}
const isUnsafeNumLit = (e: IrExpr): boolean => (e.kind === "int" || e.kind === "real") && (!Number.isFinite(e.value) || Math.abs(e.value) > MAX_SAFE_INT_VALUE)
const litAsSafeBig = (e: IrExpr): bigint | undefined => {
  const v =
    e.kind === "unop" && e.op === "-" ? (e.expr.kind === "int" || e.expr.kind === "real" ? -e.expr.value : undefined) : e.kind === "int" || e.kind === "real" ? e.value : undefined
  return v !== undefined && Number.isSafeInteger(v) ? BigInt(v) : undefined
}
const inSafe = (lo: bigint, hi: bigint): boolean => lo >= -SAFE_BIG && hi <= SAFE_BIG
const FLIP_CMP: Readonly<Record<string, string>> = { "<": ">", "<=": ">=", ">": "<", ">=": "<=", "==": "==" }

const collectExplicitIntParams = (reqs: readonly IrExpr[], numericVars: ReadonlySet<string>): ReadonlySet<string> => {
  const cs: IrExpr[] = []
  for (const r of reqs) flattenConjuncts(r, cs)
  const out = new Set<string>()
  for (const c of cs) {
    if (c.kind === "call" && (c.name === "IsSafeInt" || c.name === "isSafeInteger")) {
      for (const a of c.args) if (a.kind === "var" && numericVars.has(a.name)) out.add(a.name)
    }
  }
  return out
}
const collectSafeRanges = (reqs: readonly IrExpr[], explicitIntVars: ReadonlySet<string>, constantBounds: ReadonlyMap<string, IntRange>): ReadonlyMap<string, IntRange> => {
  const cs: IrExpr[] = []
  for (const r of reqs) flattenConjuncts(r, cs)
  const out = new Map(constantBounds)
  for (const p of explicitIntVars) out.set(p, [-SAFE_BIG, SAFE_BIG])
  for (const c of cs) {
    if (c.kind !== "binop" || c.op !== "==") continue
    const variable = c.left.kind === "var" ? c.left : c.right.kind === "var" ? c.right : undefined
    const value = variable === c.left ? litAsSafeBig(c.right) : litAsSafeBig(c.left)
    if (variable !== undefined && value !== undefined && !out.has(variable.name)) out.set(variable.name, [value, value])
  }
  for (const c of cs) {
    if (c.kind !== "binop") continue
    const lk = litAsSafeBig(c.left),
      rk = litAsSafeBig(c.right)
    const [v, op, k] =
      c.left.kind === "var" && rk !== undefined ? [c.left.name, c.op, rk] : c.right.kind === "var" && lk !== undefined ? [c.right.name, FLIP_CMP[c.op] ?? "", lk] : []
    if (v === undefined || k === undefined || !out.has(v) || constantBounds.has(v)) continue
    const [lo, hi] = out.get(v)!
    if (op === ">=") out.set(v, [k > lo ? k : lo, hi])
    else if (op === ">") out.set(v, [k + 1n > lo ? k + 1n : lo, hi])
    else if (op === "<=") out.set(v, [lo, k < hi ? k : hi])
    else if (op === "<") out.set(v, [lo, k - 1n < hi ? k - 1n : hi])
    else if (op === "==") out.set(v, [k > lo ? k : lo, k < hi ? k : hi])
  }
  return out
}
const safeRangeOf = (e: IrExpr, env: ReadonlyMap<string, IntRange>): IntRange | undefined => {
  if (e.kind === "int" || e.kind === "real") {
    const v = litAsSafeBig(e)
    return v !== undefined ? [v, v] : undefined
  }
  if (e.kind === "len") return [0n, 4294967295n]
  if (e.kind === "var") return env.get(e.name)
  if (e.kind === "unop" && e.op === "-") {
    const r = safeRangeOf(e.expr, env)
    return r !== undefined && inSafe(-r[1], -r[0]) ? [-r[1], -r[0]] : undefined
  }
  if (e.kind === "binop") {
    const l = safeRangeOf(e.left, env),
      r = safeRangeOf(e.right, env)
    if (l === undefined || r === undefined) return undefined
    if (e.op === "+") return inSafe(l[0] + r[0], l[1] + r[1]) ? [l[0] + r[0], l[1] + r[1]] : undefined
    if (e.op === "-") return inSafe(l[0] - r[1], l[1] - r[0]) ? [l[0] - r[1], l[1] - r[0]] : undefined
    if (e.op === "*") {
      const ps = [l[0] * r[0], l[0] * r[1], l[1] * r[0], l[1] * r[1]]
      const [lo, hi] = [ps.reduce((a, b) => (a < b ? a : b)), ps.reduce((a, b) => (a > b ? a : b))]
      return inSafe(lo, hi) ? [lo, hi] : undefined
    }
    if (e.op === "%" && (r[0] > 0n || r[1] < 0n)) {
      const m = (r[1] > -r[0] ? r[1] : -r[0]) - 1n
      const [lo, hi] = [l[0] >= 0n ? 0n : -m, l[1] <= 0n ? 0n : m]
      return inSafe(lo, hi) ? [lo, hi] : undefined
    }
    if (e.op === "/" && isExactJsIntDiv(e) && (r[0] > 0n || r[1] < 0n)) {
      const [lo, hi] = [l[0] < -l[1] ? l[0] : -l[1], l[1] > -l[0] ? l[1] : -l[0]]
      return inSafe(lo, hi) ? [lo, hi] : undefined
    }
    return undefined
  }
  if (e.kind === "ternary") {
    const t = safeRangeOf(e.thenExpr, env),
      f = safeRangeOf(e.elseExpr, env)
    return t !== undefined && f !== undefined ? [t[0] < f[0] ? t[0] : f[0], t[1] > f[1] ? t[1] : f[1]] : undefined
  }
  if (e.kind === "call" && INT_ROUND_HELPERS.has(e.name) && e.args.length === 1) return safeRangeOf(e.args[0]!, env)
  if (e.kind === "call" && e.args.length === 1 && (e.name === "MathSign" || e.name === "MathSignReal" || e.name === "MathAbs")) {
    const r = safeRangeOf(e.args[0]!, env)
    if (r === undefined) return undefined
    if (e.name !== "MathAbs") return [-1n, 1n]
    return [0n, r[1] > -r[0] ? r[1] : -r[0]]
  }
  if (e.kind === "call" && e.args.length === 2 && (e.name === "MathMin" || e.name === "MathMax")) {
    const a = safeRangeOf(e.args[0]!, env)
    const b = safeRangeOf(e.args[1]!, env)
    if (a !== undefined && b !== undefined) return [a[0] < b[0] ? a[0] : b[0], a[1] > b[1] ? a[1] : b[1]]
  }
  return undefined
}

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
export const detectParamMutation = (ts: TsModule, paramNames: ReadonlySet<string>, body: TsNode, modeled: ReadonlySet<number>): string | undefined => {
  if (paramNames.size === 0) return undefined
  let hit: string | undefined
  const rootOf = (path: string | undefined): string | undefined => {
    if (path === undefined) return undefined
    const dot = path.indexOf(".")
    return dot >= 0 ? path.slice(0, dot) : path
  }
  const visit = (n: TsNode): void => {
    if (hit !== undefined) return
    const mutCall = modeled.has(n.getStart()) ? undefined : rootOf(isMutatingCall(ts, n))
    if (mutCall !== undefined && paramNames.has(mutCall)) {
      hit = `In-place mutation of parameter array "${mutCall}" is outside pure Dafny sequence semantics.`
      return
    }
    const mutAssign = modeled.has(n.getStart()) ? undefined : rootOf(isMutatingAssign(ts, n))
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

/** A slot observation is an operation on the JS array domain. It survives
 * substitution of indices, destructuring and aliases. Map lookup and string
 * indexing have independent domains, even when the payload is an Option. */
export const arrayElementReads = (expressions: readonly IrExpr[], typeOf: (value: IrExpr) => IrType): IrType[] => {
  const seen = new Set<IrExpr>()
  const observed = new Set<IrType>()
  const visit = (e: IrExpr): void => {
    if (seen.has(e) || (e.kind === "quant" && e.elementRefinement)) return
    seen.add(e)
    if (e.kind === "index") {
      const owner = typeOf(e.target)
      if (e.arraySlot) observed.add(e.arraySlot)
      else if (owner.kind === "seq") observed.add(owner.elem)
    }
    kidsOf(e).forEach(visit)
  }
  expressions.forEach(visit)
  return [...observed]
}

/** Detect IEEE-754 float exact equality, real division, NaN-unsound reflexivity, and non-safe-integer-closed arithmetic. */
export const detectFloatIntSoundnessIssues = (
  name: string,
  line: number,
  filePath: string,
  varTypes: ReadonlyMap<string, string>,
  constantBounds: ReadonlyMap<string, IntRange>,
  reqs: readonly IrExpr[],
  enss: readonly IrExpr[],
  bodyExprs: readonly IrExpr[],
  stmts: readonly import("./types").IrStmt[] = [],
  bodyExpr?: IrExpr,
  typeOf?: (e: IrExpr) => IrType
): readonly TrustBoundaryNote[] => {
  const isNumeric = (e: IrExpr): boolean => {
    const type = typeOf?.(e)
    return type?.kind === "prim" && (type.name === "int" || type.name === "real" || type.name === "nat")
  }
  const notes: TrustBoundaryNote[] = []
  const realParams = new Set([...varTypes.entries()].filter(([, t]) => t === "real").map(([k]) => k))
  const numericVars = new Set([...varTypes.entries()].filter(([, t]) => t === "int" || t === "real").map(([k]) => k))
  if (stmts.length > 0) collectLocalNumericTypes(stmts, realParams, numericVars)
  const explicitIntVars = collectExplicitIntParams(reqs, numericVars)
  const safeRanges = collectLoopSafeRanges(stmts, collectSafeRanges(reqs, explicitIntVars, constantBounds))
  const seen = new Set<string>()
  const addNote = (key: string, reason: string, check?: TrustBoundaryNote["check"]): void => {
    if (!seen.has(key)) {
      seen.add(key)
      notes.push({ name, reason, line, filePath, kind: "float-semantics", ...(check ? { check } : {}) })
    }
  }
  const scanArith = (e: IrExpr, isEq: boolean): void => {
    const arithVars = new Map<string, number>()
    collectArithParams(e, numericVars, arithVars)
    if (arithVars.size > 0 && safeRangeOf(e, safeRanges) === undefined) {
      for (const p of arithVars.keys()) {
        addNote(
          `${isEq ? "unbounded-arith" : "float-arith"}-${p}`,
          isEq
            ? `Arithmetic equality on number "${p}" lacks a safe-integer closure bound; IEEE-754 Float64 rounding or NaN/Infinity can violate it.`
            : `Arithmetic on number "${p}" is not proven closed in IEEE-754 safe-integer range (±9007199254740991); route through IEEE-754 Float64 verification.`
        )
      }
    }
  }
  const addUnsafeRange = (): void =>
    addNote("unsafe-range", "Numeric literal exceeds IEEE-754 safe integer range (±9007199254740991); route through IEEE-754 Float64 verification.")
  const checkUnsafeLit = (e: IrExpr): void => (isUnsafeNumLit(e) ? addUnsafeRange() : kidsOf(e).forEach(checkUnsafeLit))
  reqs.forEach(checkUnsafeLit)
  const scanned = new Map<IrExpr, number>()
  const scan = (e: IrExpr, inContract: boolean, inIntRound = false): void => {
    const bit = 1 << ((inContract ? 2 : 0) + (inIntRound ? 1 : 0))
    const seen = scanned.get(e) ?? 0
    if (seen & bit) return
    scanned.set(e, seen | bit)
    // The UTF-16 input pass checks this operand in its actual branch and loop context.
    if (e.kind === "call" && e.name === "SpUtf16IndexInput") return
    if (isUnsafeNumLit(e)) addUnsafeRange()
    if (e.kind === "binop" && (e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/")) {
      if (e.op === "/" && !isExactJsIntDiv(e)) {
        if (exprContainsReal(e.left, realParams) || exprContainsReal(e.right, realParams)) {
          addNote("real-div", "IEEE-754 floating-point division rounds (e.g. (1/49)*49 !== 1); cannot be soundly proved over mathematical reals.")
        } else if (!inIntRound) {
          addNote("raw-div", "IEEE-754 floating-point division on number returns a float (not integer division); use Math.floor/ceil/trunc/round or exact integer division.")
        }
      }
      if (!inIntRound && (e.op !== "/" || !isExactJsIntDiv(e))) scanArith(e, false)
      if (!inIntRound && isNumeric(e.left) && isNumeric(e.right) && safeRangeOf(e, safeRanges) === undefined) {
        addNote("numeric-arithmetic", "JavaScript Number arithmetic requires exact Float64 semantics unless the operation is closed over safe integers.")
      }
    }
    if (e.kind === "binop" && (e.op === "==" || e.op === "!=")) {
      const lk = exprKey(e.left),
        rk = exprKey(e.right)
      if (lk !== undefined && lk === rk && (e.left.kind === "result" || (e.left.kind === "var" && numericVars.has(e.left.name)))) {
        addNote("nan-refl", "IEEE-754 NaN breaks reflexivity (NaN === NaN is false); add a non-NaN assumption or guard.")
      }
      if (
        (exprContainsFloatArith(e.left, realParams) || exprContainsFloatArith(e.right, realParams)) &&
        (exprContainsReal(e.left, realParams) || exprContainsReal(e.right, realParams))
      ) {
        addNote("float-eq", "Exact IEEE-754 floating-point equality cannot be soundly proved over mathematical reals.")
      }
      scanArith(e.left, true)
      scanArith(e.right, true)
    }
    if (e.kind === "binop" && (e.op === ">=" || e.op === "<=") && isNumeric(e.left)) {
      const left = exprKey(e.left)
      if (left !== undefined && left === exprKey(e.right) && safeRangeOf(e.left, safeRanges) === undefined) {
        addNote("nan-order", "A JavaScript Number does not order against itself when the value is NaN.")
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
    if (e.kind === "call" && IEEE_INTRINSICS.has(e.name)) {
      if (e.numberTruthiness) addNote("number-truthiness", "JavaScript Number truthiness needs exact Float64 semantics or a certified exact integer.", "number-truthiness")
      else addNote(`intrinsic-${e.name}`, `JavaScript intrinsic ${e.name} requires exact Float64 semantics.`)
    }
    if (
      e.kind === "call" &&
      (INT_ROUND_HELPERS.has(e.name) || e.name === "MathMin" || e.name === "MathMax" || e.name === "MathSign" || e.name === "MathSignReal" || e.name === "MathAbs") &&
      e.args.some((arg) => safeRangeOf(arg, safeRanges) === undefined)
    ) {
      addNote(`round-${e.name}`, `JavaScript intrinsic ${e.name} has an operand outside the established safe-integer domain.`)
    }
    const nextRound = inIntRound || (e.kind === "binop" && isExactJsIntDiv(e))
    if (e.kind === "call" && INT_ROUND_HELPERS.has(e.name) && e.args.length === 1) {
      const a0 = e.args[0]!
      if (a0.kind === "binop" && a0.op === "/" && safeRangeOf(a0.left, safeRanges) !== undefined && safeRangeOf(a0.right, safeRanges) !== undefined) return
    }
    kidsOf(e).forEach((k) => scan(k, inContract, nextRound))
  }
  for (const e of enss) scan(e, true)
  for (const e of reqs) scan(e, true)
  const returnExpressions = bodyExpr === undefined ? bodyExprs : [bodyExpr]
  for (const e of returnExpressions) scan(e, false)
  detectExtraJsNumberIssues({
    numericVars,
    explicitIntVars,
    safeRanges,
    safeRangeOf,
    reqs,
    enss,
    bodyExprs: returnExpressions,
    ...(bodyExpr !== undefined ? { bodyExpr } : {}),
    addNote,
  })
  const ensConstEq = enss.some(
    (e) => e.kind === "binop" && (e.op === "==" || e.op === "!=") && ((e.left.kind === "result" && e.right.kind === "int") || (e.right.kind === "result" && e.left.kind === "int"))
  )
  if (ensConstEq) {
    const bodyArith = new Map<string, number>()
    for (const e of bodyExprs) collectArithParams(e, numericVars, bodyArith)
    const bodyClosed = bodyExprs.every((e) => {
      const m = new Map<string, number>()
      collectArithParams(e, numericVars, m)
      return m.size === 0 || safeRangeOf(e, safeRanges) !== undefined
    })
    if (!bodyClosed) {
      for (const [p, count] of bodyArith) {
        if (count >= 2) addNote(`unbounded-cancel-${p}`, `Arithmetic identity on number "${p}" lacks a safe-integer closure bound; IEEE-754 Float64 rounding can violate it.`)
      }
    }
  }
  return notes
}

export { collectExprsFromStmts, extractNotNullGuardPath, extractNotNullGuardPaths, substExprDeep } from "./lower-soundness-helpers"
