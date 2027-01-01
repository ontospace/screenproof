// AST helpers for ping-pong verification: fresh-allocation/helper tracking, guard parsing, and state updates.
import { unwrapExpr } from "../../ast-utils"
import { fastCalleeName, fastNodeText } from "./index"

export { unwrapExpr }

export type TsMod = typeof import("typescript")
export type TsNode = import("typescript").Node
export type TsSf = import("typescript").SourceFile
export type TsExpr = import("typescript").Expression
export type Op = "==" | "!=" | "<" | "<=" | ">" | ">=" | "truthy" | "falsy"
export type GuardTransform = "len" | "trim" | "trimLen"
export type LiteralVal = { readonly kind: "int"; readonly value: number } | { readonly kind: "str"; readonly value: string } | { readonly kind: "bool"; readonly value: boolean }

export type Guard = {
  readonly lhs: string
  readonly op: Op
  readonly rhs?: LiteralVal
  readonly transform?: GuardTransform
}

export type StateUpd =
  | { readonly field: string; readonly kind: "int-const"; readonly value: number }
  | { readonly field: string; readonly kind: "int-delta"; readonly value: number }
  | { readonly field: string; readonly kind: "str-const"; readonly value: string }
  | { readonly field: string; readonly kind: "str-append"; readonly value: string }
  | { readonly field: string; readonly kind: "str-prepend"; readonly value: string }
  | { readonly field: string; readonly kind: "str-trim" }
  | { readonly field: string; readonly kind: "bool-const"; readonly value: boolean }
  | { readonly field: string; readonly kind: "bool-not" }

const FRESH_ARRAY_METHODS = new Set(["map", "filter", "slice", "concat", "flat", "flatMap", "toSorted", "toReversed", "toSpliced", "with"])
const FRESH_GLOBAL_FNS = new Set(["structuredClone"])
const FRESH_NEW_CTORS = new Set(["Map", "Set", "Date", "RegExp", "Array", "Object", "WeakMap", "WeakSet", "URL", "URLSearchParams", "Headers", "FormData"])
const GLOBAL_RECEIVERS = new Set(["globalThis", "window", "self"])
const OBJECT_FRESH_METHODS = new Set(["fromEntries", "keys", "values", "entries"])
const ARRAY_FRESH_METHODS = new Set(["from", "of"])

/** Check whether an expression creates a fresh allocation directly or via a tracked helper/variable. */
export const isFresh = (ts: TsMod, expr: TsExpr, memos: ReadonlySet<string>, freshHelpers?: ReadonlySet<string>, varAllocs?: ReadonlyMap<string, string>): boolean => {
  const e = unwrapExpr(ts, expr)
  if (ts.isIdentifier(e)) return !memos.has(e.text) && varAllocs !== undefined && varAllocs.has(e.text)
  if (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return true
  if (ts.isNewExpression(e)) return ts.isIdentifier(e.expression) && FRESH_NEW_CTORS.has(e.expression.text)
  if (ts.isCallExpression(e)) {
    if (ts.isIdentifier(e.expression)) {
      if (FRESH_GLOBAL_FNS.has(e.expression.text)) return true
      if (freshHelpers !== undefined && freshHelpers.has(e.expression.text)) return true
    }
    if (ts.isPropertyAccessExpression(e.expression)) {
      const method = e.expression.name.text
      const recv = ts.isIdentifier(e.expression.expression) ? e.expression.expression.text : undefined
      if (recv === "JSON" && method === "parse") return true
      if (recv !== undefined && GLOBAL_RECEIVERS.has(recv) && FRESH_GLOBAL_FNS.has(method)) return true
      if (recv === "Object" && OBJECT_FRESH_METHODS.has(method)) return true
      if (recv === "Object" && method === "assign") {
        const target = e.arguments[0]
        return target !== undefined && isFresh(ts, target, memos, freshHelpers, varAllocs)
      }
      if (recv === "Array" && ARRAY_FRESH_METHODS.has(method)) return true
      if (FRESH_ARRAY_METHODS.has(method)) return true
    }
  }
  return false
}

const collectReturnExprs = (ts: TsMod, body: import("typescript").ConciseBody): TsExpr[] => {
  if (!ts.isBlock(body)) return [body]
  const out: TsExpr[] = []
  const visit = (n: TsNode): void => {
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) return
    if (ts.isReturnStatement(n) && n.expression !== undefined) out.push(n.expression)
    ts.forEachChild(n, visit)
  }
  visit(body)
  return out
}

const isFreshInBody = (ts: TsMod, body: import("typescript").ConciseBody, freshHelpers: ReadonlySet<string>): boolean => {
  const localFresh = new Set<string>()
  const scanLocals = (n: TsNode): void => {
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) return
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      if (isFresh(ts, n.initializer, new Set(), freshHelpers, undefined)) localFresh.add(n.name.text)
      else {
        const u = unwrapExpr(ts, n.initializer)
        if (ts.isIdentifier(u) && localFresh.has(u.text)) localFresh.add(n.name.text)
      }
    }
    ts.forEachChild(n, scanLocals)
  }
  if (ts.isBlock(body)) scanLocals(body)
  for (const ret of collectReturnExprs(ts, body)) {
    const u = unwrapExpr(ts, ret)
    if (isFresh(ts, u, new Set(), freshHelpers, undefined)) return true
    if (ts.isIdentifier(u) && localFresh.has(u.text)) return true
  }
  return false
}

type FnEntry = { readonly name: string; readonly body: import("typescript").ConciseBody }

const collectFnEntries = (ts: TsMod, root: TsNode, shallowOnly: boolean): FnEntry[] => {
  const out: FnEntry[] = []
  const record = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body) out.push({ name: n.name.text, body: n.body })
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) {
      const init = unwrapExpr(ts, n.initializer)
      if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) out.push({ name: n.name.text, body: init.body })
    }
  }
  if (shallowOnly && ts.isSourceFile(root)) {
    for (const st of root.statements) {
      if (ts.isFunctionDeclaration(st)) record(st)
      else if (ts.isVariableStatement(st)) for (const d of st.declarationList.declarations) record(d)
    }
  } else {
    const visit = (n: TsNode): void => {
      if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return
      record(n)
      if (!shallowOnly || (!ts.isArrowFunction(n) && !ts.isFunctionExpression(n) && !ts.isFunctionDeclaration(n))) ts.forEachChild(n, visit)
    }
    visit(root)
  }
  return out
}

/** Collect 0-to-2 hop helper functions that return fresh object/array/closure allocations. */
export const collectFreshHelpers = (ts: TsMod, roots: readonly TsNode[], seed?: ReadonlySet<string>, shallowOnly = true): Set<string> => {
  const entries = roots.flatMap((r) => collectFnEntries(ts, r, shallowOnly))
  const fresh = new Set<string>(seed)
  for (let hop = 0; hop < 3; hop += 1) {
    let added = false
    for (const entry of entries) {
      if (fresh.has(entry.name)) continue
      if (isFreshInBody(ts, entry.body, fresh)) {
        fresh.add(entry.name)
        added = true
      }
    }
    if (!added) break
  }
  return fresh
}

export const isBailout = (ts: TsMod, arg: TsExpr | undefined, sf: TsSf): boolean => {
  const e = arg ? unwrapExpr(ts, arg) : undefined
  if (!e || !ts.isArrowFunction(e) || !e.parameters[0]) return false
  const [p, t] = [e.parameters[0].name.getText(sf), e.body.getText(sf)]
  return (t.includes("?") && new RegExp(`:\\s*${p}\\b`).test(t)) || new RegExp(`return\\s+${p}\\b`).test(t)
}

const isPathExpr = (ts: TsMod, expr: TsExpr): boolean => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return true
  if (ts.isPropertyAccessExpression(u)) return isPathExpr(ts, u.expression)
  return false
}

const parseLiteral = (ts: TsMod, expr: TsExpr): LiteralVal | undefined => {
  const u = unwrapExpr(ts, expr)
  if (u.kind === ts.SyntaxKind.TrueKeyword) return { kind: "bool", value: true }
  if (u.kind === ts.SyntaxKind.FalseKeyword) return { kind: "bool", value: false }
  if (ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u)) return { kind: "str", value: u.text }
  if (ts.isNumericLiteral(u)) {
    const n = Number(u.text)
    return Number.isInteger(n) ? { kind: "int", value: n } : undefined
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.MinusToken) {
    const inner = unwrapExpr(ts, u.operand)
    if (ts.isNumericLiteral(inner)) {
      const n = Number(inner.text)
      return Number.isInteger(n) ? { kind: "int", value: -n } : undefined
    }
  }
  return undefined
}

const isTrimCall = (ts: TsMod, expr: TsExpr): TsExpr | undefined => {
  const u = unwrapExpr(ts, expr)
  if (!ts.isCallExpression(u) || u.arguments.length !== 0 || !ts.isPropertyAccessExpression(u.expression)) return undefined
  return u.expression.name.text === "trim" ? u.expression.expression : undefined
}

const parseGuardTarget = (ts: TsMod, sf: TsSf, expr: TsExpr): { readonly lhs: string; readonly transform?: GuardTransform } | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isPropertyAccessExpression(u) && u.name.text === "length") {
    const trimmed = isTrimCall(ts, u.expression)
    if (trimmed !== undefined && isPathExpr(ts, trimmed)) return { lhs: fastNodeText(ts, sf, unwrapExpr(ts, trimmed)).trim(), transform: "trimLen" }
    if (isPathExpr(ts, u.expression)) return { lhs: fastNodeText(ts, sf, unwrapExpr(ts, u.expression)).trim(), transform: "len" }
    return undefined
  }
  const trimmed = isTrimCall(ts, u)
  if (trimmed !== undefined && isPathExpr(ts, trimmed)) return { lhs: fastNodeText(ts, sf, unwrapExpr(ts, trimmed)).trim(), transform: "trim" }
  if (isPathExpr(ts, u)) return { lhs: fastNodeText(ts, sf, u).trim() }
  return undefined
}

const flipOp = (op: Op): Op => (op === "<" ? ">" : op === "<=" ? ">=" : op === ">" ? "<" : op === ">=" ? "<=" : op)

export const parseGuards = (ts: TsMod, sf: TsSf, cond: TsExpr): readonly [readonly Guard[], string] => {
  const guards: Guard[] = []
  const visit = (e: TsExpr): void => {
    const u = unwrapExpr(ts, e)
    if (ts.isBinaryExpression(u) && u.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      visit(u.left)
      visit(u.right)
      return
    }
    if (ts.isBinaryExpression(u)) {
      const rawOp = u.operatorToken.getText(sf).replace("===", "==").replace("!==", "!=")
      if (rawOp !== "==" && rawOp !== "!=" && rawOp !== "<" && rawOp !== "<=" && rawOp !== ">" && rawOp !== ">=") return
      const rLit = parseLiteral(ts, u.right)
      const lTarget = rLit !== undefined ? parseGuardTarget(ts, sf, u.left) : undefined
      if (rLit !== undefined && lTarget !== undefined) {
        guards.push({ lhs: lTarget.lhs, op: rawOp, rhs: rLit, ...(lTarget.transform ? { transform: lTarget.transform } : {}) })
        return
      }
      const lLit = parseLiteral(ts, u.left)
      const rTarget = lLit !== undefined ? parseGuardTarget(ts, sf, u.right) : undefined
      if (lLit !== undefined && rTarget !== undefined) {
        guards.push({ lhs: rTarget.lhs, op: flipOp(rawOp), rhs: lLit, ...(rTarget.transform ? { transform: rTarget.transform } : {}) })
        return
      }
      return
    }
    let cur = u
    let negated = false
    while (ts.isPrefixUnaryExpression(cur) && cur.operator === ts.SyntaxKind.ExclamationToken) {
      negated = !negated
      cur = unwrapExpr(ts, cur.operand)
    }
    const target = parseGuardTarget(ts, sf, cur)
    if (target !== undefined) guards.push({ lhs: target.lhs, op: negated ? "falsy" : "truthy", ...(target.transform ? { transform: target.transform } : {}) })
  }
  visit(cond)
  return [guards, cond.getText(sf).trim()]
}

const exprMatchesField = (ts: TsMod, expr: TsExpr, fieldKey: string | undefined): boolean => {
  const u = unwrapExpr(ts, expr)
  if (fieldKey === undefined) return ts.isIdentifier(u) || ts.isPropertyAccessExpression(u)
  if (ts.isIdentifier(u)) return u.text === fieldKey
  if (ts.isPropertyAccessExpression(u)) return u.name.text === fieldKey
  return false
}

const parseSingleUpdate = (ts: TsMod, expr: TsExpr, fullField: string, fieldKey: string | undefined): StateUpd | undefined => {
  const u = unwrapExpr(ts, expr)
  const lit = parseLiteral(ts, u)
  if (lit !== undefined) {
    if (lit.kind === "int") return { field: fullField, kind: "int-const", value: lit.value }
    if (lit.kind === "str") return { field: fullField, kind: "str-const", value: lit.value }
    return { field: fullField, kind: "bool-const", value: lit.value }
  }
  if (ts.isPrefixUnaryExpression(u) && u.operator === ts.SyntaxKind.ExclamationToken && exprMatchesField(ts, u.operand, fieldKey)) {
    return { field: fullField, kind: "bool-not" }
  }
  const trimmed = isTrimCall(ts, u)
  if (trimmed !== undefined && exprMatchesField(ts, trimmed, fieldKey)) return { field: fullField, kind: "str-trim" }
  if (ts.isTemplateExpression(u) && u.templateSpans.length === 1) {
    const span = u.templateSpans[0]!
    if (exprMatchesField(ts, span.expression, fieldKey)) {
      if (u.head.text === "") return { field: fullField, kind: "str-append", value: span.literal.text }
      if (span.literal.text === "") return { field: fullField, kind: "str-prepend", value: u.head.text }
    }
  }
  if (ts.isBinaryExpression(u)) {
    const rLit = parseLiteral(ts, u.right)
    const lLit = parseLiteral(ts, u.left)
    if (u.operatorToken.kind === ts.SyntaxKind.PlusToken || u.operatorToken.kind === ts.SyntaxKind.MinusToken) {
      if (rLit?.kind === "int" && exprMatchesField(ts, u.left, fieldKey)) {
        return { field: fullField, kind: "int-delta", value: u.operatorToken.kind === ts.SyntaxKind.PlusToken ? rLit.value : -rLit.value }
      }
      if (u.operatorToken.kind === ts.SyntaxKind.PlusToken) {
        if (rLit?.kind === "str" && exprMatchesField(ts, u.left, fieldKey)) return { field: fullField, kind: "str-append", value: rLit.value }
        if (lLit?.kind === "str" && exprMatchesField(ts, u.right, fieldKey)) return { field: fullField, kind: "str-prepend", value: lLit.value }
      }
    }
  }
  return undefined
}

/** Extract numeric, string, or boolean updates from a state/callback update argument (including fresh object spreads). */
export const parseStateUpdates = (ts: TsMod, arg: TsExpr | undefined, sf: TsSf, hint: string, varExprs?: ReadonlyMap<string, TsExpr>): readonly StateUpd[] => {
  if (!arg) return []
  let e = unwrapExpr(ts, arg)
  if (ts.isIdentifier(e) && varExprs?.has(e.text)) e = unwrapExpr(ts, varExprs.get(e.text)!)
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) {
    if (!ts.isBlock(e.body)) e = unwrapExpr(ts, e.body)
  }
  if (ts.isObjectLiteralExpression(e)) {
    const out: StateUpd[] = []
    for (const p of e.properties) {
      if (!ts.isPropertyAssignment(p)) continue
      const k = p.name.getText(sf)
      const upd = parseSingleUpdate(ts, p.initializer, `${hint}.${k}`, k)
      if (upd !== undefined) out.push(upd)
    }
    return out
  }
  const single = parseSingleUpdate(ts, e, hint, undefined)
  return single !== undefined ? [single] : []
}

export const extractFn = (ts: TsMod, init: TsExpr) => {
  if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) return init
  const a0 = ts.isCallExpression(init) ? init.arguments[0] : undefined
  return a0 && (ts.isArrowFunction(a0) || ts.isFunctionExpression(a0)) ? a0 : undefined
}

export const isStoreCall = (ts: TsMod, n: TsNode): boolean =>
  ts.isVariableDeclaration(n) &&
  ts.isIdentifier(n.name) &&
  n.initializer !== undefined &&
  ts.isCallExpression(n.initializer) &&
  (fastCalleeName(ts, n.initializer.expression).startsWith("create") || /^use[A-Z]\w*Store$/.test(n.name.text))
