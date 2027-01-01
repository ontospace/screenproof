// Intraprocedural projection of unescaped array stores. This is a separate
// forward interpretation: branches join length intervals, an alias/escape
// kills the private heap, and arbitrary effects kill borrowed presence facts.
// It does not need to enumerate any of the caller's paths or execute its I/O.
import type { ElementAccessExpression, Expression, Identifier, Statement, Symbol as Binding } from "typescript"
import { unwrapExpr, type TsNode, type TsSourceFile } from "../ast-utils"
import { hasIndex } from "./float-array"
import { readElement, writeIndex } from "./float-collections"
import { membership } from "./float-membership"
import { emptyFlow, num, truthOf, type FloatModel, type Obligation } from "./float-model"
import { all, any, literal, not, term, TRUE, validLength, type Term } from "./float-terms"

interface Extent {
  readonly min: number
  readonly max: number
}
interface Region {
  // Must-unique allocations only. Keeping just one branch here is unsound.
  readonly local: Map<Binding, Extent>
  readonly guards: Map<Binding, readonly number[]>
}
const copy = (s: Region): Region => ({ local: new Map(s.local), guards: new Map(s.guards) })
const merge = (s: Region, t: Region) => {
  for (const [key, a] of s.local) {
    const b = t.local.get(key)
    if (!b) s.local.delete(key)
    else s.local.set(key, { min: Math.min(a.min, b.min), max: Math.max(a.max, b.max) })
  }
  for (const [key, a] of s.guards)
    s.guards.set(
      key,
      a.filter((n) => t.guards.get(key)?.includes(n))
    )
}

const lengthTerm = (m: FloatModel, size: Extent, facts: Term[]) => {
  if (size.min === size.max) return literal(size.min)
  const n = m.fresh("incoming array length", "Float64", true)
  facts.push(validLength(n), term("ge", n, literal(size.min)), term("le", n, literal(size.max)))
  return n
}

// Use the same heap transformer and indexed reads as full symbolic execution.
// The old element store is unconstrained. An arbitrary probe must not find
// a property between the old end and the slot that was just inserted.
const store = (m: FloatModel, node: ElementAccessExpression, size: Extent, key: number | "end"): Obligation | undefined => {
  const state = emptyFlow()
  state.concrete = false
  const before = lengthTerm(m, size, state.facts)
  const index = key === "end" ? before : literal(key)
  const ref = m.allocate(state, "array", node.expression.getText(), { length: before, dense: literal(false), epoch: 1 })
  if (ref.kind !== "ref") return
  const array = state.heap.edit(ref.id)
  if (writeIndex(m, state, array, index, m.unknown("stored value")) !== TRUE || !array.length) return
  const expected = key === "end" ? term("plus", before, literal(1)) : term("max", before, literal(key + 1))
  const probe = m.fresh("intervening property", "Float64", true)
  state.facts.push(validLength(probe))
  const filledGap = all([term("ge", probe, before), term("lt", probe, index), hasIndex(m, state, ref, probe)])
  const bad = any([not(term("eq", array.length, expected)), not(hasIndex(m, state, ref, index)), filledGap])
  return {
    node,
    code: "ts/bounds-out-of-range",
    state,
    bad,
    property: "At the store " + node.getText() + ", the written index is present, the new length is max(old length, index + 1), and intervening holes remain absent.",
    message: "Could not establish indexed store semantics.",
    remediation: "Check the array's length and aliases before this write.",
  }
}

const guardedRead = (m: FloatModel, node: ElementAccessExpression, keys: readonly number[], index: number): Obligation | undefined => {
  const state = emptyFlow()
  state.concrete = false
  const length = m.fresh("array length on entry to the guard", "Float64", true)
  state.facts.push(validLength(length))
  const ref = m.allocate(state, "array", node.expression.getText(), { length, dense: literal(false), epoch: 1 })
  for (const key of keys) {
    const paths = membership(m, state, num(literal(key)), ref)
    if (paths.length !== 1 || paths[0]!.thrown || paths[0]!.state !== state) return
    state.facts.push(truthOf(paths[0]!.value))
  }
  const start = m.obligations.length
  readElement(m, state, node, ref, num(literal(index)))
  const [obligation] = m.obligations.splice(start)
  if (!obligation?.bad) return
  return { ...obligation, property: "After HasProperty succeeds on the same array version, " + obligation.property }
}

export const projectArrayOperations = (m: FloatModel, sf: TsSourceFile): Map<TsNode, Obligation> => {
  const plans = new Map<TsNode, Obligation>()
  if (m.opts.enabledRuleIds && !m.opts.enabledRuleIds.has("ts/bounds-out-of-range")) return plans
  const { ts, prog } = m
  const roots: (readonly Statement[])[] = []
  const candidates = new Set<Binding>()
  const captured = new Set<Binding>()
  const owners = new Map<Binding, TsNode>()
  const uses: [Binding, TsNode][] = []
  const sym = (id: Identifier) => (ts.isShorthandPropertyAssignment(id.parent) ? prog.checker.getShorthandAssignmentValueSymbol(id.parent) : prog.symbolOf(id))
  let dynamic = false
  const scan = (n: TsNode, owner: TsNode): void => {
    if (ts.isTypeNode(n) || dynamic) return
    if ((ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "eval") || ts.isWithStatement(n)) {
      dynamic = true
      return
    }
    if (ts.isFunctionLike(n)) {
      owner = n
      if ("body" in n && n.body && ts.isBlock(n.body)) roots.push(n.body.statements)
    }
    if (
      ts.isVariableDeclaration(n) &&
      ts.isIdentifier(n.name) &&
      n.initializer &&
      ts.isArrayLiteralExpression(unwrapExpr(ts, n.initializer)) &&
      ts.isVariableDeclarationList(n.parent) &&
      (n.parent.flags & ts.NodeFlags.Const) !== 0
    ) {
      const k = sym(n.name)
      if (k && k.declarations?.length === 1) {
        candidates.add(k)
        owners.set(k, owner)
      }
    }
    if (ts.isIdentifier(n)) {
      const k = sym(n)
      if (k) uses.push([k, owner])
    }
    ts.forEachChild(n, (c) => scan(c, owner))
  }
  scan(sf, sf)
  if (dynamic || !candidates.size) return plans
  for (const [key, owner] of uses) if (owners.has(key) && owners.get(key) !== owner) captured.add(key)
  const forget = (n: TsNode, s: Region) => {
    s.guards.clear()
    if (!s.local.size) return
    const visit = (child: TsNode): void => {
      if (ts.isTypeNode(child)) return
      if (ts.isIdentifier(child)) {
        const k = sym(child)
        if (k) s.local.delete(k)
      }
      ts.forEachChild(child, visit)
    }
    visit(n)
  }
  const variable = (expr: Expression) => {
    const n = unwrapExpr(ts, expr)
    return ts.isIdentifier(n) ? sym(n) : undefined
  }
  const index = (expr: Expression) => {
    const n = unwrapExpr(ts, expr)
    if (!ts.isNumericLiteral(n) && !(ts.isStringLiteral(n) && /^(?:0|[1-9]\d*)$/.test(n.text))) return
    const i = Number(n.text)
    return Number.isInteger(i) && i >= 0 && i < 0xffff_ffff ? i : undefined
  }
  const record = (node: TsNode, op: Obligation | undefined) => {
    if (op) plans.set(node, op)
  }
  const execute = (n: Statement, s: Region): void => {
    if (ts.isBlock(n)) {
      for (const sub of n.statements) execute(sub, s)
      return
    }
    if (ts.isVariableStatement(n)) {
      for (const d of n.declarationList.declarations) {
        if (!d.initializer || !ts.isIdentifier(d.name)) {
          forget(d, s)
          continue
        }
        forget(d.initializer, s)
        const k = sym(d.name)
        const array = unwrapExpr(ts, d.initializer)
        if (!k || !candidates.has(k) || captured.has(k) || !ts.isArrayLiteralExpression(array) || array.elements.some(ts.isSpreadElement)) continue
        const count = array.elements.length
        s.local.set(k, { min: count, max: count })
      }
      return
    }
    if (ts.isIfStatement(n)) {
      const guard = unwrapExpr(ts, n.expression)
      const base = ts.isBinaryExpression(guard) && guard.operatorToken.kind === ts.SyntaxKind.InKeyword ? guard : undefined
      const key = base && index(base.left)
      const id = base && variable(base.right)
      const type = id && base && prog.checker.getTypeAtLocation(unwrapExpr(ts, base.right))
      const known = type && (prog.checker.isArrayType(type) || prog.checker.isTupleType(type))
      if (!known || key === undefined) forget(guard, s)
      const other = copy(s)
      if (known && id && key !== undefined) s.guards.set(id, [...(s.guards.get(id) ?? []), key])
      execute(n.thenStatement, s)
      if (n.elseStatement) execute(n.elseStatement, other)
      merge(s, other)
      return
    }
    const assignment = ts.isExpressionStatement(n) ? unwrapExpr(ts, n.expression) : undefined
    if (assignment && ts.isBinaryExpression(assignment) && assignment.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      const dst = unwrapExpr(ts, assignment.left)
      if (ts.isElementAccessExpression(dst)) {
        const id = variable(dst.expression)
        const size = id && s.local.get(id)
        const arg = unwrapExpr(ts, dst.argumentExpression)
        const offset = index(arg) ?? (ts.isPropertyAccessExpression(arg) && arg.name.text === "length" && variable(arg.expression) === id ? "end" : undefined)
        if (id && size && offset !== undefined) {
          const src = unwrapExpr(ts, assignment.right)
          if (ts.isElementAccessExpression(src)) {
            const ref = variable(src.expression)
            const keys = ref && s.guards.get(ref)
            const i = index(src.argumentExpression)
            if (keys?.length && i !== undefined) record(src, guardedRead(m, src, keys, i))
          }
          forget(src, s)
          if (!s.local.has(id)) return
          if (offset === "end" && size.max === 0xffff_ffff) {
            s.local.delete(id)
            return
          }
          record(dst, store(m, dst, size, offset))
          const grow = (n: number) => (offset === "end" ? n + 1 : Math.max(n, offset + 1))
          s.local.set(id, { min: grow(size.min), max: grow(size.max) })
          return
        }
      }
    }
    forget(n, s)
  }
  for (const statements of roots) {
    if (m.opts.signal?.aborted) break
    const s: Region = { local: new Map(), guards: new Map() }
    for (const stmt of statements) execute(stmt, s)
  }
  return plans
}
