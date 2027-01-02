import { projectFolds } from "./float-fold-obligations"
// Intraprocedural projection of unescaped array stores. This is a separate
// forward interpretation: branches join length intervals, an alias/escape
// kills the private heap, and arbitrary effects kill borrowed presence facts.
// It does not need to enumerate any of the caller's paths or execute its I/O.
import { forEachChildAsync } from "../../lang/ts/async"
import type { ElementAccessExpression, Expression, Identifier, Statement, Symbol as Binding } from "../../lang/ts"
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
const store = async (m: FloatModel, node: ElementAccessExpression, size: Extent, key: number | "end"): Promise<Obligation | undefined> => {
  const state = emptyFlow()
  state.concrete = false
  const before = lengthTerm(m, size, state.facts)
  const index = key === "end" ? before : literal(key)
  const ref = m.allocate(state, "array", node.expression.getText(), { length: before, dense: literal(false), epoch: 1 })
  if (ref.kind !== "ref") return
  const array = state.heap.edit(ref.id)
  if ((await writeIndex(m, state, array, index, m.unknown("stored value"))) !== TRUE || !array.length) return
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

const guardedRead = async (m: FloatModel, node: ElementAccessExpression, keys: readonly number[], index: number): Promise<Obligation | undefined> => {
  const state = emptyFlow()
  state.concrete = false
  const length = m.fresh("array length on entry to the guard", "Float64", true)
  state.facts.push(validLength(length))
  const ref = m.allocate(state, "array", node.expression.getText(), { length, dense: literal(false), epoch: 1 })
  for (const key of keys) {
    const paths = await membership(m, state, num(literal(key)), ref)
    if (paths.length !== 1 || paths[0]!.thrown || paths[0]!.state !== state) return
    state.facts.push(truthOf(paths[0]!.value))
  }
  const start = m.obligations.length
  await readElement(m, state, node, ref, num(literal(index)))
  const [obligation] = m.obligations.splice(start)
  if (!obligation?.bad) return
  return { ...obligation, property: "After HasProperty succeeds on the same array version, " + obligation.property }
}

export const projectArrayOperations = async (m: FloatModel, sf: TsSourceFile): Promise<Map<TsNode, Obligation>> => {
  const plans = await projectFolds(m, sf)
  if (m.opts.enabledRuleIds && !m.opts.enabledRuleIds.has("ts/bounds-out-of-range")) return plans
  const { ts, prog } = m
  const roots: (readonly Statement[])[] = []
  const candidates = new Set<Binding>()
  const captured = new Set<Binding>()
  const owners = new Map<Binding, TsNode>()
  const uses: [Binding, TsNode][] = []
  const sym = async (id: Identifier) => (ts.isShorthandPropertyAssignment(id.parent) ? await prog.checker.getShorthandAssignmentValueSymbol(id.parent) : await prog.symbolOf(id))
  let dynamic = false
  const scan = async (n: TsNode, owner: TsNode): Promise<void> => {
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
      const k = await sym(n.name)
      if (k && k.declarations?.length === 1) {
        candidates.add(k)
        owners.set(k, owner)
      }
    }
    if (ts.isIdentifier(n)) {
      const k = await sym(n)
      if (k) uses.push([k, owner])
    }
    await forEachChildAsync(n, async (c) => await scan(c, owner))
  }
  await scan(sf, sf)
  if (dynamic || !candidates.size) return plans
  for (const [key, owner] of uses) if (owners.has(key) && owners.get(key) !== owner) captured.add(key)
  const forget = async (n: TsNode, s: Region) => {
    s.guards.clear()
    if (!s.local.size) return
    const visit = async (child: TsNode): Promise<void> => {
      if (ts.isTypeNode(child)) return
      if (ts.isIdentifier(child)) {
        const k = await sym(child)
        if (k) s.local.delete(k)
      }
      await forEachChildAsync(child, visit)
    }
    await visit(n)
  }
  const variable = async (expr: Expression) => {
    const n = unwrapExpr(ts, expr)
    return ts.isIdentifier(n) ? await sym(n) : undefined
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
  const execute = async (n: Statement, s: Region): Promise<void> => {
    if (ts.isBlock(n)) {
      for (const sub of n.statements) await execute(sub, s)
      return
    }
    if (ts.isVariableStatement(n)) {
      for (const d of n.declarationList.declarations) {
        if (!d.initializer || !ts.isIdentifier(d.name)) {
          await forget(d, s)
          continue
        }
        await forget(d.initializer, s)
        const k = await sym(d.name)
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
      const id = base && (await variable(base.right))
      const type = id && base && (await prog.checker.getTypeAtLocation(unwrapExpr(ts, base.right)))
      const known = type && ((await prog.checker.isArrayType(type)) || (await prog.checker.isTupleType(type)))
      if (!known || key === undefined) await forget(guard, s)
      const other = copy(s)
      if (known && id && key !== undefined) s.guards.set(id, [...(s.guards.get(id) ?? []), key])
      await execute(n.thenStatement, s)
      if (n.elseStatement) await execute(n.elseStatement, other)
      merge(s, other)
      return
    }
    const assignment = ts.isExpressionStatement(n) ? unwrapExpr(ts, n.expression) : undefined
    if (assignment && ts.isBinaryExpression(assignment) && assignment.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      const dst = unwrapExpr(ts, assignment.left)
      if (ts.isElementAccessExpression(dst)) {
        const id = await variable(dst.expression)
        const size = id && s.local.get(id)
        const arg = unwrapExpr(ts, dst.argumentExpression)
        const offset = index(arg) ?? (ts.isPropertyAccessExpression(arg) && arg.name.text === "length" && (await variable(arg.expression)) === id ? "end" : undefined)
        if (id && size && offset !== undefined) {
          const src = unwrapExpr(ts, assignment.right)
          if (ts.isElementAccessExpression(src)) {
            const ref = await variable(src.expression)
            const keys = ref && s.guards.get(ref)
            const i = index(src.argumentExpression)
            if (keys?.length && i !== undefined) record(src, await guardedRead(m, src, keys, i))
          }
          await forget(src, s)
          if (!s.local.has(id)) return
          if (offset === "end" && size.max === 0xffff_ffff) {
            s.local.delete(id)
            return
          }
          record(dst, await store(m, dst, size, offset))
          const grow = (n: number) => (offset === "end" ? n + 1 : Math.max(n, offset + 1))
          s.local.set(id, { min: grow(size.min), max: grow(size.max) })
          return
        }
      }
    }
    await forget(n, s)
  }
  for (const statements of roots) {
    if (m.opts.signal?.aborted) break
    const s: Region = { local: new Map(), guards: new Map() }
    for (const stmt of statements) await execute(stmt, s)
  }
  return plans
}
