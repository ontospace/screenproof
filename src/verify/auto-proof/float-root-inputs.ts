import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import { parameterValues } from "./float-arguments"
import { parameters } from "./float-functions"
import { primitiveChoices } from "./float-domains"
import { liveBuiltin } from "./float-primitives"
import { cloneFlow, symbolCell, value, type FloatModel, type FlowState, type Fn, type Value } from "./float-model"
import { constOf } from "./float-terms"
import { symbolReceiver } from "./float-symbols"
import { constantTable } from "./float-constant-table"

export const rootArguments = (m: FloatModel, fn: Fn, entry: FlowState, head: readonly Value[] = []): { state: FlowState; args: Value[] }[] => {
  let entries: { state: FlowState; args: Value[] }[] = [{ state: entry, args: [] }]
  const alternatives: { index: number; label: string; choices: NonNullable<ReturnType<typeof primitiveChoices>> }[] = []
  for (const [i, p] of parameters(m.ts, fn).entries()) {
    if (i < head.length && !p.dotDotDotToken) {
      for (const row of entries) row.args.push(head[i]!)
      continue
    }
    const t = m.prog.checker.getTypeAtLocation(p)
    const own = m.ts.isClassLike(fn.parent) ? (fn.parent.name?.text ?? "class") : undefined
    const method = m.ts.isConstructorDeclaration(fn) ? "constructor" : (fn.name?.getText() ?? "method")
    const label = own === undefined ? p.name.getText() : `${own}.${method}.${p.name.getText()}`
    const choices = !p.dotDotDotToken && primitiveChoices(m, t, !!p.initializer || !!p.questionToken)
    if (choices) alternatives.push({ index: i, label, choices })
    entries = entries.flatMap(({ state, args }) => {
      const distinct = cloneFlow(state)
      let next = m.fromAnnotation(distinct, t, p.type, label, true, p.questionToken !== undefined)
      if (p.initializer !== undefined && constOf(next.undef) === false) {
        next = value(next, next.nil, m.fresh(`${label} was omitted or undefined`, "Bool", true))
      }
      if (p.dotDotDotToken && i < head.length) {
        const packed = parameterValues(m, distinct, fn, [...args, ...head.slice(i)], next)
        if (packed) return [{ state: distinct, args: packed }]
        distinct.gaps.add("bound rest argument is not an array")
      }
      const out = [{ state: distinct, args: [...args, next] }]
      if (next.kind !== "ref" || constOf(next.nil) === true) return out
      const newObject = distinct.heap.get(next.id)!
      const ids = new Set<number>()
      for (const prev of args) {
        if (prev.kind !== "ref" || ids.has(prev.id)) continue
        const source = state.heap.get(prev.id)
        if (source === undefined || (source.kind !== newObject.kind && source.kind !== "record" && newObject.kind !== "record")) continue
        // A structural record parameter can refer to the same object as an
        // array or map parameter. Use the collection's store in that partition.
        if (source.kind === "array" && newObject.kind === "array" && source.typedArrayKind !== newObject.typedArrayKind) continue
        ids.add(prev.id)
        const givenCollection = source.kind === "record" && newObject.kind !== "record"
        const aliased = cloneFlow(givenCollection ? distinct : state)
        const shared = givenCollection ? next.id : prev.id
        const stored = aliased.heap.get(shared)!
        const extra = givenCollection ? source : newObject
        const additionalTypes = [...(stored.additionalTypes ?? []), ...(extra.type ? [extra.type] : []), ...(extra.additionalTypes ?? [])]
        if (additionalTypes.length) aliased.heap.set(shared, { ...stored, additionalTypes })
        // A nullable reference may alias a present argument. Include this path
        // alongside the independent/null cases; both bindings refer to the same object.
        aliased.facts.push(...[prev.nil, prev.undef].filter((x) => constOf(x) !== false).map((x) => ({ kind: "op", sort: "Bool", op: "not", args: [x] }) as const))
        aliased.notes.push(`${label} === ${source.label}`)
        const previous = args.map((a) => (a.kind === "ref" && a.id === prev.id ? value({ kind: "ref", id: shared }, a.nil, a.undef) : a))
        out.push({ state: aliased, args: [...previous, value({ kind: "ref", id: shared })] })
      }
      return out
    })
    if (entries.length > 16) {
      entries = entries.slice(0, 16)
      for (const { state } of entries) state.gaps.add("argument may-alias partition budget exhausted")
      break
    }
  }
  // Preserve all legal aliasings first. If a further primitive split
  // does not fit, retain the original conservative union abstraction.
  for (const { index, label, choices } of alternatives) {
    if (entries.length * choices.count > m.pathLimit) continue
    entries = entries.flatMap(({ state, args }) => choices.split(state, label).map(({ state: next, item }) => ({ state: next, args: args.with(index, item) })))
  }
  return entries
}

export const externallyMutableBindings = (m: FloatModel, functions: readonly Fn[], snapshot: FlowState): Set<number> => {
  const { ts } = m
  const out = new Set<number>()
  const reads = new Map<number, boolean>()
  const refOf = (expr: TsExpression, seen = new Set<TsNode>()): number | undefined => {
    const n = unwrapExpr(ts, expr)
    if (seen.has(n) || !ts.isIdentifier(n)) return undefined
    seen.add(n)
    const id = symbolCell(m, n)
    const v = id !== undefined ? snapshot.cells.get(id) : undefined
    if (v?.kind === "ref") return v.id
    const decl = m.prog.symbolOf(n)?.valueDeclaration
    return decl !== undefined && ts.isVariableDeclaration(decl) && decl.initializer !== undefined ? refOf(decl.initializer, seen) : undefined
  }
  const note = (e: TsExpression): void => {
    const id = refOf(e)
    if (id !== undefined && snapshot.heap.get(id)?.frozen !== true) out.add(id)
  }
  const visit = (n: TsNode): void => {
    if (ts.isCallExpression(n) || ts.isNewExpression(n)) {
      const callee = unwrapExpr(ts, n.expression)
      const isConsole = ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) && callee.expression.text === "console"
      const readKeys =
        ts.isPropertyAccessExpression(callee) &&
        ((liveBuiltin(m, callee.expression, "Object") && ["keys", "getOwnPropertyNames", "getOwnPropertySymbols"].includes(callee.name.text)) ||
          (liveBuiltin(m, callee.expression, "Reflect") && callee.name.text === "ownKeys"))
      if (!isConsole && !readKeys) {
        for (const arg of n.arguments ?? []) {
          const id = refOf(arg)
          if (id === undefined || snapshot.heap.get(id)?.frozen) continue
          const stable = reads.get(id) ?? constantTable(m, snapshot, arg, id)
          reads.set(id, stable)
          if (!stable) out.add(id)
        }
        if (ts.isPropertyAccessExpression(callee) && !/^(?:slice|at|indexOf|lastIndexOf|has|get|join|includes|keys|values|entries)$/.test(callee.name.text)) {
          const id = refOf(callee.expression)
          const method = id !== undefined && symbolReceiver(snapshot, id) ? snapshot.heap.get(id)?.fields.get(callee.name.text) : undefined
          if (!(method?.kind === "known-object" && method.symbolMethod)) note(callee.expression)
        }
      }
    } else if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
      const lhs = unwrapExpr(ts, n.left)
      if (ts.isElementAccessExpression(lhs) || ts.isPropertyAccessExpression(lhs)) note(lhs.expression)
    } else if (ts.isReturnStatement(n) && n.expression !== undefined) note(n.expression)
    ts.forEachChild(n, visit)
  }
  for (const fn of functions) if (fn.body !== undefined) visit(fn.body)
  return out
}
