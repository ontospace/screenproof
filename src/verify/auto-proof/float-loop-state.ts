// Extract the loop-carried store and its control dependencies using binder identities.
import { forEachChildAsync } from "../../lang/ts/async"
import { hasIndex, readIndexed } from "./float-array"
import { sameRecordStore } from "./float-heap"
import { unwrapExpr, type TsExpression, type TsNode } from "../ast-utils"
import { cloneFlow, equalValues, lengthDomain, lengthsOf, symbolCell, THIS_CELL, value, type FloatModel, type FlowState, type Value } from "./float-model"
import { all, constOf, literal, term, ZERO, type Term } from "./float-terms"
import type { LoopNode } from "./float-stmt"
import { classMember, propertyKey } from "./float-classes"
import type { ClassScope } from "./float-class-scope"
import type { JsPropertyKey } from "./float-symbols"

export interface TrackedValue {
  readonly label: string
  readonly id: string
  readonly initial: Term
  readonly head: Term
  readonly field: "scalar" | "length"
  readonly typedStorage?: boolean
  readonly get: (s: FlowState) => Term | undefined
}

const nearestVariable = (m: FloatModel, n: TsExpression): import("../../lang/ts").Identifier | undefined => {
  const { ts } = m
  const u = unwrapExpr(ts, n)
  if (ts.isIdentifier(u)) return u
  if (ts.isPropertyAccessExpression(u) || ts.isElementAccessExpression(u)) return nearestVariable(m, u.expression)
  return undefined
}

export const readCells = async (m: FloatModel, n: TsNode): Promise<Set<string>> => {
  const { ts } = m
  const reads = new Set<string>()
  const visit = async (x: TsNode): Promise<void> => {
    if (ts.isFunctionLike(x)) return
    if (x.kind === ts.SyntaxKind.ThisKeyword) reads.add(THIS_CELL)
    if (ts.isIdentifier(x)) {
      const k = await symbolCell(m, x)
      if (k !== undefined) reads.add(k)
    }
    await forEachChildAsync(x, visit)
  }
  await visit(n)
  return reads
}

export const assignedCells = async (m: FloatModel, n: TsNode): Promise<Set<string>> => {
  const { ts } = m
  const writes = new Set<string>()
  const add = async (expr: TsExpression): Promise<void> => {
    const operand = unwrapExpr(ts, expr)
    if (ts.isArrayLiteralExpression(operand)) {
      for (const item of operand.elements) if (!ts.isOmittedExpression(item)) await add(ts.isSpreadElement(item) ? item.expression : item)
    } else if (ts.isObjectLiteralExpression(operand)) {
      for (const item of operand.properties) {
        if (ts.isPropertyAssignment(item)) await add(item.initializer)
        if (ts.isSpreadAssignment(item)) await add(item.expression)
        if (ts.isShorthandPropertyAssignment(item)) {
          const decl = (await m.prog.checker.getShorthandAssignmentValueSymbol(item))?.valueDeclaration
          if (decl && (ts.isVariableDeclaration(decl) || ts.isBindingElement(decl) || ts.isParameter(decl)) && ts.isIdentifier(decl.name!)) await add(decl.name!)
        }
      }
    } else if (ts.isBinaryExpression(operand) && operand.operatorToken.kind === ts.SyntaxKind.EqualsToken) await add(operand.left)
    else {
      const root = nearestVariable(m, operand)
      const key = root && (await symbolCell(m, root))
      if (key !== undefined) writes.add(key)
    }
  }
  const visit = async (x: TsNode): Promise<void> => {
    if (ts.isFunctionLike(x)) return
    const left =
      ts.isBinaryExpression(x) && x.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && x.operatorToken.kind <= ts.SyntaxKind.LastAssignment
        ? x.left
        : (ts.isPrefixUnaryExpression(x) || ts.isPostfixUnaryExpression(x)) && (x.operator === ts.SyntaxKind.PlusPlusToken || x.operator === ts.SyntaxKind.MinusMinusToken)
          ? x.operand
          : undefined
    if (left !== undefined) await add(left)
    if ((ts.isForOfStatement(x) || ts.isForInStatement(x)) && !ts.isVariableDeclarationList(x.initializer)) await add(x.initializer)
    await forEachChildAsync(x, visit)
  }
  await visit(n)
  return writes
}

interface LoopWrites {
  readonly cells: Set<string>
  readonly objects: Set<number>
  readonly recordFields: Map<number, Map<JsPropertyKey, boolean>>
  readonly control: Set<string>
  readonly mayMakeHoles: Set<number>
  readonly reasons: Set<string>
  readonly readsContents: boolean
}

export const scanWrites = async (m: FloatModel, node: LoopNode, initial: FlowState, scope?: ClassScope): Promise<LoopWrites> => {
  const { ts } = m
  const cells = new Set<string>()
  const objects = new Set<number>()
  const recordFields = new Map<number, Map<JsPropertyKey, boolean>>()
  const mayMakeHoles = new Set<number>()
  const control = new Set<string>()
  const reasons = new Set<string>()
  const depends = new Map<string, Set<string>>()
  let readsContents = false
  const ctrl = async (cond: TsNode): Promise<void> => {
    for (const k of await readCells(m, cond)) control.add(k)
    const read = (n: TsNode): void => {
      if (ts.isFunctionLike(n)) return
      if (
        ts.isElementAccessExpression(n) ||
        (ts.isPropertyAccessExpression(n) && n.name.text !== "length") ||
        (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && !/^(?:isNaN|isFinite|isSafeInteger|isInteger)$/.test(n.expression.name.text))
      ) {
        readsContents = true
      }
      ts.forEachChild(n, read)
    }
    read(cond)
  }
  const key = async (e: TsExpression): Promise<string | undefined> => {
    const r = nearestVariable(m, e)
    return r !== undefined ? await symbolCell(m, r) : undefined
  }
  let self = initial.cells.get(THIS_CELL)
  let lexical = scope
  const resolveObject = async (e: TsExpression): Promise<Value | undefined> => {
    const u = unwrapExpr(ts, e)
    if (u.kind === ts.SyntaxKind.ThisKeyword) return self
    if (ts.isPropertyAccessExpression(u)) {
      const v = await resolveObject(u.expression)
      if (v?.kind !== "ref") return
      const object = initial.heap.get(v.id)
      if (object?.classObject) return object.fields.get(await propertyKey(m, u.name, lexical))
      if (object) return await m.getField(initial, v.id, u.name.text)
    }
    const k = await key(u)
    return k !== undefined ? (lexical?.bindings.get(k) ?? initial.cells.get(k)) : undefined
  }
  const markObject = async (e: TsExpression, mayIntroduceHoles: boolean): Promise<void> => {
    const ref = await resolveObject(e)
    if (ref?.kind === "ref") {
      objects.add(ref.id)
      if (mayIntroduceHoles) mayMakeHoles.add(ref.id)
    } else
      for (const [id, o] of initial.heap)
        if (!o.archived && (!o.frozen || o.kind === "map")) {
          objects.add(id)
          if (mayIntroduceHoles) mayMakeHoles.add(id)
        }
  }
  const mutate = async (e: TsExpression, source?: TsExpression, numeric = false): Promise<void> => {
    const n = unwrapExpr(ts, e)
    if (ts.isIdentifier(n)) {
      const k = await symbolCell(m, n)
      if (k === undefined) reasons.add("unresolved loop-carried write")
      else {
        cells.add(k)
        const deps = depends.get(k) ?? new Set()
        if (source !== undefined) for (const r of await readCells(m, source)) deps.add(r)
        depends.set(k, deps)
      }
    } else if (ts.isPropertyAccessExpression(n)) {
      const ref = await resolveObject(n.expression)
      const stored = ref?.kind === "ref" ? initial.heap.get(ref.id) : undefined
      if (ref?.kind === "ref" && stored?.classObject) {
        const name = await propertyKey(m, n.name, lexical)
        if (classMember(initial, ref, name)?.kind === "accessor") {
          reasons.add("loop assigns through a class accessor")
          await markObject(n.expression, true)
          return
        }
        const fields = recordFields.get(ref.id) ?? new Map<JsPropertyKey, boolean>()
        fields.set(name, (fields.get(name) ?? true) && numeric)
        recordFields.set(ref.id, fields)
      } else await markObject(n.expression, true)
    } else if (ts.isElementAccessExpression(n)) await markObject(n.expression, true)
    else reasons.add("destructuring assignment in loop")
  }
  const inlined = new Set<TsNode>()
  const visit = async (n: TsNode): Promise<void> => {
    if (ts.isFunctionLike(n)) return
    if (ts.isIfStatement(n) || ts.isConditionalExpression(n) || ts.isSwitchStatement(n)) await ctrl(ts.isConditionalExpression(n) ? n.condition : n.expression)
    if (
      ts.isBinaryExpression(n) &&
      (n.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken ||
        n.operatorToken.kind === ts.SyntaxKind.BarBarToken ||
        n.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken)
    )
      await ctrl(n.left)
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      const id = await symbolCell(m, n.name)
      if (id !== undefined) depends.set(id, await readCells(m, n.initializer))
    }
    if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) await mutate(n.left, n.right)
    if ((ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken))
      await mutate(n.operand, undefined, true)
    if (ts.isCallExpression(n)) {
      const e = unwrapExpr(ts, n.expression)
      if (ts.isPropertyAccessExpression(e)) {
        const name = e.name.text
        const owner = await resolveObject(e.expression)
        const object = owner?.kind === "ref" ? initial.heap.get(owner.id) : undefined
        if (owner?.kind === "ref" && object?.classObject) {
          const key = await propertyKey(m, e.name, lexical)
          const method = classMember(initial, owner, key)
          const bound = object.fields.get(key)
          const fn = bound?.kind === "fn" ? bound : method?.kind === "method" ? method.method : undefined
          const overridden = object.classOpenDispatch && fn && (ts.getCombinedModifierFlags(fn.fn) & ts.ModifierFlags.Private) === 0 && !ts.isPrivateIdentifier(e.name)
          if (fn?.fn.body && !overridden && !object.classInvalidated) {
            if (!inlined.has(fn.fn)) {
              inlined.add(fn.fn)
              const oldSelf = self,
                oldLexical = lexical
              self = fn.binding?.receiver ?? owner
              lexical = fn.scope
              await visit(fn.fn.body)
              self = oldSelf
              lexical = oldLexical
              inlined.delete(fn.fn)
            } else reasons.add("loop contains recursively mutating class calls")
          } else reasons.add("loop has an unresolved class call target")
          await forEachChildAsync(n, visit)
          return
        }
        if (/^(?:push|pop|unshift|shift|splice|sort|reverse|fill|copyWithin|delete|set|add|clear)$/.test(name)) await markObject(e.expression, false)
        else if (
          !/^(?:length|at|slice|substring|indexOf|lastIndexOf|findIndex|findLastIndex|find|findLast|has|get|log|warn|debug|error|info|isNaN|isFinite|isSafeInteger|isInteger|min|max|abs|ceil|floor|trunc|sqrt|resolve)$/.test(
            name
          )
        ) {
          for (const [id, o] of initial.heap)
            if (!o.archived && o.external) {
              objects.add(id)
              mayMakeHoles.add(id)
            }
        }
      } else if (ts.isIdentifier(e)) {
        const id = await symbolCell(m, e)
        const bound = id !== undefined ? initial.cells.get(id) : undefined
        const fn = bound?.kind === "fn" ? bound.fn : await m.prog.resolveCalleeDecl(n)
        // A helper can mutate a captured collection without assigning to
        // its binding. Include transitive writes even on paths first taken
        // after the exact prefix. Resolve the closure's own lexical scope.
        if (fn?.body !== undefined && !inlined.has(fn)) {
          inlined.add(fn)
          const oldLexical = lexical
          if (bound?.kind === "fn") lexical = bound.scope
          for (const k of await assignedCells(m, fn.body)) cells.add(k)
          await visit(fn.body)
          lexical = oldLexical
          inlined.delete(fn)
        }
        for (const [ref, o] of initial.heap)
          if (!o.archived && o.external) {
            objects.add(ref)
            mayMakeHoles.add(ref)
          }
      }
    }
    if (ts.isAwaitExpression(n) || ts.isYieldExpression(n)) {
      for (const [ref, o] of initial.heap)
        if (!o.archived && o.external) {
          objects.add(ref)
          mayMakeHoles.add(ref)
        }
      reasons.add("suspension in the loop may change captured state")
    }
    await forEachChildAsync(n, visit)
  }
  const guard = ts.isForStatement(node) ? node.condition : ts.isForOfStatement(node) || ts.isForInStatement(node) ? undefined : node.expression
  if (guard !== undefined) {
    await ctrl(guard)
    await visit(guard)
  }
  if (ts.isForOfStatement(node) || ts.isForInStatement(node)) await ctrl(node.expression)
  await visit(node.statement)
  if (ts.isForStatement(node) && node.incrementor !== undefined) await visit(node.incrementor)
  for (const k of control) for (const d of depends.get(k) ?? []) control.add(d)
  return { cells, objects, recordFields, control, mayMakeHoles, reasons, readsContents }
}

const labelOf = (id: string): string => id.split(":").at(-1) ?? id

export const widenLoop = (m: FloatModel, state: FlowState, writes: LoopWrites): { state: FlowState; tracked: TrackedValue[] } => {
  const wide = cloneFlow(state)
  wide.concrete = false
  const tracked: TrackedValue[] = []
  for (const id of writes.cells) {
    const v = wide.cells.get(id)
    if (v === undefined) continue
    const label = labelOf(id)
    if (v.kind === "number" || v.kind === "bool") {
      const start = v.scalar
      const head = m.fresh(label, start.sort, false)
      wide.cells.set(id, value({ kind: v.kind, scalar: head }, v.nil, v.undef))
      tracked.push({
        id,
        label,
        initial: start,
        head,
        field: "scalar",
        get: (s) => {
          const x = s.cells.get(id)
          return x?.kind === v.kind ? x.scalar : undefined
        },
      })
    } else if (v.kind === "string") {
      const sz = m.fresh(`${label}.length`, "Float64", false)
      wide.cells.set(id, value({ kind: "string", length: sz, key: `loop:${id}` }, v.nil, v.undef))
      wide.domains.push(all([term("integer", sz), term("ge", sz, ZERO), term("le", sz, literal(Number.MAX_SAFE_INTEGER))]))
      tracked.push({
        id,
        label: `${label}.length`,
        initial: v.length,
        head: sz,
        field: "length",
        get: (s) => {
          const x = s.cells.get(id)
          return x === undefined ? undefined : lengthsOf(x, s)
        },
      })
    } else if (v.kind === "ref") {
      // A lone input cursor may occupy any node of a recursive record
      // graph. Forget its entire store, including which edges alias it.
      // An additional live reference would also require a joint partition.
      const prior = wide.heap.get(v.id)
      // Module namespace objects are distinct, frozen containers. Their
      // live exports are separate cells and still participate in aliasing.
      const shared = [...state.cells].some(([slot, val]) => slot !== id && val.kind === "ref" && !state.heap.get(val.id)?.namespace)
      if (!shared && prior?.kind === "record" && prior.input && prior.type) {
        const object = wide.heap.edit(v.id)
        object.fields.clear()
        delete object.computed
        delete object.getters
        object.epoch++
        wide.cells.set(id, value({ kind: "ref", id: v.id }, m.fresh(label + " at head is null", "Bool", false), m.fresh(label + " at head is undefined", "Bool", false)))
      } else {
        wide.cells.set(id, m.unknown(`loop-carried reference ${label}`))
        wide.gaps.add(`loop reassigns reference ${label}`)
      }
    } else {
      wide.cells.set(id, m.unknown(`loop-carried value ${label}`))
    }
  }
  for (const ref of writes.objects) {
    const prior = wide.heap.get(ref)
    if (prior === undefined || prior.archived || (prior.frozen && prior.kind !== "map")) continue
    const o = wide.heap.edit(ref)
    if (o.classObject) {
      o.classInvalidated = true
      wide.gaps.add("loop can mutate an unresolved portion of the class store")
      continue
    }
    delete o.view
    o.fields.clear()
    delete o.computed
    delete o.getters
    o.entries.clear()
    o.indexes.length = 0
    delete o.cardinality
    o.mapCleared = false
    o.epoch++
    if (o.length === undefined) continue
    const { length: initial } = o
    const label = `${o.label}.length`
    const head = m.fresh(label, "Float64", false)
    o.length = head
    // Arbitrary index/length writes can introduce holes. Known structural methods
    // preserve density when all writes to the object use those methods.
    const typedStorage = o.typedArrayKind !== undefined
    if (!typedStorage && writes.mayMakeHoles.has(ref) && constOf(o.dense) !== false) o.dense = m.fresh(`${o.label} density at loop head`, "Bool", false)
    // A typed view can be resized or detached across effects. Keep its
    // arbitrary length and require an inductive proof of any equality.
    wide.domains.push(lengthDomain(head, o.typedArrayLimit))
    tracked.push({ id: `ref:${ref}`, label, initial, head, field: "length", typedStorage, get: (s) => s.heap.get(ref)?.length })
  }
  for (const [id, fields] of writes.recordFields) {
    const object = wide.heap.get(id)
    if (!object || object.classInvalidated || object.frozen) continue
    const store = wide.heap.edit(id)
    for (const [key, numeric] of fields) {
      const before = store.fields.get(key)
      const label = `${store.label}.${typeof key === "string" && key.includes("\0") ? key.slice(key.indexOf(":") + 1) : String(key)}`
      if (typeof key === "string" && numeric && before?.kind === "number" && constOf(before.nil) === false && constOf(before.undef) === false) {
        const head = m.fresh(label, "Float64", false)
        store.fields.set(key, value({ kind: "number", scalar: head }))
        tracked.push({
          id: `ref:${id}:${key}`,
          label,
          initial: before.scalar,
          head,
          field: "scalar",
          get: (s) => {
            const item = s.heap.get(id)?.fields.get(key)
            return item?.kind === "number" ? item.scalar : undefined
          },
        })
      } else store.fields.set(key, m.unknown(`${label} at the loop head`))
    }
  }
  return { state: wide, tracked }
}

export const controlTerms = async (m: FloatModel, writes: LoopWrites, exact: FlowState, post: FlowState): Promise<readonly Term[] | undefined> => {
  const same: Term[] = []
  const binding = (a: Value, b: Value): boolean => {
    same.push(term("same", a.nil, b.nil), term("same", a.undef, b.undef))
    if ((a.kind === "number" && b.kind === "number") || (a.kind === "bool" && b.kind === "bool")) {
      same.push(term("same", a.scalar, b.scalar))
      return true
    }
    if (a.kind === "string" && b.kind === "string") {
      if (writes.readsContents && a.key !== b.key) return false
      same.push(term("same", a.length, b.length))
      return true
    }
    if (a.kind === "ref" && b.kind === "ref" && a.id === b.id) {
      const before = exact.heap.get(a.id)
      const next = post.heap.get(b.id)
      if (before === undefined || next === undefined) return false
      if (before.length !== undefined && next.length !== undefined) same.push(term("same", before.length, next.length))
      return !writes.objects.has(a.id) || before.kind === "array" || before.kind === "record"
    }
    return a === b
  }
  for (const k of writes.control) {
    const a = exact.cells.get(k),
      b = post.cells.get(k)
    if (a !== undefined && (b === undefined || !binding(a, b))) return undefined
  }
  // Lengths can determine exceptions even in a loop whose guard is a literal.
  for (const id of writes.objects) {
    const a = exact.heap.get(id),
      b = post.heap.get(id)
    if (a?.length !== undefined && b?.length !== undefined) {
      same.push(term("same", a.length, b.length))
      if (writes.readsContents) {
        // A fixed length alone is not a recurrent state. Compare every
        // observable position, including presence and reference identity.
        const size = constOf(a.length)
        if (typeof size !== "number" || size > 64 || a.external || a.getters?.size || b.getters?.size) return
        const ptr = value({ kind: "ref", id })
        for (let k = 0; k < size; k++) {
          const pos = literal(k)
          const was = await readIndexed(m, exact, ptr, pos)
          const now = await readIndexed(m, post, ptr, pos)
          const eq = equalValues(was, now, "same")
          if (!eq) return
          same.push(term("same", hasIndex(m, exact, ptr, pos), hasIndex(m, post, ptr, pos)), eq)
        }
      }
    } else if (a !== undefined && b !== undefined && a.kind !== "array" && a.kind !== "record") return undefined
  }
  const store = sameRecordStore(exact, post)
  if (store === undefined) return undefined
  same.push(store)
  // An opaque callback may pick a different continuation on the next iteration.
  if (post.effects !== exact.effects || m.opts.signal?.aborted) return undefined
  return same
}
