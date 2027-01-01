import { forEachChildAsync, someAsync } from "../../lang/ts/async"
import type { TsNode } from "../ast-utils"
import type { DataflowProgram } from "../ts-dataflow"
import type { RunState, Runtime, Value } from "./model"
import { concrete, knownSame } from "./values"

// A ref can remain private even though its cell persists between renders.
// Build the def/use and escape sets for each binding (including deferred
// closures). Only initial local bindings and plain cell stores are not uses.
const uses = new WeakMap<DataflowProgram, WeakMap<TsNode, Set<string>>>()
const observingBindings = async (rt: Runtime) => {
  const { program: p } = rt
  const { ts } = p
  const fn = rt.component.fn
  let table = uses.get(p)
  if (!table) {
    table = new WeakMap()
    uses.set(p, table)
  }
  const existing = table.get(fn)
  if (existing) return existing
  const observed = new Set<string>()
  const visit = async (n: TsNode) => {
    if (ts.isTypeNode(n)) return
    if (ts.isIdentifier(n)) {
      const parent = n.parent
      if (ts.isVariableDeclaration(parent) && parent.name === n) return
      if ((ts.isPropertyAccessExpression(parent) || ts.isElementAccessExpression(parent)) && parent.expression === n) {
        const action = parent.parent
        if (ts.isBinaryExpression(action) && action.operatorToken.kind === ts.SyntaxKind.EqualsToken && action.left === parent) return
      }
      let name: TsNode = n
      if (ts.isShorthandPropertyAssignment(parent)) {
        const declaration = (await p.checker.getShorthandAssignmentValueSymbol(parent))?.valueDeclaration
        if (declaration && ts.isVariableDeclaration(declaration)) name = declaration.name
      }
      const id = await p.symbolId(name)
      if (id) observed.add(id)
      return
    }
    await forEachChildAsync(n, visit)
  }
  await visit(fn)
  table.set(fn, observed)
  return observed
}

// A fresh record with identical fields is observationally idempotent only
// when the allocation identity cannot escape. State, callback, effect and
// alias reads make the identity visible. Require the heap contents themselves
// to agree, including signed zero and sharing of all nested references.
export const privateSnapshot = async (rt: Runtime, state: RunState, refId: string, before: Value, after: Value): Promise<boolean> => {
  const a = concrete(before)
  const b = concrete(after)
  if (a.kind !== "heap" || b.kind !== "heap" || a.type !== "object" || b.type !== "object" || state.refReads.has(refId)) return false
  const owners = [...state.env].filter(([, v]) => v.kind === "heap" && v.id === refId)
  if (!owners.length || (await someAsync(owners, async ([address]) => address.startsWith("0:") || (await observingBindings(rt)).has(address.slice(address.indexOf(":") + 1)))))
    return false
  const first = new Map<string, Value>()
  const second = new Map<string, Value>()
  for (const [addr, v] of state.heap) {
    const [obj, key] = JSON.parse(addr) as [string, string]
    if (v.kind === "heap" && v.id === refId) return false
    if (obj === a.id) first.set(key, v)
    if (obj === b.id) second.set(key, v)
  }
  if (first.size !== second.size) return false
  for (const [key, value] of first) {
    const next = second.get(key)
    if (!next || knownSame(value, next) !== true) return false
  }
  return true
}
