import type { Declaration, FunctionLikeDeclaration } from "../../lang/ts"
import { unwrapExpr, type TsNode } from "../../verify/ast-utils"
import { walkReactiveAst } from "../../verify/symbolic-reactive-bindings"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"

export type BindingLifetime = "retained" | "tracked" | "invocation"

// Compute which slots persist in a reactive consumer or in an exported view.
// A fresh function activation creates a new local slot, even when its source
// is a module-level proxy. A closure in a later effect can retain the old slot.
export const bindingLifetimes = async (program: ReactiveProgram) => {
  const {
    ts,
    sf,
    callback,
    declaration,
    program: { checker },
  } = program.bindings
  const tracking = new Set<FunctionLikeDeclaration>()
  const consumers = new Set<FunctionLikeDeclaration>()
  for (const site of program.callbacks) {
    const arg = site.node.arguments[0]
    const fn = await callback(arg)
    if (fn) tracking.add(fn)
    if (site.kind === "watch") {
      const body = await callback(site.node.arguments[1])
      if (body) consumers.add(body)
    }
    if (site.kind === "derived" && arg && ts.isObjectLiteralExpression(arg)) {
      for (const prop of arg.properties) {
        if (!prop.name || !(ts.isIdentifier(prop.name) || ts.isStringLiteral(prop.name)) || prop.name.text !== "get") continue
        const getter = ts.isMethodDeclaration(prop) ? prop : ts.isPropertyAssignment(prop) ? await callback(prop.initializer) : undefined
        if (getter) tracking.add(getter)
      }
    }
  }
  for (const fn of tracking) consumers.add(fn)

  const frame = (node: TsNode): FunctionLikeDeclaration | undefined => {
    for (let n = node.parent; n; n = n.parent) if (ts.isFunctionLike(n)) return n as FunctionLikeDeclaration
    return undefined
  }
  const reads = async (node: TsNode): Promise<Set<Declaration>> => {
    const values = new Set<Declaration>()
    await walkReactiveAst(ts, node, async (n) => {
      if (!ts.isIdentifier(n)) return
      const parent = n.parent
      if (ts.isPropertyAccessExpression(parent) && parent.name === n) return
      const decl =
        ts.isShorthandPropertyAssignment(parent) && parent.name === n ? (await checker.getShorthandAssignmentValueSymbol(parent))?.valueDeclaration : await declaration(n)
      if (decl && decl.getSourceFile() === sf) values.add(decl)
    })
    return values
  }

  const retained = new Set<Declaration>()
  const flows = new Map<Declaration, Set<Declaration>>()
  const expose = async (value: TsNode, owner: FunctionLikeDeclaration) => {
    for (const d of await reads(value)) if (frame(d) === owner) retained.add(d)
  }
  for (const fn of consumers)
    if (fn.body) {
      for (const d of await reads(fn.body)) {
        const owner = frame(d)
        if (owner && owner !== fn && owner.pos <= fn.pos && fn.end <= owner.end) retained.add(d)
      }
    }
  await walkReactiveAst(ts, sf, async (node) => {
    if (ts.isVariableDeclaration(node) && node.initializer && ts.isIdentifier(node.name)) {
      const value = unwrapExpr(ts, node.initializer)
      if (ts.isIdentifier(value) || ts.isObjectLiteralExpression(value) || ts.isArrayLiteralExpression(value) || ts.isArrowFunction(value) || ts.isFunctionExpression(value))
        flows.set(node, await reads(value))
    }
    if (ts.isFunctionDeclaration(node) && node.body) flows.set(node, await reads(node.body))
    if (!ts.isReturnStatement(node) || !node.expression) return
    const owner = frame(node)
    if (!owner || tracking.has(owner)) return
    const result = unwrapExpr(ts, node.expression)
    if (ts.isIdentifier(result)) {
      // A returned scalar (even through a chain of aliases) is a read
      // for this call. Returning a closure or a view retains its slots.
      let d = await declaration(result)
      const seen = new Set<Declaration>()
      while (d && frame(d) === owner && !seen.has(d)) {
        seen.add(d)
        if (ts.isFunctionDeclaration(d)) retained.add(d)
        if (!ts.isVariableDeclaration(d) || !d.initializer) break
        const init = unwrapExpr(ts, d.initializer)
        if (ts.isObjectLiteralExpression(init) || ts.isArrayLiteralExpression(init) || ts.isArrowFunction(init) || ts.isFunctionExpression(init)) retained.add(d)
        if (!ts.isIdentifier(init)) break
        d = await declaration(init)
      }
    }
    if (ts.isObjectLiteralExpression(result) || ts.isArrayLiteralExpression(result) || ts.isArrowFunction(result) || ts.isFunctionExpression(result)) await expose(result, owner)
  })
  // Follow aliases back to their definitions until no new slots escape.
  // Values local to a *called* function must not leak into its caller.
  for (const target of retained) {
    const owner = frame(target)
    for (const source of flows.get(target) ?? []) if (frame(source) === owner) retained.add(source)
  }
  return (slot: Declaration): BindingLifetime => {
    const fn = frame(slot)
    if (!fn || retained.has(slot)) return "retained"
    return tracking.has(fn) ? "tracked" : "invocation"
  }
}
