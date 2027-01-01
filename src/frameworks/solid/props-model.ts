import { lineOf, unwrapExpr, type TsNode } from "../../verify/ast-utils"
import { walkReactiveAst } from "../../verify/symbolic-reactive-bindings"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import { emit, type ExtractCtx, type SolidPropsOp } from "./extract-helpers"

type Fn = import("typescript").FunctionLikeDeclaration

const containsView = (program: ReactiveProgram, fn: Fn): boolean => {
  const { ts } = program.bindings
  let yes = false
  const visit = (n: TsNode): void => {
    if (n !== fn && ts.isFunctionLike(n)) return
    if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) yes = true
    if (!yes) ts.forEachChild(n, visit)
  }
  if (fn.body !== undefined) visit(fn.body)
  return yes
}

const functionName = (program: ReactiveProgram, fn: Fn): string | undefined => {
  const { ts, sf } = program.bindings
  if (fn.name !== undefined && ts.isIdentifier(fn.name)) return fn.name.text
  const owner = fn.parent
  return ts.isVariableDeclaration(owner) && ts.isIdentifier(owner.name) ? owner.name.getText(sf) : undefined
}

const component = (program: ReactiveProgram, fn: Fn): boolean => fn.body !== undefined && functionName(program, fn) !== undefined && containsView(program, fn)

export const extractSolidPropModels = (ctx: ExtractCtx, program: ReactiveProgram): void => {
  const { ts, sf, api, callback, constant, key } = program.bindings
  const trackedCallbacks = new Set(
    program.callbacks.flatMap((s) => {
      const fn = callback(s.node.arguments[0])
      return fn !== undefined ? [fn] : []
    })
  )
  const inspect = (fn: Fn): void => {
    const name = functionName(program, fn)!
    const param = fn.parameters[0]?.name
    const root = param && ts.isIdentifier(param) ? key(param) : undefined
    const readPropSource = (input: import("typescript").Expression, seen = new Set<TsNode>()): boolean => {
      const e = unwrapExpr(ts, input)
      if (seen.has(e)) return false
      seen.add(e)
      if (root !== undefined && key(e) === root) return true
      const c = constant(e)
      if (c !== undefined) return readPropSource(c, seen)
      return ts.isCallExpression(e) && api(e.expression) === "mergeProps" && e.arguments.some((arg) => readPropSource(arg, seen))
    }
    let captured = false
    const live: SolidPropsOp[] = []
    const record = (node: TsNode, op: SolidPropsOp, subject: string): void => {
      if (op.site === "ReactiveTracking") {
        live.push(op)
        return
      }
      captured = true
      emit(
        ctx,
        "solid/props-destructure-reactivity-loss",
        false,
        lineOf(sf, node),
        subject,
        op.access === "TopLevelSignalRead" ? "top-level-signal" : "destructured-param",
        `"${subject}" captures a value at component mount. A later source change does not update this snapshot.`,
        { propsOps: [op] }
      )
    }
    if (param !== undefined && ts.isObjectBindingPattern(param)) {
      for (const member of param.elements) record(member, { access: "DestructuredParam", site: "TopLevelBody" }, member.name.getText(sf))
    }
    const visit = (node: TsNode, tracking: boolean): void => {
      if (ts.isTypeNode(node)) return
      if (ts.isIfStatement(node)) {
        visit(node.expression, tracking)
        const exact = program.bindings.program.isKnownConstantBool(node.expression)
        if (exact !== false) visit(node.thenStatement, tracking)
        if (exact !== true && node.elseStatement !== undefined) visit(node.elseStatement, tracking)
        return
      }
      if (ts.isBlock(node)) {
        for (const child of node.statements) {
          visit(child, tracking)
          if (ts.isReturnStatement(child) || ts.isThrowStatement(child)) break
        }
        return
      }
      if (ts.isFunctionLike(node)) {
        const nested = node as Fn
        if (trackedCallbacks.has(nested) && nested.body !== undefined) visit(nested.body, true)
        return
      }
      const site = tracking || ts.isJsxExpression(node) ? "ReactiveTracking" : "TopLevelBody"
      if (ts.isVariableDeclaration(node) && node.initializer !== undefined && ts.isObjectBindingPattern(node.name) && readPropSource(node.initializer)) {
        for (const member of node.name.elements) record(member, { access: site === "ReactiveTracking" ? "TrackedPropAccess" : "DestructuredParam", site }, member.name.getText(sf))
      }
      if (ts.isCallExpression(node) && program.readId(node) !== undefined) {
        record(node, { access: site === "ReactiveTracking" ? "TrackedSignalRead" : "TopLevelSignalRead", site }, node.expression.getText(sf))
      }
      if (ts.isPropertyAccessExpression(node) && site === "ReactiveTracking" && readPropSource(node.expression)) {
        record(node, { access: "TrackedPropAccess", site }, node.name.text)
      }
      if (ts.isCallExpression(node) && !trackedCallbacks.has(callback(node.expression) as Fn)) {
        const fn = callback(node.expression)
        if (
          fn !== undefined &&
          fn.body !== undefined &&
          fn.body.getStart(sf) >= (node.parent?.getStart(sf) ?? 0) &&
          (ts.isArrowFunction(node.expression) || ts.isFunctionExpression(node.expression))
        ) {
          visit(fn.body, tracking)
        }
      }
      ts.forEachChild(node, (child) => visit(child, site === "ReactiveTracking"))
    }
    if (fn.body !== undefined) visit(fn.body, false)
    if (!captured && live.length > 0)
      emit(ctx, "solid/props-destructure-reactivity-loss", true, lineOf(sf, fn), name, "tracked-access", `"${name}" reads the bound sources during reactive evaluation.`, {
        propsOps: live,
      })
  }
  walkReactiveAst(ts, sf, (n) => {
    if (ts.isFunctionLike(n) && component(program, n as Fn)) inspect(n as Fn)
  })
}
