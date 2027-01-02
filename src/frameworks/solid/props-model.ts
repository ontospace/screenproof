import { flatMapAsync, forEachChildAsync, someAsync } from "../../lang/ts/async"
import { lineOf, unwrapExpr, type TsNode } from "../../verify/ast-utils"
import { walkReactiveAst } from "../../verify/symbolic-reactive-bindings"
import type { ReactiveProgram } from "../../verify/symbolic-reactive-program"
import { emit, type ExtractCtx, type SolidPropsOp } from "./extract-helpers"

type Fn = import("../../lang/ts").FunctionLikeDeclaration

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

const component = (program: ReactiveProgram, fn: Fn): boolean =>
  !program.bindings.ts.isMethodDeclaration(fn) && fn.parameters.length <= 1 && fn.body !== undefined && functionName(program, fn) !== undefined && containsView(program, fn)

export const extractSolidPropModels = async (ctx: ExtractCtx, program: ReactiveProgram): Promise<void> => {
  const { ts, sf, api, callback, constant, key } = program.bindings
  const trackedCallbacks = new Set(
    await flatMapAsync(program.callbacks, async (s) => {
      const fn = await callback(s.node.arguments[0])
      return fn !== undefined ? [fn] : []
    })
  )
  const inspect = async (fn: Fn): Promise<void> => {
    const name = functionName(program, fn)!
    const param = fn.parameters[0]?.name
    const root = param && ts.isIdentifier(param) ? await key(param) : undefined
    const readPropSource = async (input: import("../../lang/ts").Expression, seen = new Set<TsNode>()): Promise<boolean> => {
      const e = unwrapExpr(ts, input)
      if (seen.has(e)) return false
      seen.add(e)
      if (root !== undefined && (await key(e)) === root) return true
      const c = await constant(e)
      if (c !== undefined) return await readPropSource(c, seen)
      return ts.isCallExpression(e) && (await api(e.expression)) === "mergeProps" && (await someAsync(e.arguments, async (arg) => await readPropSource(arg, seen)))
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
      for (const member of param.elements) record(member, { access: "DestructuredParam", site: "TopLevelBody" }, member.name!.getText(sf))
    }
    const visit = async (node: TsNode, tracking: boolean): Promise<void> => {
      if (ts.isTypeNode(node)) return
      if (ts.isIfStatement(node)) {
        await visit(node.expression, tracking)
        const exact = await program.bindings.program.isKnownConstantBool(node.expression)
        if (exact !== false) await visit(node.thenStatement, tracking)
        if (exact !== true && node.elseStatement !== undefined) await visit(node.elseStatement, tracking)
        return
      }
      if (ts.isBlock(node)) {
        for (const child of node.statements) {
          await visit(child, tracking)
          if (ts.isReturnStatement(child) || ts.isThrowStatement(child)) break
        }
        return
      }
      if (ts.isFunctionLike(node)) {
        const nested = node as Fn
        if (trackedCallbacks.has(nested) && nested.body !== undefined) await visit(nested.body, true)
        return
      }
      const site = tracking || ts.isJsxExpression(node) || ts.isJsxSpreadAttribute(node) ? "ReactiveTracking" : "TopLevelBody"
      if (ts.isVariableDeclaration(node) && node.initializer !== undefined && ts.isObjectBindingPattern(node.name) && (await readPropSource(node.initializer))) {
        for (const member of node.name.elements) record(member, { access: site === "ReactiveTracking" ? "TrackedPropAccess" : "DestructuredParam", site }, member.name!.getText(sf))
      }
      if (ts.isCallExpression(node) && (await program.readId(node)) !== undefined) {
        record(node, { access: site === "ReactiveTracking" ? "TrackedSignalRead" : "TopLevelSignalRead", site }, node.expression.getText(sf))
      }
      if (ts.isPropertyAccessExpression(node) && site === "ReactiveTracking" && (await readPropSource(node.expression))) {
        record(node, { access: "TrackedPropAccess", site }, node.name.text)
      }
      if (ts.isCallExpression(node) && !trackedCallbacks.has((await callback(node.expression)) as Fn)) {
        const fn = await callback(node.expression)
        if (
          fn !== undefined &&
          fn.body !== undefined &&
          fn.body.getStart(sf) >= (node.parent?.getStart(sf) ?? 0) &&
          (ts.isArrowFunction(node.expression) || ts.isFunctionExpression(node.expression))
        ) {
          await visit(fn.body, tracking)
        }
      }
      await forEachChildAsync(node, async (child) => await visit(child, site === "ReactiveTracking"))
    }
    if (fn.body !== undefined) await visit(fn.body, false)
    if (!captured && live.length > 0)
      emit(ctx, "solid/props-destructure-reactivity-loss", true, lineOf(sf, fn), name, "tracked-access", `"${name}" reads the bound sources during reactive evaluation.`, {
        propsOps: live,
      })
  }
  await walkReactiveAst(ts, sf, async (n) => {
    if (ts.isFunctionLike(n) && component(program, n as Fn)) await inspect(n as Fn)
  })
}
