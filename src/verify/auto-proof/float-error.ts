// Model the built-in Error allocation in direct derived constructors for
// concrete calls. More general inheritance still needs a prototype model.
import { flatMapAsync } from "../../lang/ts/async"
import type { CallExpression, ClassLikeDeclaration, ConstructorDeclaration, Expression, Node } from "../../lang/ts"
import { liveBuiltin } from "./float-primitives"
import { argumentsOf, one, type ExprHost } from "./float-expr"
import { concreteValue, OBJECT, textValue, UNDEF, type ExprFlow, type FloatModel, type FlowState, type Frame } from "./float-model"
import { constOf } from "./float-terms"
import { classParameterProperties } from "./float-class-parameters"

export const errorInitializer = async (
  m: FloatModel,
  base: Expression,
  node: ClassLikeDeclaration,
  ctor: ConstructorDeclaration | undefined
): Promise<CallExpression | undefined> => {
  if (!m.replayingInput || !(await liveBuiltin(m, base, "Error")) || !ctor?.body || node.members.length !== 1) return
  const { ts } = m
  const first = ctor.body.statements[0]
  if (!first || !ts.isExpressionStatement(first) || !ts.isCallExpression(first.expression)) return
  const call = first.expression
  const arg = call.arguments[0]
  if (call.expression.kind !== ts.SyntaxKind.SuperKeyword || call.arguments.length !== 1 || !arg || (!ts.isIdentifier(arg) && !ts.isLiteralExpression(arg))) return
  // Parameter properties are installed on the fresh receiver. Neither the
  // defaults nor the argument to super may observe that receiver early.
  for (const p of ctor.parameters) {
    if (!ts.isIdentifier(p.name) || p.dotDotDotToken || p.name.text === "__proto__") return
    if (p.initializer && !ts.isLiteralExpression(p.initializer) && ![ts.SyntaxKind.TrueKeyword, ts.SyntaxKind.FalseKeyword, ts.SyntaxKind.NullKeyword].includes(p.initializer.kind))
      return
  }
  const unsupported = (n: Node): boolean => {
    if (ts.isFunctionLike(n)) return false
    if ((n.kind === ts.SyntaxKind.SuperKeyword && n !== call.expression) || (ts.isReturnStatement(n) && n.expression)) return true
    return !!ts.forEachChild(n, (c) => unsupported(c) || undefined)
  }
  return unsupported(ctor.body) ? undefined : call
}

export const initializeError = async (host: ExprHost, call: CallExpression, s: FlowState, frame?: Frame): Promise<ExprFlow[] | undefined> => {
  const self = frame?.receiver
  const m = host.model
  if (!frame || !m.ts.isConstructorDeclaration(frame.fn) || self?.kind !== "ref" || s.heap.get(self.id)?.classObject?.definition.errorInit !== call) return
  const ctor = frame.fn
  return await flatMapAsync(await argumentsOf(host, call.arguments, s, frame), async (result): Promise<ExprFlow[]> => {
    const { state } = result
    const v = result.values[0] ?? UNDEF
    if (result.thrown) return [{ state, value: v, thrown: true }]
    const message = concreteValue(v)
    if (message === undefined) {
      if (v.kind === "symbol" && constOf(v.undef) === false) return [{ state, value: OBJECT, thrown: true }]
      state.gaps.add("derived Error requires a concrete message")
      if (constOf(v.undef) !== true) await m.opaqueEffects(state, "Error message conversion", [v], false)
    } else state.heap.edit(self.id).fields.set("message", textValue(String(message)))
    await classParameterProperties(m, state, ctor, self)
    return await one(state, self)
  })
}
