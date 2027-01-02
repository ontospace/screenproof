// One body transfer for ordinary invocations and lexical iteration blocks.
// Bind parameters left to right, retaining throws during destructuring and
// initializers, then distinguish local returns from exceptional exits.
import { flatMapAsync } from "../../lang/ts/async"
import { bindPattern } from "./float-binding"
import { classParameterProperties } from "./float-class-parameters"
import { observe } from "./float-demand"
import { choosePath, evaluate, step } from "./float-expr"
import { parameters } from "./float-functions"
import { symbolCell, UNDEF, value, type ExprFlow, type Flow, type FlowState, type Frame, type Value } from "./float-model"
import { runStatements, type StatementHost } from "./float-stmt"
import { FALSE, literal } from "./float-terms"

export const runFunctionBody = async (host: StatementHost, input: FlowState, frame: Frame, packed: boolean): Promise<Flow[]> => {
  const { model: m } = host
  const { ts } = m
  const { fn, params: args, receiver: ownReceiver, secondary } = frame
  const body = fn.body
  if (!body) {
    input.gaps.add("function body unavailable")
    return [{ state: input, completion: "next", value: m.unknown("function body unavailable") }]
  }
  if (fn.name !== undefined && ts.isIdentifier(fn.name) && (!input.startupProjection || ts.isFunctionExpression(fn))) {
    const id = await symbolCell(m, fn.name)
    if (id !== undefined) input.cells.set(id, value({ kind: "fn", fn }))
  }
  let states: ExprFlow[] = [{ state: input, value: UNDEF }]
  for (const [i, p] of parameters(ts, fn).entries()) {
    states = await flatMapAsync(states, async (path): Promise<ExprFlow[]> => {
      if (path.thrown) return [path]
      const arg = args[i] ?? UNDEF
      const initial = p.initializer
      const assign = async (state: FlowState, item: Value) => await bindPattern(host, state, p.name, item, frame)
      if (p.dotDotDotToken !== undefined) {
        // A root rest parameter is an arbitrary array. Inlined calls have
        // the actual argument sequence, including its concrete arity.
        if (!secondary || packed) return await assign(path.state, arg)
        const fields = new Map(args.slice(i).map((a, index) => [String(index), a]))
        return await assign(path.state, m.allocate(path.state, "array", p.name.getText(), { fields, length: literal(fields.size) }))
      }
      if (initial === undefined) return await assign(path.state, arg)
      return await choosePath(
        path.state,
        observe(arg).undef,
        async (st) => await step(await evaluate(host, initial, st, frame), assign),
        async (st) => await assign(st, value(arg, arg.nil, FALSE))
      )
    })
  }
  const exits = await flatMapAsync(states, async (st): Promise<Flow[]> => {
    if (st.thrown) return [{ state: st.state, completion: "throw", value: st.value }]
    if (ts.isConstructorDeclaration(fn) && !(ownReceiver?.kind === "ref" && st.state.heap.get(ownReceiver.id)?.classObject?.definition.errorInit))
      await classParameterProperties(m, st.state, fn, ownReceiver)
    if (ts.isBlock(body)) return await runStatements(host, body.statements, st.state, frame)
    return (await evaluate(host, body, st.state, frame)).map((p) => ({ state: p.state, completion: p.thrown ? "throw" : "return", value: p.value }))
  })
  return exits
}
