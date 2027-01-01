import { mapAsync } from "../../lang/ts/async"
import type { Expression } from "../../lang/ts"
import { arrayElements, opPosition, type ExtractCtx, type ExtractRecurse } from "./extract-helpers"
import type { EffectLayer, EffectStep } from "./ir"

export const lowerLayer = async (ctx: ExtractCtx, expression: Expression | undefined, recurse: ExtractRecurse): Promise<EffectLayer | undefined> => {
  if (expression === undefined) return undefined
  const { ts } = ctx.bindings.program
  const expr = await ctx.bindings.constValue(expression)
  if (ctx.resolving.has(expr)) return undefined
  if (!ts.isCallExpression(expr)) {
    const elements = await arrayElements(ctx, expr)
    if (elements === undefined) return undefined
    const layerList = await mapAsync(elements, async (part) => await lowerLayer({ ...ctx, resolving: new Set([...ctx.resolving, expr]) }, part, recurse))
    if (layerList.some((l) => l === undefined)) return undefined
    const layers = layerList as EffectLayer[]
    return {
      provides: [...new Set(layers.flatMap((l) => l.provides))],
      steps: [{ kind: "all", branches: layers.map((l) => l.steps), concurrency: "unbounded", ...opPosition(expr, "Effect.provide Layer array") }],
    }
  }
  const next = { ...ctx, resolving: new Set([...ctx.resolving, expr]) }
  const p = await ctx.bindings.path(expr.expression)
  const [first, second] = expr.arguments
  const pos = opPosition(expr, p ?? "Layer operation")
  if (p === "Context.empty") return { provides: [], steps: [] }
  if (p === "Context.make") {
    const tag = await ctx.bindings.tag(first)
    return tag === undefined ? undefined : { provides: [tag], steps: [] }
  }
  if (p === "Context.add" || p === "Context.merge") {
    const left = await lowerLayer(next, first, recurse)
    const tag = p === "Context.add" ? await ctx.bindings.tag(second) : undefined
    const right = tag !== undefined ? { provides: [tag], steps: [] } : p === "Context.merge" ? await lowerLayer(next, second, recurse) : undefined
    return left === undefined || right === undefined
      ? undefined
      : {
          provides: [...new Set([...left.provides, ...right.provides])],
          steps: [...left.steps, ...right.steps],
        }
  }
  if (p === "Layer.succeed" || p === "Layer.sync" || p === "Layer.effect" || p === "Layer.scoped" || p === "Layer.effectContext" || p === "Layer.fromEffect") {
    if (first === undefined) return undefined
    let tag = await ctx.bindings.tag(first)
    let implementation = second
    if (tag === undefined && p === "Layer.effectContext") return undefined
    if (tag === undefined && ts.isCallExpression(expr.expression)) {
      tag = await ctx.bindings.tag(expr.expression.arguments[0])
      implementation = first
    }
    if (tag === undefined || implementation === undefined) return undefined
    if (p === "Layer.effect" || p === "Layer.scoped" || p === "Layer.fromEffect") return { provides: [tag], steps: await recurse.effect(next, implementation) }
    if (p === "Layer.sync") return { provides: [tag], steps: await recurse.callback(next, implementation, "sync") }
    return { provides: [tag], steps: [] }
  }
  if (ts.isCallExpression(expr.expression)) {
    const cp = await ctx.bindings.path(expr.expression.expression)
    if (cp === "Layer.succeed" || cp === "Layer.sync" || cp === "Layer.effect" || cp === "Layer.scoped") {
      const tag = await ctx.bindings.tag(expr.expression.arguments[0])
      if (tag === undefined || first === undefined) return undefined
      const steps = cp === "Layer.succeed" ? [] : cp === "Layer.sync" ? await recurse.callback(next, first, "sync") : await recurse.effect(next, first)
      return { provides: [tag], steps }
    }
  }
  if (p === "Layer.merge" || p === "Layer.mergeAll") {
    const layers = await mapAsync(expr.arguments, async (arg) => await lowerLayer(next, arg, recurse))
    if (layers.some((item) => item === undefined)) return undefined
    const known = layers as EffectLayer[]
    return { provides: [...new Set(known.flatMap((l) => l.provides))], steps: [{ kind: "all", branches: known.map((l) => l.steps), concurrency: "unbounded", ...pos }] }
  }
  if (p === "Layer.provide" || p === "Layer.provideMerge") {
    const main = await lowerLayer(next, first, recurse)
    const dependency = await lowerLayer(next, second, recurse)
    if (main === undefined || dependency === undefined) return undefined
    return combineLayers(main, dependency, p === "Layer.provideMerge", pos)
  }
  if (ts.isPropertyAccessExpression(expr.expression) && expr.expression.name.text === "pipe") {
    let main = await lowerLayer(next, expr.expression.expression, recurse)
    for (const option of expr.arguments) {
      if (main === undefined) return undefined
      const op = await ctx.bindings.constValue(option)
      if (!ts.isCallExpression(op)) return undefined
      const method = await ctx.bindings.path(op.expression)
      const dependency = await lowerLayer(next, op.arguments[0], recurse)
      if (dependency === undefined) return undefined
      if (method === "Layer.provide" || method === "Layer.provideMerge") main = combineLayers(main, dependency, method === "Layer.provideMerge", pos)
      else if (method === "Layer.merge") {
        main = {
          provides: [...new Set([...main.provides, ...dependency.provides])],
          steps: [{ kind: "all", branches: [main.steps, dependency.steps], concurrency: "unbounded", ...pos }],
        }
      } else return undefined
    }
    return main
  }
  return undefined
}

const combineLayers = (main: EffectLayer, dependency: EffectLayer, retain: boolean, pos: Pick<EffectStep, "op" | "line">): EffectLayer => ({
  provides: retain ? [...new Set([...main.provides, ...dependency.provides])] : main.provides,
  steps: [{ kind: "provide", layer: dependency, inner: main.steps, ...pos }],
})
