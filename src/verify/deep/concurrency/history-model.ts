import type { CallExpression, Node } from "../../../lang/ts"
import { ModelLimit, type Actor, type Observation } from "./model-check"
import { runtime } from "./runtime"
import { ApiValue, ObjectValue, objectProperty, runtimeHeap, UNMODELED, type Value } from "./runtime-values"
import type { SourceModel } from "./source"

export const navigation = (name: string): boolean => ["router.push", "router.replace", "history.pushState", "history.replaceState", "navigate"].includes(name)

const queryPart = (path: string): string => {
  const i = path.indexOf("?")
  if (i < 0) return ""
  return path.slice(i).split("#")[0] ?? ""
}

export const historyScenario = async function (model: SourceModel, effect: CallExpression) {
  const heap = runtimeHeap()
  const observations: Observation[] = []
  const dependencies = effect.arguments[1]
  const callback = effect.arguments[0]
  const stack = ["/search?page=1", "/search?page=2"]
  let afterBack = false
  let initialized = false
  let firstBack = false
  let priorDeps: Value | undefined
  let pageLocation = stack[stack.length - 1]!
  const paramValues = new Map<string, ObjectValue>()
  const searchParams = (text: string): ObjectValue => {
    const current = paramValues.get(text)
    if (current) return current
    const value = new ObjectValue("URLSearchParams", { text })
    paramValues.set(text, value)
    return value
  }
  const bindingNames = new Set<string>()
  for (const call of model.calls) {
    const decl = call.parent
    if ((await model.api(call.expression)) === "router.useSearchParams" && model.ts.isVariableDeclaration(decl)) {
      if (model.ts.isIdentifier(decl.name)) bindingNames.add(await model.key(decl.name))
      else if (model.ts.isArrayBindingPattern(decl.name)) {
        const first = decl.name.elements[0]
        if (first && model.ts.isBindingElement(first) && model.ts.isIdentifier(first.name!)) bindingNames.add(await model.key(first.name!))
      }
    }
  }
  const ctx = runtime(
    model,
    heap,
    {
      binding(_node, key) {
        return bindingNames.has(key) ? searchParams(queryPart(pageLocation)) : UNMODELED
      },
      construct(api, args) {
        if (api.name === "URLSearchParams" && typeof args[0] === "string") return searchParams(args[0])
        return UNMODELED
      },
      read(recv, key) {
        if (recv instanceof ApiValue && recv.name === "location" && key === "search") return queryPart(pageLocation)
        if (recv instanceof ObjectValue && recv.type === "URLSearchParams") return new ApiValue(`URLSearchParams.${key}`, recv)
        return UNMODELED
      },
      call(api, args, node) {
        if (api.name === "URLSearchParams.get" && typeof args[0] === "string") return new URLSearchParams(String(objectProperty(api.receiver, "text"))).get(args[0])
        if (api.name === "URLSearchParams.toString") return new URLSearchParams(String(objectProperty(api.receiver, "text"))).toString()
        if (api.name === "router.useSearchParams") return [searchParams(queryPart(pageLocation))]
        if (api.name === "router.useRouter") return new ApiValue("router")
        if (api.name === "router.useNavigate") return new ApiValue("navigate")
        if (!navigation(api.name)) return UNMODELED
        const replaces = api.name.includes("replace") || (api.name === "navigate" && objectProperty(args[1], "replace") === true)
        const url = api.name.startsWith("history.") ? args[2] : args[0]
        if (typeof url !== "string" && url !== undefined && url !== null) throw new ModelLimit("Cannot resolve the history destination.")
        const path = typeof url === "string" ? url : pageLocation
        if (replaces) stack[stack.length - 1] = path
        else stack.push(path)
        report(node, Number(!replaces && afterBack), replaces ? `Replaces history with ${path}.` : `Pushes ${path} after ${afterBack ? "Back dispatch" : "initial route change"}.`)
        return undefined
      },
    },
    0
  )
  const report = function (node: Node, actual: number, detail: string): void {
    observations.push({
      code: "url-sync-back-button-trap",
      line: model.line(node),
      limit: 0,
      actual,
      detail,
      message: "A URL synchronization effect pushes a history entry in response to Back navigation.",
    })
  }
  const actors: Actor[] = [
    {
      name: "Render effect on current URL",
      channel: "tab",
      async *run() {
        if (!callback) throw new ModelLimit("The effect callback is absent.")
        if (dependencies) priorDeps = yield* ctx.evaluate(dependencies, ctx.ambientScope(effect))
        yield* ctx.invoke(yield* ctx.evaluate(callback, ctx.ambientScope(effect)), [], effect)
        pageLocation = stack[stack.length - 1]!
        initialized = true
      },
    },
  ]
  for (const index of [0, 1])
    actors.push({
      name: `Back #${index + 1} navigates to preceding URL`,
      channel: "tab",
      initiallyEnabled: () => initialized && stack.length > 1 && (index === 0 || firstBack),
      async *run() {
        stack.pop()
        pageLocation = stack[stack.length - 1]!
        afterBack = true
        const next = dependencies ? yield* ctx.evaluate(dependencies, ctx.ambientScope(effect)) : undefined
        if (dependencies && (!Array.isArray(next) || !Array.isArray(priorDeps))) throw new ModelLimit("Cannot resolve the history effect dependency tuple.")
        const previous = priorDeps
        const changed = !dependencies || (Array.isArray(next) && Array.isArray(previous) && next.some((value, index) => !Object.is(value, previous[index])))
        priorDeps = next
        if (changed && callback) yield* ctx.invoke(yield* ctx.evaluate(callback, ctx.ambientScope(effect)), [], effect)
        else report(effect, 0, "The effect dependencies did not change on Back.")
        if (index === 0) firstBack = true
      },
    })
  return { actors, observations }
}
