import { heapAlloc, knownArray, readMember } from "./bindings"
import { invoke } from "./calls"
import { findPathWitness, type ReactEvidence } from "./evidence"
import { initialize, render } from "./lifecycle"
import { describeValue, finding, fork, literal, UNDEFINED, type Component, type Element, type RunState, type Runtime, type Value } from "./model"
import { calc, concrete, valueKey } from "./values"

const RULE = "react/provider-key-composition" as const
const TREE_PATHS = 180

const providerValue = (raw: Value | undefined): Value | undefined => {
  if (raw === undefined) return undefined
  const v = concrete(raw)
  if (v.kind === "heap" && v.type === "context") return v
  if (v.kind === "api" && v.name === "React.Provider") return v.receiver
  if (v.kind === "atom" && v.origin === "global" && v.id.endsWith(".Provider"))
    return { ...v, id: v.id.slice(0, -".Provider".length), label: v.label.slice(0, -".Provider".length) }
  return undefined
}

const consumerName = (raw: Value): string => (raw.kind === "atom" ? raw.label : describeValue(raw))

export const checkTree = async (root: Runtime, components: readonly Component[], evidence: ReactEvidence): Promise<void> => {
  const byFn = new Map(components.map((c) => [c.fn, c]))
  const byName = new Map<string, Component | undefined>()
  for (const c of components) byName.set(c.name, byName.has(c.name) ? undefined : c)
  let paths = 0
  const dynamic = (rt: Runtime, node: Element["node"], message: string): void => {
    evidence.incomplete(RULE, message)
    evidence.add(finding(rt, node, "dynamic-tree-boundary", "inconclusive", message, "unverified"))
  }

  const componentFor = (node: Element): Component | undefined => {
    const type = node.type
    if (type?.kind === "function") return byFn.get(type.node) ?? { name: node.tag, fn: type.node, node: type.node }
    if (type?.kind === "component") return byFn.get(type.fn.node) ?? { name: node.tag, fn: type.fn.node, node: type.fn.node }
    if (type?.kind === "atom" && type.origin === "global" && type.id === `global:${node.tag}`) return byName.get(node.tag)
    return undefined
  }

  const walk = async (rt: Runtime, s: RunState, input: readonly Value[] | undefined, providers: ReadonlyMap<string, Value>, ancestry: readonly Component[]): Promise<void> => {
    if (paths++ >= TREE_PATHS) {
      dynamic(rt, rt.component.node, `Rendered tree exceeded ${TREE_PATHS} composition paths.`)
      return
    }
    if (ancestry.includes(rt.component)) {
      dynamic(rt, rt.component.node, `Recursive composition of ${rt.component.name} has no finite tree bound.`)
      return
    }
    const chain = [...ancestry, rt.component]
    s.contextValues = providers
    s.stateReducers = new Map()
    s.stateSlots = new Map()
    s.refSlots = new Map()
    s.memoSlots = new Map()
    s.updates = []
    for (const result of await render(rt, s, input)) {
      const state = result.state
      evidence.gaps([state], [RULE])
      let providerFault = false
      for (const consumer of state.contexts) {
        evidence.checked(RULE)
        const key = valueKey(consumer.context)
        if (providers.has(key)) continue
        const context = concrete(consumer.context)
        if (context.kind === "heap" && context.type === "context") {
          if (result.kind !== "throw") continue
          const fallback = concrete(await readMember(rt, state, context, "defaultValue", consumer.node))
          const nullish = fallback.kind === "literal" && (fallback.value === null || fallback.value === undefined)
          if (!state.contextFaults.has(key) && !(nullish && state.contextControls.has(key))) continue
          providerFault = true
        } else if (context.kind !== "atom" || context.origin !== "global") {
          dynamic(rt, consumer.node, `Cannot resolve context identity ${consumerName(context)}.`)
          continue
        }
        const witness = findPathWitness(state.choices.values())
        if (witness === undefined) {
          dynamic(rt, consumer.node, "No input witness was found for the uncovered context path.")
          continue
        }
        evidence.add(
          finding(
            rt,
            consumer.node,
            "missing-context-provider",
            "error",
            `Context ${consumerName(consumer.context)} has no provider on the rendered path to ${rt.component.name}.`,
            "static-ir-proved",
            `${chain.map((x) => x.name).join(" -> ")}${witness.inputs ? ` with ${witness.inputs}` : ""}`
          )
        )
      }
      if (result.kind !== "done") {
        if (!providerFault) dynamic(rt, rt.component.node, "A component did not return a complete rendered tree.")
        continue
      }
      const visit = async (raw: Value, active: ReadonlyMap<string, Value>): Promise<void> => {
        const node = concrete(raw)
        if (node.kind === "list") {
          for (const trial of node.trials) await visit(trial.output, active)
          return
        }
        if (node.kind === "heap") {
          const children = knownArray(state, node)
          if (children !== undefined) for (const child of children) await visit(child, active)
          return
        }
        if (node.kind === "atom" && (node.label.endsWith(".children") || node.label === "children" || node.origin === "opaque")) {
          dynamic(rt, rt.component.node, "A dynamic child is not resolved by the supplied render sources.")
          return
        }
        if (node.kind !== "jsx") return
        const type = node.type
        const provider = providerValue(type)
        if (provider !== undefined) {
          const inside = new Map(active).set(valueKey(provider), node.props.get("value") ?? UNDEFINED)
          for (const child of node.children) await visit(child, inside)
          return
        }
        const childState = fork(state)
        let component = componentFor(node)
        if (type?.kind === "api" && type.name === "React.lazy") {
          const loader = type.receiver
          const resolved = loader === undefined ? undefined : await invoke(rt, childState, rt.global, node.node, loader, [])
          const imported =
            resolved?.length === 1 && resolved[0]?.kind === "done" && resolved[0].value.kind === "promise"
              ? await readMember(rt, resolved[0].state, resolved[0].value.result, "default", node.node)
              : undefined
          if (imported?.kind !== "function") {
            dynamic(rt, node.node, `Lazy component ${node.tag} is not present in the composed source model.`)
            return
          }
          component = byFn.get(imported.node) ?? { name: node.tag, fn: imported.node, node: imported.node }
        }
        if (component !== undefined) {
          const values = [...node.props.entries()].filter(([name]) => name !== "key" && name !== "ref")
          const visibleChildren = node.children.filter((v) => v.kind !== "literal" || typeof v.value !== "string" || v.value.trim().length > 0)
          if (visibleChildren.length === 1) values.push(["children", visibleChildren[0]!])
          if (visibleChildren.length > 1)
            values.push(["children", heapAlloc(childState, "array", [["length", literal(visibleChildren.length)], ...visibleChildren.map((v, i) => [String(i), v] as const)])])
          const props = heapAlloc(childState, "object", values)
          await walk({ ...rt, component }, childState, [props], active, chain)
          return
        }
        if (
          type?.kind !== "literal" &&
          !(type?.kind === "api" && ["react:Fragment", "react:StrictMode", "react:Suspense"].includes(type.name)) &&
          !["Fragment", "Suspense", "StrictMode"].includes(node.tag)
        ) {
          dynamic(rt, node.node, `Component ${node.tag} has no resolved render body.`)
          return
        }
        const seen = new Set<string>()
        for (const child of node.children) {
          if (child.kind === "jsx" && child.props.has("key")) {
            evidence.checked("react/unstable-list-key")
            const key = valueKey(calc("string", child.props.get("key")!))
            if (seen.has(key))
              evidence.add(
                finding(
                  rt,
                  child.node,
                  "unstable-list-key",
                  "error",
                  `Sibling <${child.tag}> repeats a key inside the composed tree.`,
                  "static-ir-proved",
                  `parent <${node.tag}> has two children with key ${describeValue(child.props.get("key")!)}`
                )
              )
            seen.add(key)
          }
          await visit(child, active)
        }
      }
      await visit(result.value.output, providers)
    }
  }

  for (const s of await initialize(root)) {
    if (s.kind === "done") await walk(root, s.state, undefined, new Map(), [])
    else dynamic(root, root.component.node, "Module setup did not finish before composition.")
  }
}
