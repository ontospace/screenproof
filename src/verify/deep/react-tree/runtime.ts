import type { TsNode, TsSourceFile } from "../../ast-utils"
import type { EventHost } from "../../react/host-events"
import { heapAlloc, knownArray } from "../../react/bindings"
import { limitPaths } from "../../react/execute"
import { applyBatch, render, type Rendered } from "../../react/lifecycle"
import {
  chain,
  done,
  fork,
  gap,
  literal,
  loc,
  type Component,
  type Element,
  type FnValue,
  type HookEffect,
  type Outcome,
  type RunState,
  type Runtime,
  type RuntimeEvent,
  type Value,
} from "../../react/model"
import { sameLineage } from "./react-keys"
import { selectRender } from "./memo-retain"
import { placeChild, type SiblingSlot } from "./reconcile-children"
import { calc, choose, concrete, valueKey } from "../../react/values"
import type { DataflowProgram } from "../../ts-dataflow"

export const TREE_PATH_LIMIT = 160
const FIBERS = 180
const DEPTH = 18
const sourcePaths = new WeakMap<TsSourceFile, string>()

export const rememberSourcePath = (file: TsSourceFile, path: string): void => {
  sourcePaths.set(file, path)
}

export const sourcePath = (node: TsNode): string => sourcePaths.get(node.getSourceFile()) ?? node.getSourceFile().fileName

export interface Fiber {
  readonly lineage: readonly Element[]
  readonly rt: Runtime
  readonly id: string
  readonly parent?: Fiber
  readonly element?: Element
  readonly closure: FnValue
  readonly wrapper?: Extract<Value, { kind: "component" }>
  readonly view: Rendered
  readonly hooks: readonly HookEffect[]
  readonly renderEvents: readonly RuntimeEvent[]
  readonly state: RunState
  readonly boundaries: readonly string[]
  readonly hidden: boolean
  readonly reused: boolean
  readonly rendered: boolean
}

export interface HostElement {
  readonly eventPath: readonly EventHost[]
  readonly lineage: readonly Element[]
  readonly boundaries: readonly string[]
  readonly node: Element
  readonly fiber: Fiber
  readonly id: string
  readonly hidden: boolean
}

export type MountedNode = { readonly kind: "fiber"; readonly fiber: Fiber } | { readonly kind: "host"; readonly host: HostElement }
export interface TreePath {
  readonly siblings: readonly SiblingSlot[]
  readonly root: Runtime
  readonly fibers: readonly Fiber[]
  readonly hosts: readonly HostElement[]
  readonly preOrder: readonly MountedNode[]
  readonly postOrder: readonly MountedNode[]
  readonly state: RunState
  readonly server: boolean
}

interface TreeParts {
  readonly siblings: readonly SiblingSlot[]
  readonly fibers: readonly Fiber[]
  readonly hosts: readonly HostElement[]
  readonly preOrder: readonly MountedNode[]
  readonly postOrder: readonly MountedNode[]
}
interface Ancestry {
  readonly eventPath: readonly EventHost[]
  readonly lineage: readonly Element[]
  readonly parent?: Fiber
  readonly at: string
  readonly boundaries: readonly string[]
  readonly providers: ReadonlyMap<string, Value>
  readonly hidden: boolean
  readonly depth: number
  readonly parentRendered?: boolean
}

export interface RootEnvironment {
  /** The entry module may import the component from another file. */
  readonly entry?: TsSourceFile
  readonly renderer?: "server" | "hydrate" | "client"
  readonly rt: Runtime
  readonly closure: FnValue
  readonly wrapper?: Extract<Value, { kind: "component" }>
  readonly input?: readonly Value[]
  readonly element?: Element
  readonly state: RunState
  readonly server: boolean
}

export interface SourceTree {
  readonly roots: readonly RootEnvironment[]
  readonly paths: readonly TreePath[]
  readonly incomplete: readonly {
    readonly entry?: import("../../ast-utils").TsSourceFile
    readonly rt: Runtime
    readonly state: RunState
    readonly reason: string
    readonly phase?: "tree"
    readonly renderLimit?: true
  }[]
  readonly program: DataflowProgram
}

const nodeValue = (s: RunState, raw: Value): readonly Value[] | undefined => {
  const value = concrete(raw)
  if (value.kind === "list") return value.materialized
  return knownArray(s, value)
}

export const childrenProps = (state: RunState, node: Element): Value => {
  const fields = [...node.props].filter(([key]) => key !== "key")
  const children = node.children
  if (children.length === 1) fields.push(["children", children[0]!])
  if (children.length > 1) fields.push(["children", heapAlloc(state, "array", [...children.map((v, i) => [String(i), v] as const), ["length", literal(children.length)]])])
  return heapAlloc(state, "object", fields)
}

export const elementComponent = (node: Element): FnValue | undefined => {
  const type = node.type === undefined ? undefined : concrete(node.type)
  return type?.kind === "function" ? type : type?.kind === "component" ? type.fn : undefined
}
export const asComponent = (fn: FnValue, name: string): Component => ({ name, fn: fn.node, node: fn.node })

const mergeParts = (a: TreeParts, b: TreeParts): TreeParts => ({
  siblings: [...a.siblings, ...b.siblings],
  fibers: [...a.fibers, ...b.fibers],
  hosts: [...a.hosts, ...b.hosts],
  preOrder: [...a.preOrder, ...b.preOrder],
  postOrder: [...a.postOrder, ...b.postOrder],
})
const EMPTY: TreeParts = { siblings: [], fibers: [], hosts: [], preOrder: [], postOrder: [] }
const isContext = (v: Value | undefined): v is NonNullable<typeof v> & { kind: "heap" } => v?.kind === "heap" && v.type === "context"

export const apiName = (v: Value | undefined): string | undefined => (v?.kind === "api" ? v.name : undefined)
export const calls = (events: readonly RuntimeEvent[] | undefined): Extract<RuntimeEvent, { kind: "call" }>[] => events?.flatMap((e) => (e.kind === "call" ? [e] : [])) ?? []

export const buildPath = async (origin: RootEnvironment, prior?: TreePath, settle = false, dirty?: ReadonlySet<string>): Promise<readonly Outcome<TreeParts>[]> => {
  let fuel = FIBERS
  const previous = new Map(prior?.fibers.map((fiber) => [fiber.id, fiber]))
  const walkFiber = async (
    runtime: Runtime,
    initial: RunState,
    closure: FnValue,
    args: readonly Value[] | undefined,
    context: Ancestry,
    element?: Element,
    wrapper?: Fiber["wrapper"]
  ): Promise<readonly Outcome<TreeParts>[]> => {
    const rt = { ...runtime, instanceKey: context.at }
    if (context.depth >= DEPTH || fuel-- <= 0) {
      gap(initial, rt.component.node, `React tree exhausted its composition bound (${DEPTH} levels, ${FIBERS} component paths).`)
      return done(initial, EMPTY)
    }
    initial.contextValues = context.providers
    const old = previous.get(context.at)
    const matches = old !== undefined && old.closure.node === closure.node && (context.parent?.reused ?? true) ? sameLineage(old.lineage, context.lineage) : literal(false)
    return await chain(choose(initial, matches), async (state, kept) => {
      const reused = kept && old !== undefined
      state.stateReducers = new Map(reused ? old.state.stateReducers : [])
      state.stateSlots = new Map(reused ? old.state.stateSlots : [])
      state.stateLabels = new Map(reused ? old.state.stateLabels : [])
      state.refSlots = new Map(reused ? old.state.refSlots : [])
      state.memoSlots = new Map(reused ? old.state.memoSlots : [])
      state.updates = []
      const before = state.events?.length ?? 0
      return await chain(await selectRender(rt, state, reused ? old : undefined, args, element, wrapper, dirty, context.parentRendered), async (ready, mode) => {
        const retained = mode === "reuse-output" && old !== undefined
        const supplied = mode === "render-previous" && old ? old.view.args : args
        if (retained) {
          ready.contexts = [...old.state.contexts]
          ready.stores = [...old.state.stores]
          ready.hooks = [...old.state.hooks]
          ready.effects = [...old.state.effects]
          ready.view = old.view.output
        }
        const settleRender = async (s: RunState, view: Rendered, passes: number): Promise<readonly Outcome<Rendered>[]> => {
          if (!settle || s.updates.length === 0) return done(s, view)
          if (passes >= 25) {
            gap(s, rt.component.node, "Instance did not settle within React's render-phase update limit.")
            return done(s, view)
          }
          return limitPaths(
            await chain(
              await applyBatch(rt, s, false),
              async (next) => await chain(await render(rt, next, view.args, closure, true), async (after, output) => await settleRender(after, output, passes + 1))
            ),
            rt.component.node
          )
        }
        const output = retained ? done(ready, old.view) : await chain(await render(rt, ready, supplied, closure), async (rendered, view) => await settleRender(rendered, view, 0))
        return await chain(output, async (rendered, view) => {
          const fiber: Fiber = {
            rt,
            view,
            closure,
            id: context.at,
            lineage: context.lineage,
            ...(context.parent === undefined ? {} : { parent: context.parent }),
            ...(element === undefined ? {} : { element }),
            ...(wrapper === undefined ? {} : { wrapper }),
            hooks: retained ? old.hooks : [...rendered.effects],
            renderEvents: retained ? old.renderEvents : (rendered.events?.slice(before) ?? []),
            state: fork(rendered),
            boundaries: context.boundaries,
            hidden: context.hidden,
            reused,
            rendered: !retained,
          }
          return await chain(
            await walkValue(rendered, view.output, { ...context, parent: fiber, at: `${context.at}/out`, depth: context.depth + 1, parentRendered: !retained }),
            async (next, parts) =>
              done(next, {
                siblings: parts.siblings,
                fibers: [fiber, ...parts.fibers],
                hosts: parts.hosts,
                preOrder: [{ kind: "fiber", fiber }, ...parts.preOrder],
                postOrder: [...parts.postOrder, { kind: "fiber", fiber }],
              })
          )
        })
      })
    })
  }
  const walkChildren = async (state: RunState, children: readonly Value[], context: Ancestry, site: TsNode): Promise<readonly Outcome<TreeParts>[]> => {
    let paths: readonly Outcome<TreeParts>[] = done(state, EMPTY)
    for (const [index, child] of children.entries()) {
      paths = limitPaths(
        await chain(
          paths,
          async (s, parts) =>
            await chain(
              await placeChild(s, context.at, context.lineage, child, index, prior?.siblings ?? [], parts.siblings),
              async (placed, { at, slot }) =>
                await chain(await walkValue(placed, child, { ...context, at }), async (next, found) =>
                  done(next, mergeParts(parts, slot ? { ...found, siblings: [slot, ...found.siblings] } : found))
                )
            )
        ),
        site
      )
    }
    return paths
  }
  const walkValue = async (state: RunState, raw: Value, context: Ancestry): Promise<readonly Outcome<TreeParts>[]> => {
    const parent = context.parent
    if (parent === undefined) return done(state, EMPTY)
    const value = concrete(raw)
    const children = nodeValue(state, value)
    if (children !== undefined) return await walkChildren(state, children, context, parent.rt.component.node)
    if (value.kind === "list") {
      gap(state, parent.rt.component.node, "Mapped children have no finite component composition.", "react/provider-key-composition")
      return done(state, EMPTY)
    }
    if (value.kind !== "jsx") {
      if (value.kind === "atom" && value.type === "unknown" && value.origin === "opaque")
        gap(state, parent.rt.component.node, "An opaque render value can contain a component.", "react/provider-key-composition")
      return done(state, EMPTY)
    }
    context = { ...context, lineage: [...context.lineage, value] }
    const { type } = value
    const name = apiName(type)
    const provider = isContext(type) ? type : name === "React.Provider" && type?.kind === "api" ? type.receiver : undefined
    if (isContext(provider)) {
      const contexts = new Map(context.providers)
      contexts.set(valueKey(provider), value.props.get("value") ?? literal(undefined))
      return await walkChildren(state, value.children, { ...context, providers: contexts }, value.node)
    }
    const fn = elementComponent(value)
    if (fn !== undefined)
      return await walkFiber(
        { ...parent.rt, component: asComponent(fn, value.tag) },
        state,
        fn,
        [childrenProps(state, value)],
        context,
        value,
        type?.kind === "component" ? type : undefined
      )
    if (name === "react:Suspense" || name === "host:ErrorBoundary") {
      return await walkChildren(state, value.children, { ...context, boundaries: [...context.boundaries, name] }, value.node)
    }
    if (name === "react:Activity") {
      const mode = concrete(value.props.get("mode") ?? literal("visible"))
      return await chain(
        choose(state, calc("===", mode, literal("hidden"))),
        async (next, hidden) => await walkChildren(next, value.children, { ...context, hidden: context.hidden || hidden }, value.node)
      )
    }
    if (name === "react:Fragment" || name === "react:StrictMode" || (type === undefined && value.tag === "Fragment"))
      return await walkChildren(state, value.children, context, value.node)
    if (type?.kind !== "literal" || typeof type.value !== "string") {
      gap(state, value.node, `No render body for <${value.tag}> was supplied.`, "react/provider-key-composition")
      return done(state, EMPTY)
    }
    const eventPath = [...context.eventPath, { element: value, rt: parent.rt, id: context.at }]
    const host = { eventPath, node: value, lineage: context.lineage, fiber: parent, id: context.at, hidden: context.hidden, boundaries: context.boundaries }
    return await chain(await walkChildren(state, value.children, { ...context, eventPath }, value.node), async (next, parts) =>
      done(next, {
        siblings: parts.siblings,
        fibers: parts.fibers,
        hosts: [host, ...parts.hosts],
        preOrder: [{ kind: "host", host }, ...parts.preOrder],
        postOrder: [...parts.postOrder, { kind: "host", host }],
      })
    )
  }
  return await walkFiber(
    origin.rt,
    fork(prior?.state ?? origin.state),
    origin.closure,
    // State-only commits have no external root render. Reuse the original
    // root inputs, while evaluating child props from the new JSX as usual.
    dirty === undefined ? origin.input : (prior?.fibers[0]?.view.args ?? origin.input),
    {
      eventPath: [],
      at: loc(origin.rt.component.node),
      lineage: origin.element ? [origin.element] : [],
      providers: new Map(),
      boundaries: [],
      hidden: false,
      depth: 0,
    },
    origin.element,
    origin.wrapper ?? (origin.element?.type?.kind === "component" ? origin.element.type : undefined)
  )
}

export const rerenderTree = async (origin: RootEnvironment, prior: TreePath, dirty: ReadonlySet<string>): Promise<readonly Outcome<TreePath>[]> =>
  await chain(await buildPath(origin, prior, true, dirty), async (state, parts) => done(state, { ...parts, state, root: origin.rt, server: origin.server }))

export const replayTree = async (origin: RootEnvironment, replacements: ReadonlyMap<string, Value>, prior?: TreePath): Promise<readonly Outcome<TreePath>[]> => {
  const original = origin.rt.adapter
  const runtime: Runtime = {
    ...origin.rt,
    adapter: {
      ...original,
      member(rt, state, target, key, node) {
        const replacement = target.kind === "atom" ? replacements.get(`${target.id}.${key}`) : undefined
        return replacement ?? original?.member?.(rt, state, target, key, node)
      },
    },
  }
  const previousProps = prior?.fibers[0]?.view.args
  const configured = { ...origin, rt: runtime, ...(previousProps ? { input: previousProps } : {}) }
  return await chain(await buildPath(configured, prior, true), async (state, parts) => done(state, { ...parts, root: runtime, server: origin.server, state }))
}

export { exportedFunctions, sharedSourceTree, symbolicArgs } from "./source-tree"
