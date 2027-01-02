import type { Node } from "../../lang/ts"
import { FOCUS_BODY, FOCUS_BROWSER } from "../../check/focus/lifecycle"
import { active, browserBoundary, isInside, reachableHost, tabOrder } from "./dom"
import { callHandler, dispatch } from "./events"
import { makeRuntime, sameDeps, sameValue, type Memo } from "./execute"
import {
  cloneStore,
  emptyStore,
  emptyView,
  eventFor,
  FocusUnsupported,
  host,
  is,
  type Effect,
  type Listener,
  type Overlay,
  type Runtime,
  type Store,
  type Value,
  type View,
} from "./runtime"
import type { DataflowProgram } from "../../verify/ts-dataflow"

export interface Snapshot {
  readonly state: Store
  readonly view: View
  readonly cleanups: ReadonlyMap<string, Value>
  readonly listeners: readonly Listener[]
  readonly memos: ReadonlyMap<string, Memo>
  readonly globals: ReadonlyMap<import("../../lang/ts").Symbol, Value>
}
export const emptySnapshot = (): Snapshot => ({
  state: emptyStore(),
  view: emptyView(),
  cleanups: new Map(),
  listeners: [],
  memos: new Map(),
  globals: new Map(),
})

export interface Renderer {
  readonly program: DataflowProgram
  readonly at: Node
  readonly render: (rt: Runtime) => Promise<void>
  readonly initialize?: (rt: Runtime) => Promise<void>
}

export class FocusCommit {
  readonly state: Store
  readonly cleanups: Map<string, Value>
  readonly listeners: Listener[]
  readonly memos: Map<string, Memo>
  readonly globals: Runtime["globals"]
  readonly pending = new Map<string, Value>()
  readonly microtasks: (() => Promise<unknown>)[] = []
  readonly browserTasks: (() => Promise<unknown>)[] = []
  readonly focusMoves: { readonly state: Store; readonly view: View }[] = []
  view: View

  constructor(
    readonly source: Renderer,
    before: Snapshot,
    readonly budget: Runtime["budget"]
  ) {
    this.state = cloneStore(before.state)
    this.view = before.view
    this.cleanups = new Map(before.cleanups)
    this.listeners = [...before.listeners]
    this.memos = new Map(before.memos)
    this.globals = new Map(before.globals)
  }

  runtime(phase: Runtime["phase"], view = this.view): Runtime {
    return makeRuntime({
      program: this.source.program,
      view,
      phase,
      state: this.state,
      budget: this.budget,
      memos: this.memos,
      pending: this.pending,
      globals: this.globals,
      ...(phase === "render"
        ? {}
        : {
            focus: async (id: string) => await this.focus(id),
            blur: async (id: string, at: Node) => await this.blur(id, at),
            open: async (id: string, mode: "modal" | "nonmodal", at: Node) => await this.show(id, mode, at),
            close: async (id: string, request: boolean, at: Node) => await this.close(id, request, at),
            listen: async (item: Listener, add: boolean, at: Node) => this.listener(item, add, at),
            scheduleState: async () => void this.microtasks.push(async () => await this.flushState()),
            queueMicrotask: async (callback: Value, at: Node) => {
              if (!is(callback, "closure") && !is(callback, "call")) throw new FocusUnsupported(at, "Cannot resolve the queued focus microtask.")
              this.microtasks.push(async () => await this.runtime("commit").call(callback, [], at))
            },
          }),
    })
  }

  snapshot(): Snapshot {
    return { state: this.state, view: this.view, cleanups: this.cleanups, listeners: this.listeners, memos: this.memos, globals: this.globals }
  }

  async settle(initial = false): Promise<Snapshot> {
    if (initial) {
      await this.source.initialize?.(this.runtime("module"))
      await this.commit()
    }
    let count = 0
    while (this.microtasks.length > 0 || this.browserTasks.length > 0) {
      if (++count > 20) throw new FocusUnsupported(this.source.at, "Dialog rendering or deferred focus updates did not settle after 20 updates.")
      const next = this.microtasks.shift() ?? this.browserTasks.shift()
      await next?.()
    }
    return this.snapshot()
  }

  private async flushState(): Promise<void> {
    const updates = [...this.pending]
    this.pending.clear()
    let changed = false
    for (const [id, value] of updates) {
      if (!this.state.hooks.has(id) || Object.is(this.state.hooks.get(id), value)) continue
      if (value !== null && typeof value === "object") throw new FocusUnsupported(this.source.at, "A focus-relevant state update is not a finite primitive value.")
      this.state.hooks.set(id, value)
      changed = true
    }
    if (changed) await this.commit()
  }

  private listener(item: Listener, add: boolean, at: Node): void {
    if (this.listeners.length > 48) throw new FocusUnsupported(at, "The dialog registers more than 48 live DOM listeners.")
    const match = this.listeners.findIndex(
      (existing) => existing.target === item.target && existing.event === item.event && existing.capture === item.capture && sameValue(existing.callback, item.callback)
    )
    if (add && match === -1) this.listeners.push(item)
    if (!add && match !== -1) this.listeners.splice(match, 1)
  }

  private async blur(id: string, at: Node): Promise<void> {
    if (this.state.focus !== id) return
    const boundary = browserBoundary(this.view, this.state)
    if (boundary && boundary.driver !== "html") throw new FocusUnsupported(at, "A programmatic blur invokes library-specific focus recovery.")
    await this.focus(FOCUS_BODY, true)
  }

  private async focus(requested: string, blur = false): Promise<void> {
    this.budget.tick()
    if (requested === this.state.focus) return
    const boundary = browserBoundary(this.view, this.state)
    const item = this.view.hosts.get(requested)
    if (requested !== FOCUS_BODY && requested !== FOCUS_BROWSER && (!item || !item.focusable || !reachableHost(this.view, this.state, item))) return
    if (!blur && requested === FOCUS_BODY && boundary?.driver !== "native" && boundary !== undefined) return
    if (requested === FOCUS_BROWSER && boundary !== undefined && boundary.driver !== "html") return
    const before = this.state.focus
    this.state.focus = requested
    this.focusMoves.push({ state: cloneStore(this.state), view: this.view })
    const prev = this.view.hosts.get(before)
    const rt = this.runtime("commit")
    if (prev) await dispatch(rt, this.listeners, "onBlur", { ...eventFor(prev.id), relatedTarget: host(requested) }, prev.at)
    if (item && this.state.focus === requested) await dispatch(rt, this.listeners, "onFocus", { ...eventFor(item.id), relatedTarget: host(before) }, item.at)
  }

  private async nativeInitial(overlay: Overlay): Promise<void> {
    const root = this.view.hosts.get(overlay.root)
    if (!root) return
    if (overlay.driver === "native") {
      this.state.focus = FOCUS_BODY
      this.browserTasks.push(async () => await callHandler(this.runtime("commit"), overlay.attrs.get("onShow"), [eventFor(overlay.root)], root.at))
      return
    }
    const rt = this.runtime("commit")
    const controls = tabOrder(this.view, this.state).filter((node) => isInside(this.view, node.id, overlay.id))
    if (overlay.driver === "radix" || overlay.driver === "alert") {
      if (isInside(this.view, this.state.focus, overlay.id)) return
      const event = eventFor(overlay.root)
      await callHandler(rt, overlay.attrs.get("onOpenAutoFocus"), [event], root.at)
      if (event.prevented) return
      const cancel = controls.find((item) => item.rolePart === "Cancel")
      if (overlay.driver === "alert") {
        if (cancel) await this.focus(cancel.id)
        return
      }
      await this.focus(controls.find((item) => item.tag !== "a")?.id ?? overlay.root)
      return
    }
    const requested = overlay.attrs.get("initialFocus")
    if (overlay.driver === "headless" && is(requested, "ref")) {
      const target = this.state.refs.get(requested.id)
      if (is(target, "host")) {
        await this.focus(target.id)
        return
      }
    }
    const auto = [...this.view.hosts.values()].find(
      (node) =>
        node.focusable &&
        reachableHost(this.view, this.state, node) &&
        isInside(this.view, node.id, overlay.id) &&
        (node.attrs.has("autofocus") || (overlay.driver === "headless" && node.attrs.has("data-autofocus")))
    )
    // React applies autoFocus on commit to supported host controls. It does not set an HTML autofocus attribute during client rendering.
    await this.focus(auto?.id ?? (overlay.driver === "headless" ? overlay.root : (controls[0]?.id ?? overlay.root)))
  }

  private async show(id: string, mode: "modal" | "nonmodal", at: Node): Promise<void> {
    const item = this.view.overlays.get(id)
    if (!item || item.driver !== "html") throw new FocusUnsupported(at, "show() or showModal() does not resolve to a mounted HTML dialog.")
    if (active(this.view, this.state, item)) {
      if ((this.state.dialogs.get(id)?.mode ?? "nonmodal") === mode) return
      throw new FocusUnsupported(at, "An already-open dialog cannot switch between show() and showModal().")
    }
    const opener = this.state.focus
    this.state.closedDialogs.delete(id)
    this.state.dialogs.set(id, { mode, opener })
    this.state.openers.set(id, opener)
    this.state.activation.push(id)
    await this.nativeInitial(item)
  }

  private async close(id: string, request: boolean, at: Node): Promise<void> {
    const item = this.view.overlays.get(id)
    if (!item || item.driver !== "html") throw new FocusUnsupported(at, "close() or requestClose() does not resolve to a mounted HTML dialog.")
    if (!active(this.view, this.state, item)) return
    const rt = this.runtime("commit")
    if (request) {
      const cancel = eventFor(id)
      await dispatch(rt, this.listeners, "onCancel", cancel, at, false)
      if (cancel.prevented || !active(this.view, this.state, item)) return
    }
    const prior = this.state.dialogs.get(id)
    const inside = isInside(this.view, this.state.focus, id)
    this.state.dialogs.delete(id)
    this.state.closedDialogs.add(id)
    this.deactivate(id)
    if (inside) this.state.focus = FOCUS_BODY
    if (prior && (inside || prior.mode === "modal")) await this.focus(prior.opener)
    // The HTML close event is queued after the close and its focus restoration.
    this.browserTasks.push(async () => {
      if (!this.view.hosts.has(id)) return
      await dispatch(this.runtime("commit"), this.listeners, "onClose", eventFor(id), at, false)
    })
  }

  private deactivate(id: string): void {
    this.state.openers.delete(id)
    const index = this.state.activation.indexOf(id)
    if (index >= 0) this.state.activation.splice(index, 1)
  }

  private async restore(overlay: Overlay, opener: string, previous: View): Promise<void> {
    const rt = this.runtime("commit")
    const at = previous.hosts.get(overlay.root)?.at ?? this.source.at
    if (overlay.driver === "radix" || overlay.driver === "alert") {
      const event = eventFor(overlay.root)
      await callHandler(rt, overlay.attrs.get("onCloseAutoFocus"), [event], at)
      if (!event.prevented && overlay.trigger !== undefined) await this.focus(overlay.trigger)
    } else if (overlay.driver === "headless") await this.focus(opener)
  }

  private async runEffects(previous: View, phase: Effect["phase"]): Promise<void> {
    const rt = this.runtime("commit")
    for (const [id, old] of previous.effects) {
      if (old.phase !== phase) continue
      const next = this.view.effects.get(id)
      if (next && sameDeps(old.deps, next.deps)) continue
      const cleanup = this.cleanups.get(id)
      this.cleanups.delete(id)
      await callHandler(rt, cleanup, [], old.at)
    }
    for (const [id, next] of this.view.effects) {
      if (next.phase !== phase) continue
      const old = previous.effects.get(id)
      if (old && sameDeps(old.deps, next.deps)) continue
      const cleanup = await rt.call(next.callback, [], next.at)
      if (cleanup !== undefined && !is(cleanup, "closure") && !is(cleanup, "call"))
        throw new FocusUnsupported(next.at, "A focus effect does not return a usable cleanup or undefined.")
      if (cleanup) this.cleanups.set(id, cleanup)
    }
  }

  private async commit(): Promise<void> {
    this.budget.tick()
    const previous = this.view
    const next = emptyView()
    await this.source.render(this.runtime("render", next))
    for (const instance of previous.instances) {
      if (!next.instances.has(instance)) continue
      const oldOrder = previous.hookOrder.get(instance) ?? []
      const newOrder = next.hookOrder.get(instance) ?? []
      if (oldOrder.length !== newOrder.length || oldOrder.some((id, index) => id !== newOrder[index])) {
        throw new FocusUnsupported(this.source.at, "React hook order changes across reachable dialog renders.")
      }
    }
    this.view = next
    const rt = this.runtime("commit")
    const closing: { overlay: Overlay; opener: string }[] = []
    const focusBefore = this.state.focus
    for (const id of new Set([...this.state.dialogs.keys(), ...this.state.closedDialogs])) {
      if (previous.overlays.get(id)?.active !== next.overlays.get(id)?.active || !next.overlays.has(id)) {
        this.state.dialogs.delete(id)
        this.state.closedDialogs.delete(id)
      }
    }
    for (const id of [...this.state.activation].reverse()) {
      const opening = next.overlays.get(id)
      if (!opening || !active(next, this.state, opening)) {
        const overlay = previous.overlays.get(id)
        if (overlay) closing.push({ overlay, opener: this.state.openers.get(id) ?? FOCUS_BODY })
        this.deactivate(id)
      }
    }
    for (const [ref, id] of previous.bindings) if (next.bindings.get(ref) !== id) this.state.refs.set(ref, null)
    for (const [id, cb] of previous.refCallbacks) {
      if (!sameValue(next.refCallbacks.get(id)?.value, cb.value)) {
        const result = await rt.call(cb.value, [null], cb.at)
        if (is(result, "closure") || is(result, "call")) throw new FocusUnsupported(cb.at, "React 19 callback-ref cleanup functions require a separate lifecycle model.")
      }
    }
    for (const [ref, id] of next.bindings) if (previous.bindings.get(ref) !== id) this.state.refs.set(ref, host(id))
    for (const [id, cb] of next.refCallbacks) {
      if (!sameValue(previous.refCallbacks.get(id)?.value, cb.value)) {
        const result = await rt.call(cb.value, [host(id)], cb.at)
        if (is(result, "closure") || is(result, "call")) throw new FocusUnsupported(cb.at, "React 19 callback-ref cleanup functions require a separate lifecycle model.")
      }
    }
    const focused = next.hosts.get(this.state.focus)
    if (this.state.focus !== FOCUS_BROWSER && (!focused || !focused.focusable || !reachableHost(next, this.state, focused))) this.state.focus = FOCUS_BODY
    for (const { overlay, opener } of closing) await this.restore(overlay, opener, previous)
    for (const overlay of next.overlays.values()) {
      if (this.state.activation.includes(overlay.id) || !active(next, this.state, overlay)) continue
      this.state.openers.set(overlay.id, this.state.focus === FOCUS_BODY ? focusBefore : this.state.focus)
      this.state.activation.push(overlay.id)
      if (overlay.driver !== "aria" && overlay.driver !== "html") await this.nativeInitial(overlay)
    }
    for (const item of next.hosts.values()) {
      if (!previous.hosts.has(item.id) && Boolean(item.attrs.get("autoFocus")) && new Set(["button", "input", "select", "textarea"]).has(item.tag) && item.family === "dom")
        await this.focus(item.id)
    }
    await this.runEffects(previous, "layout")
    await this.runEffects(previous, "passive")
    for (const id of this.state.checked.keys()) if (!next.hosts.has(id)) this.state.checked.delete(id)
    for (const [id] of previous.compounds) {
      if (!next.compounds.has(id)) this.state.hooks.delete(`${id}:radix-open`)
    }
    for (const id of [...this.state.hooks.keys(), ...this.state.refs.keys(), ...this.memos.keys()]) {
      const owner = id.split("::hook:")[0]!
      if (owner !== id && !next.instances.has(owner)) {
        this.state.hooks.delete(id)
        this.state.refs.delete(id)
        this.memos.delete(id)
      }
    }
  }
}
