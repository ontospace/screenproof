import type { Node } from "../../../lang/ts"
import type { DOM } from "./dom"
import { Boundary, location } from "./model"
import { Native, RecordValue, type Value } from "./values"
import { isCallable, type VM } from "./vm"

interface Slot {
  readonly kind: string
  value?: Value
  set?: Native
  callback?: Value
  deps?: readonly Value[]
  cleanup?: Value
}

interface RenderRoot {
  readonly component: Value
  readonly props: readonly Value[]
  readonly node: Node
  readonly slots: Slot[]
  readonly key: string
  cursor: number
  commit: number
  queued: boolean
}

const hooks = new Set(["useState", "useEffect", "useLayoutEffect", "useRef", "useMemo", "useCallback"])

export class RenderModel {
  private readonly roots: RenderRoot[] = []
  private current: RenderRoot | undefined

  constructor(
    readonly vm: VM,
    readonly dom: DOM,
    readonly afterMount: () => void
  ) {}

  hook(name: string): Native | undefined {
    return hooks.has(name) ? new Native(`React.${name}`, async (args, node) => await this.use(name, args, node)) : undefined
  }

  private async effect(root: RenderRoot, slot: Slot, index: number, node: Node): Promise<void> {
    if (!isCallable(slot.callback)) throw new Boundary("React effect callback is not a resolved local function.", node)
    const { schedule } = this.vm
    if (isCallable(slot.cleanup)) await this.vm.invoke(slot.cleanup, [], node)
    const owner = `${root.key}#${index}`
    slot.cleanup = await schedule.within({ ...schedule.context, effect: owner, commit: root.commit }, async () => await this.vm.invoke(slot.callback, [], node))
    if (slot.cleanup !== undefined && !isCallable(slot.cleanup)) throw new Boundary("The React effect does not return a modeled cleanup function.", node)
  }

  private async use(name: string, args: readonly Value[], node: Node): Promise<Value> {
    const root = this.current
    if (root === undefined) throw new Boundary("A React hook has no mounted component in the current projection.", node)
    const index = root.cursor++
    const first = root.slots[index] === undefined
    const slot = root.slots[index] ?? { kind: name }
    if (slot.kind !== name) throw new Boundary("The React hook order changes between commits.", node)
    root.slots[index] = slot
    const initial = args[0]
    if (name === "useState") {
      if (first) {
        slot.value = isCallable(initial) ? await this.vm.invoke(initial, [], node) : initial
        slot.set = new Native("React state dispatch", async ([proposed], at) => {
          if (this.current !== undefined) throw new Boundary("State updates during render are outside the committed effect model.", at)
          const value = isCallable(proposed) ? await this.vm.invoke(proposed, [slot.value], at) : proposed
          if (Object.is(value, slot.value)) return undefined
          slot.value = value
          if (!root.queued) {
            root.queued = true
            this.vm.schedule.task("react", 0, "React state commit", async () => await this.render(root), this.vm.schedule.context)
          }
          return undefined
        })
      }
      return [slot.value, slot.set]
    }
    if (name === "useRef") {
      if (first) {
        const ref = new RecordValue()
        ref.fields.set("current", initial)
        slot.value = ref
      }
      return slot.value
    }
    const previous = slot.deps
    const deps = args[1]
    if (deps !== undefined && !Array.isArray(deps)) throw new Boundary("React dependencies need a resolved array.", node)
    if (previous !== undefined && deps !== undefined && previous.length !== deps.length) throw new Boundary("React dependencies change length between commits.", node)
    const changed = first || deps === undefined || previous === undefined || deps.some((value, position) => !Object.is(value, previous[position]))
    if (deps !== undefined) slot.deps = [...deps]
    if (name === "useMemo" || name === "useCallback") {
      if (changed) slot.value = name === "useMemo" ? await this.vm.invoke(initial, [], node) : initial
      return slot.value
    }
    if (changed) slot.callback = initial
    else delete slot.callback
    return undefined
  }

  async mount(component: Value, props: readonly Value[], node: Node): Promise<void> {
    const root = { component, props, node, slots: [], key: location(this.vm.site(node)), cursor: 0, commit: 0, queued: false }
    this.roots.push(root)
    await this.render(root)
  }

  private async render(root: RenderRoot): Promise<void> {
    if (root.commit >= 4) throw new Boundary("The React projection stopped after four successive commits.", root.node)
    root.commit += 1
    root.cursor = 0
    root.queued = false
    const previous = this.current
    this.current = root
    try {
      const result = await this.vm.invoke(root.component, root.props, root.node)
      await this.dom.mount(result, root.key)
    } finally {
      this.current = previous
    }
    if (root.cursor !== root.slots.length) throw new Boundary("A React render skipped a previously active hook.", root.node)
    const effects = root.slots.flatMap((slot, index) => (slot.callback === undefined ? [] : [{ slot, index }]))
    for (const { slot, index } of effects.filter(({ slot }) => slot.kind === "useLayoutEffect")) await this.effect(root, slot, index, root.node)
    for (const { slot, index } of effects.filter(({ slot }) => slot.kind === "useEffect"))
      this.vm.schedule.task("react", 0, "React passive effect", async () => await this.effect(root, slot, index, root.node))
    this.afterMount()
  }

  async cleanup(): Promise<void> {
    for (const root of this.roots) {
      for (const slot of root.slots) if (isCallable(slot.cleanup)) await this.vm.invoke(slot.cleanup, [], root.node)
    }
  }
}
