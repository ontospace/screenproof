import type { Node } from "../../../lang/ts"
import { Opaque } from "../storage/model"
import { ListValue, RecordValue, Scope, ScriptThrow, isScalar, scalar, string, truth, undef, type Realm, type Run, type Value } from "../storage/values"
import { LoopElement, field } from "./dom-values"
import { LoopOpaque, STARVE, type Site } from "./model"
import type { LoopVm } from "./vm"

interface MutationOptions {
  readonly attributes: boolean
  readonly childList: boolean
  readonly subtree: boolean
  readonly characterData: boolean
  readonly attributeOldValue: boolean
  readonly characterDataOldValue: boolean
  readonly attributeFilter?: readonly string[]
  readonly cause: number
}

type MutationKind = "attributes" | "childList" | "characterData"

interface Mutation {
  readonly kind: MutationKind
  readonly target: LoopElement
  readonly name?: string
  readonly old?: string
  readonly added?: readonly LoopElement[]
  readonly removed?: readonly LoopElement[]
}

interface MutationWork {
  readonly record: RecordValue
  readonly cause: number
  readonly registrar: number
}

export class MutationHandle extends RecordValue {
  readonly subscriptions = new Map<LoopElement, MutationOptions>()
  readonly transient = new Map<LoopElement, MutationOptions[]>()
  readonly records: MutationWork[] = []

  constructor(
    readonly callback: Value,
    readonly node: Node,
    readonly realm: Realm,
    readonly created: number
  ) {
    super("MutationObserver")
  }
}

interface ResizeObservation {
  readonly target: LoopElement
  readonly site: Site
  readonly cause: number
  last: readonly [number, number]
}

export class ResizeHandle extends RecordValue {
  readonly observations = new Map<LoopElement, ResizeObservation>()

  constructor(
    readonly callback: Value,
    readonly node: Node,
    readonly realm: Realm
  ) {
    super("ResizeObserver")
  }
}

export interface ResizeCheck {
  readonly site: Site
  readonly depth: number
  readonly shallowest: number
  readonly before: string
  readonly after: string
  readonly receiver: number
  readonly delivered: boolean
}

const dictionaryBool = (value: Value, key: string, node: Node): boolean => truth(field(value, key) ?? undef, node)
const sizeText = (size: readonly [number, number]): string => size.join("x")
const sameSize = (a: readonly [number, number], b: readonly [number, number]): boolean => a[0] === b[0] && a[1] === b[1]

const pixels = (raw: string | undefined): number | undefined => {
  if (raw === undefined) return undefined
  if (raw === "0") return 0
  if (!raw.endsWith("px")) return undefined
  const text = raw.slice(0, -2)
  const value = Number(text)
  return text !== "" && Number.isFinite(value) && value >= 0 ? value : undefined
}

const ancestors = (element: LoopElement): LoopElement[] => {
  const result: LoopElement[] = [element]
  let cursor = element.parent
  while (cursor instanceof LoopElement) {
    result.push(cursor)
    cursor = cursor.parent
  }
  return result
}

export class LoopObservers {
  readonly mutations: MutationHandle[] = []
  readonly resizes: ResizeHandle[] = []
  readonly resizeChecks: ResizeCheck[] = []
  private mutationQueued = false
  private readonly notify = new Set<MutationHandle>()
  private resizeCause = -1

  constructor(
    readonly vm: LoopVm,
    readonly stylesheet: boolean,
    readonly requestRender: (site: Site, registrar?: number) => void
  ) {}

  createMutation(callback: Value, node: Node, realm: Realm): MutationHandle {
    if (!this.vm.callable(callback)) throw new ScriptThrow(undefined, "TypeError", "MutationObserver callback must be callable.")
    const handle = new MutationHandle(callback, node, realm, this.mutations.length)
    this.mutations.push(handle)
    return handle
  }

  createResize(callback: Value, node: Node, realm: Realm): ResizeHandle {
    if (!this.vm.callable(callback)) throw new ScriptThrow(undefined, "TypeError", "ResizeObserver callback must be callable.")
    const handle = new ResizeHandle(callback, node, realm)
    this.resizes.push(handle)
    return handle
  }

  observeMutation(handle: MutationHandle, target: LoopElement, value: Value, node: Node): void {
    if (!(value instanceof RecordValue)) throw new ScriptThrow(undefined, "TypeError", "MutationObserver options must select a mutation type.")
    const attributeOldValue = dictionaryBool(value, "attributeOldValue", node)
    const characterDataOldValue = dictionaryBool(value, "characterDataOldValue", node)
    const filter = field(value, "attributeFilter")
    if (filter !== undefined && !(filter instanceof ListValue)) throw new Opaque(node, "MutationObserver attribute filters require a known list.")
    const attributeFilter = filter?.elements.map((item) => string(item, node))
    const explicitAttributes = field(value, "attributes")
    const explicitCharacterData = field(value, "characterData")
    const attributes = explicitAttributes === undefined ? attributeOldValue || attributeFilter !== undefined : truth(explicitAttributes, node)
    const characterData = explicitCharacterData === undefined ? characterDataOldValue : truth(explicitCharacterData, node)
    const childList = dictionaryBool(value, "childList", node)
    if ((!attributes && !characterData && !childList) || (!attributes && (attributeOldValue || attributeFilter !== undefined)) || (!characterData && characterDataOldValue))
      throw new ScriptThrow(undefined, "TypeError", "Inconsistent MutationObserver options.")
    const previous = handle.subscriptions.get(target)
    handle.subscriptions.set(target, {
      attributes,
      characterData,
      childList,
      attributeOldValue,
      characterDataOldValue,
      attributeFilter,
      subtree: dictionaryBool(value, "subtree", node),
      cause: this.vm.loop.cause,
    })
    for (const [detached, options] of handle.transient) {
      const retained = options.filter((item) => item !== previous)
      if (retained.length === 0) handle.transient.delete(detached)
      else handle.transient.set(detached, retained)
    }
  }

  disconnectMutation(handle: MutationHandle): void {
    handle.subscriptions.clear()
    handle.transient.clear()
    handle.records.splice(0)
  }

  preserveSubtree(target: LoopElement, removed: LoopElement): void {
    const owners = ancestors(target)
    for (const handle of this.mutations) {
      const options = owners
        .flatMap((owner) => [...(handle.subscriptions.has(owner) ? [handle.subscriptions.get(owner)!] : []), ...(handle.transient.get(owner) ?? [])])
        .filter((item) => item.subtree)
      if (options.length > 0) {
        handle.transient.set(removed, options)
        this.notify.add(handle)
      }
    }
  }

  async *deliverMutations(): Run<void> {
    this.mutationQueued = false
    const active = [...this.notify].sort((a, b) => a.created - b.created)
    this.notify.clear()
    for (const handle of active) {
      const rows = handle.records.splice(0)
      handle.transient.clear()
      if (rows.length === 0) continue
      const site = this.vm.site(handle.node)
      let parent = -1
      for (const row of rows) {
        const source = this.vm.loop.addCause("Observed DOM mutation", [row.registrar, row.cause], site)
        parent = parent < 0 ? source : this.vm.loop.addCause("Coalesced mutation notifications", [parent, source], site)
      }
      yield* this.vm.loop.withCause(
        "Deliver MutationObserver records",
        site,
        parent,
        async function* (this: LoopObservers) {
          const { vm } = this
          vm.loop.mark("deliver mutation records", site, { count: rows.length })
          yield* this.call(handle.callback, [new ListValue(rows.map(({ record }) => record)), handle], handle, handle.node, handle.realm)
        }.bind(this)
      )
    }
  }

  mutation(change: Mutation): void {
    const parents = ancestors(change.target)
    for (const handle of this.mutations) {
      const matching = parents.flatMap((element, index) =>
        [...(handle.subscriptions.has(element) ? [handle.subscriptions.get(element)!] : []), ...(handle.transient.get(element) ?? [])].filter(
          (options) =>
            (index === 0 || options.subtree) &&
            options[change.kind] &&
            (change.kind !== "attributes" || options.attributeFilter === undefined || options.attributeFilter.includes(change.name!))
        )
      )
      if (matching.length === 0) continue
      const record = new RecordValue("MutationRecord")
      record.setProperty("type", scalar(change.kind))
      record.setProperty("target", change.target)
      record.setProperty("attributeName", scalar(change.name ?? null))
      record.setProperty("attributeNamespace", scalar(null))
      const old = change.kind === "attributes" ? "attributeOldValue" : "characterDataOldValue"
      record.setProperty("oldValue", scalar(matching.some((options) => options[old]) ? (change.old ?? null) : null))
      record.setProperty("addedNodes", new ListValue([...(change.added ?? [])]))
      record.setProperty("removedNodes", new ListValue([...(change.removed ?? [])]))
      let registrar = -1
      for (const options of matching) registrar = registrar < 0 ? options.cause : this.vm.loop.addCause("Coalesced observation subscriptions", [registrar, options.cause])
      handle.records.push({ record, cause: this.vm.loop.cause, registrar })
      this.notify.add(handle)
    }
    if (this.notify.size === 0 || this.mutationQueued) return
    this.mutationQueued = true
    const first = this.notify.values().next().value!
    const site = this.vm.site(first.node)
    this.vm.loop.enqueue(first.realm, "Microtask", "Notify mutation observers", () => this.deliverMutations(), { site, signature: () => ["notify mutation observers"] })
  }

  observeResize(handle: ResizeHandle, target: LoopElement, value: Value, node: Node): void {
    const box = field(value, "box")
    if (box !== undefined && (!isScalar(box) || box.raw !== "content-box")) throw new LoopOpaque(node, "Resize delivery requires a supported content box.", STARVE)
    if (handle.observations.has(target)) return
    this.size(target, node)
    const site = this.vm.site(node)
    handle.observations.set(target, { target, site, last: [0, 0], cause: this.vm.loop.cause })
    this.requestRender(site)
  }

  size(target: LoopElement, node: Node): readonly [number, number] {
    if (!target.linked || ancestors(target).some((element) => element.attrs.has("hidden") || element.style.declarations.get("display") === "none")) return [0, 0]
    const unsupportedStyle = ["max-width", "min-width", "max-height", "min-height", "aspect-ratio", "box-sizing", "transform", "writing-mode", "overflow"]
    if (this.stylesheet || ancestors(target).some((element) => unsupportedStyle.some((key) => element.style.declarations.has(key)))) {
      throw new LoopOpaque(node, "Resize delivery needs computed styles or box tree behavior outside the fixed-pixel projection.", STARVE)
    }
    if (!["div", "section", "main", "article", "aside", "header", "footer"].includes(target.tag) && target.style.declarations.get("display") !== "block")
      throw new LoopOpaque(node, "The observed element is outside the supported fixed block layout.", STARVE)
    if (ancestors(target).some((element) => ["flex", "grid", "contents", "inline"].includes(element.style.declarations.get("display") ?? "")))
      throw new LoopOpaque(node, "Resize delivery requires a normal-flow fixed block.", STARVE)
    const width = pixels(target.style.declarations.get("width"))
    const height = pixels(target.style.declarations.get("height"))
    if (width === undefined || height === undefined) throw new LoopOpaque(node, "Resize delivery needs fixed pixel width and height.", STARVE)
    return [width, height]
  }

  resized(target: LoopElement): void {
    if (!this.resizes.some((observer) => [...observer.observations.keys()].some((ref) => ancestors(ref).includes(target)))) return
    this.resizeCause = this.vm.loop.cause
    const observer = this.resizes.find((handle) => handle.observations.size > 0)!
    this.requestRender(this.vm.site(observer.node), this.resizeCause)
  }

  async *deliverResize(): Run<void> {
    let shallowest = 0
    // Each delivery advances past a deeper observed target. A changed
    // shallower target is skipped and diagnosed for this render update.
    for (;;) {
      const groups = this.resizes.map((handle) => ({
        handle,
        active: [...handle.observations.values()].flatMap((observation) => {
          const size = this.size(observation.target, handle.node)
          return sameSize(observation.last, size) ? [] : [{ observation, size }]
        }),
      }))
      const deliverable = groups.flatMap(({ active }) => active.filter(({ observation }) => observation.target.depth > shallowest))
      if (deliverable.length === 0) {
        for (const { active } of groups)
          for (const { observation, size } of active) {
            const depth = observation.target.depth
            this.resizeChecks.push({
              site: observation.site,
              shallowest,
              depth,
              before: sizeText(observation.last),
              after: sizeText(size),
              receiver: observation.target.id,
              delivered: false,
            })
            this.vm.loop.mark("resize loop skipped a changed observation", observation.site, { depth, shallowest, target: observation.target.id })
            this.requestRender(observation.site, this.resizeCause)
          }
        return
      }
      const oldLimit = shallowest
      shallowest = Math.min(...deliverable.map(({ observation }) => observation.target.depth))
      for (const { handle, active } of groups) {
        const entries: Value[] = []
        let parent = this.resizeCause
        for (const { observation, size } of active) {
          if (observation.target.depth <= oldLimit) continue
          const [width, height] = size
          this.resizeChecks.push({
            site: observation.site,
            shallowest: oldLimit,
            depth: observation.target.depth,
            before: sizeText(observation.last),
            after: sizeText(size),
            receiver: observation.target.id,
            delivered: true,
          })
          observation.last = size
          parent = this.vm.loop.addCause("Resize observation contributor", [parent, observation.cause], observation.site)
          const entry = new RecordValue("ResizeObserverEntry")
          const bounds = new RecordValue("DOMRectReadOnly")
          bounds.setProperty("width", scalar(width))
          bounds.setProperty("height", scalar(height))
          const box = new RecordValue("ResizeObserverSize")
          box.setProperty("inlineSize", scalar(width))
          box.setProperty("blockSize", scalar(height))
          entry.setProperty("target", observation.target)
          entry.setProperty("contentRect", bounds)
          entry.setProperty("contentBoxSize", new ListValue([box]))
          entries.push(entry)
        }
        if (entries.length === 0) continue
        yield* this.vm.loop.withCause(
          "Deliver resize observations",
          this.vm.site(handle.node),
          parent,
          async function* (this: LoopObservers) {
            yield* this.call(handle.callback, [new ListValue(entries), handle], handle, handle.node, handle.realm)
            await this.vm.loop.callbackCheckpoint(handle.realm)
          }.bind(this)
        )
        if (this.vm.loop.stopped) return
      }
    }
  }

  async *call(callback: Value, args: readonly Value[], receiver: Value, node: Node, realm: Realm): Run<void> {
    try {
      yield* this.vm.invoke(callback, args, receiver, node, this.vm.frame(realm, new Scope()))
    } catch (error) {
      if (!(error instanceof ScriptThrow)) throw error
      this.vm.loop.mark("observer callback threw", this.vm.site(node), { name: error.name })
    }
  }

  fingerprint(value: object): readonly unknown[] | undefined {
    if (value instanceof MutationHandle) {
      const options = (item: MutationOptions): readonly unknown[] => [
        item.attributes,
        item.characterData,
        item.subtree,
        item.childList,
        item.attributeOldValue,
        item.characterDataOldValue,
        item.attributeFilter,
      ]
      return [
        value.created,
        value.callback,
        [...value.subscriptions].map(([target, opts]) => [target, options(opts)]),
        [...value.transient].map(([target, opts]) => [target, opts.map(options)]),
        value.records.map(({ record }) => record),
        this.notify.has(value),
      ]
    }
    if (value instanceof ResizeHandle) return [value.callback, [...value.observations.values()].map(({ target, last }) => [target, last])]
    return undefined
  }
}
