import type { CssSite } from "../../../extract/css/syntax"
import { DomNode, SHADOW, Unsupported, eventParents, label, relation, seq, type Incomplete, type Projection } from "./model"
import type { DomTree } from "./tree"
import { DomEvent, JsError, RecordValue, type Context, type Value } from "./values"

interface Registration {
  readonly id: number
  readonly site: CssSite
  readonly target: DomNode
  readonly event: string
  readonly callback: Value
  readonly once: boolean
  readonly capture: boolean
  removed: boolean
}

interface BoundaryObservation {
  readonly operation: string
  readonly boundary: DomNode
  readonly target: DomNode
  readonly inside: boolean
}

export interface DocumentDelivery {
  readonly key: string
  readonly site: CssSite
  readonly original: DomNode
  readonly target: DomNode
  readonly hosts: readonly DomNode[]
  readonly visiblePath: readonly DomNode[]
  readonly effects: readonly string[]
  readonly boundary: readonly BoundaryObservation[]
  readonly readsComposedPath: boolean
}

const option = (value: Value, name: string): boolean => (value instanceof RecordValue ? Boolean(value.fields.get(name)) : name === "capture" && Boolean(value))

export class DomEvents {
  readonly listeners: Registration[] = []
  readonly documentDeliveries: DocumentDelivery[] = []
  readonly active = new Set<DomEvent>()
  readonly dispatchStack: DomEvent[] = []
  private readonly observed = new WeakMap<DomEvent, { boundary: BoundaryObservation[]; readsComposedPath: boolean }>()
  nextDispatch = 0
  constructor(
    readonly tree: DomTree,
    readonly context: Context,
    readonly referenceRetarget: boolean
  ) {}

  add(target: DomNode, event: string, callback: Value, options: Value, site: CssSite): void {
    if (callback === null || callback === undefined) return
    if (options instanceof RecordValue && options.fields.has("signal") && options.fields.get("signal") !== undefined)
      throw new Unsupported(site, "An AbortSignal-bound listener requires signal and dispatch ordering.")
    const capture = option(options, "capture")
    if (this.listeners.some((item) => !item.removed && item.target === target && item.event === event && item.callback === callback && item.capture === capture)) return
    this.listeners.push({ id: this.listeners.length + 1, site, target, event, callback, once: option(options, "once"), capture, removed: false })
  }

  remove(target: DomNode, event: string, callback: Value, options: Value): void {
    const capture = option(options, "capture")
    const match = this.listeners.find((item) => !item.removed && item.target === target && item.event === event && item.callback === callback && item.capture === capture)
    if (match !== undefined) match.removed = true
  }

  async dispatch(event: DomEvent): Promise<boolean> {
    if (this.active.has(event)) throw new Unsupported(event.origin.site, "An event cannot be dispatched again while its dispatch is active.")
    const members = eventParents(event.origin, event.composed)
    const id = ++this.nextDispatch
    this.active.add(event)
    this.dispatchStack.push(event)
    try {
      const capture = [...members].reverse()
      for (const receiver of capture) {
        await this.deliver(id, event, members, receiver, true)
        if (event.stopped && receiver !== event.origin) return !event.defaultPrevented
        if (event.immediate) return !event.defaultPrevented
      }
      await this.deliver(id, event, members, event.origin, false)
      if (!event.stopped)
        for (const receiver of members.slice(1)) {
          const isHost = members[members.indexOf(receiver) - 1]?.kind === "shadow"
          if (event.bubbles || isHost) await this.deliver(id, event, members, receiver, false)
          if (event.stopped) break
        }
      return !event.defaultPrevented
    } finally {
      this.active.delete(event)
      this.dispatchStack.pop()
      event.receiver = undefined
      event.path = []
      event.phase = 0
    }
  }

  readPath(event: DomEvent): readonly DomNode[] {
    const state = this.observed.get(event)
    if (state !== undefined) state.readsComposedPath = true
    return event.path
  }

  boundary(operation: string, subject: Value, candidate: Value, inside: boolean): void {
    const event = this.dispatchStack.at(-1)
    if (event === undefined || event.type !== "click" || event.receiver !== this.tree.document || event.target !== candidate || !(subject instanceof DomNode)) return
    if (!eventParents(event.origin, true).includes(subject)) return
    this.observed.get(event)?.boundary.push({ operation, boundary: subject, target: event.target, inside })
  }

  referencePath(value: Value): readonly DomNode[] | undefined {
    if (!this.referenceRetarget) return undefined
    const event = this.dispatchStack.at(-1)
    if (event === undefined || event.type !== "click" || event.receiver !== this.tree.document || event.origin !== value) return undefined
    return event.path.includes(event.origin) ? event.path : undefined
  }

  referenceEquality(left: Value, right: Value): boolean {
    const containsHost = (value: Value, original: Value): boolean => {
      const path = this.referencePath(original)
      if (path === undefined || !(value instanceof DomNode)) return false
      const outermost = path.findLast((node) => node.kind === "shadow")
      return outermost?.host === value
    }
    return containsHost(left, right) || containsHost(right, left)
  }

  private async deliver(id: number, event: DomEvent, members: readonly DomNode[], receiver: DomNode, capture: boolean): Promise<void> {
    const index = members.indexOf(receiver)
    const shadowRoots = members.slice(0, index).filter((item) => item.kind === "shadow")
    const hosts = shadowRoots.flatMap((root) => (root.host === undefined ? [] : [root.host]))
    const adjusted = hosts.at(-1) ?? event.origin
    event.receiver = receiver
    event.target = this.referenceRetarget && receiver === this.tree.document && event.type === "click" ? event.origin : adjusted
    const closed = shadowRoots.findLast((root) => root.shadowMode === "closed")
    event.path = closed === undefined ? members : members.slice(members.indexOf(closed) + 1)
    event.phase = adjusted === receiver ? 2 : capture ? 1 : 3
    const ready = this.listeners.filter((item) => !item.removed && item.target === receiver && item.event === event.type && item.capture === capture)
    for (const item of ready) {
      if (item.removed) continue
      if (item.once) item.removed = true
      const start = this.tree.effects.length
      const relevant = receiver === this.tree.document && event.type === "click" && hosts.length > 0
      const observations = { boundary: [] as BoundaryObservation[], readsComposedPath: false }
      if (relevant) this.observed.set(event, observations)
      try {
        await this.context.invoke(item.callback, [event], item.site, receiver)
      } catch (error) {
        if (!(error instanceof JsError)) throw error
      } finally {
        this.observed.delete(event)
      }
      if (relevant) {
        this.documentDeliveries.push({
          key: `${id}:${item.id}`,
          site: item.site,
          original: event.origin,
          target: event.target,
          hosts,
          visiblePath: event.path,
          effects: this.tree.effects.slice(start),
          ...observations,
        })
      }
      if (event.immediate) return
    }
  }
}

export const inspectRetargeting = (actual: readonly DocumentDelivery[], reference: readonly DocumentDelivery[], rows: Projection[], issues: Incomplete[]): void => {
  const effects = new Map<string, number>()
  const encode = (values: readonly string[]): string =>
    seq(
      values.map((value) => {
        const id = effects.get(value) ?? effects.size + 1
        effects.set(value, id)
        return id
      })
    )
  for (const observed of actual) {
    const ideal = reference.find((item) => item.key === observed.key && item.original.id === observed.original.id)
    if (ideal === undefined) {
      issues.push({ ...observed.site, rule: SHADOW, reason: "Retargeting changed dispatch reachability before a comparable document listener action." })
      continue
    }
    if (!observed.readsComposedPath && observed.boundary.length === 0 && ideal.boundary.length === 0) continue
    if (
      observed.hosts.some((host) => host.shadow?.shadowMode === "closed") &&
      !observed.visiblePath.includes(observed.original) &&
      encode(observed.effects) !== encode(ideal.effects)
    ) {
      issues.push({
        ...observed.site,
        rule: SHADOW,
        reason: "The original node is hidden from the document by a closed shadow root; the listener needs an explicit host-level boundary contract.",
      })
      continue
    }
    rows.push({
      ...observed.site,
      rule: SHADOW,
      proposition: relation(
        "RetargetInvariant",
        observed.original.id,
        seq(observed.hosts.map((item) => item.id)),
        relation("ClickTrace", observed.target.id, encode(observed.effects)),
        relation("ClickTrace", ideal.target.id, encode(ideal.effects))
      ),
      property: "A document click listener has the same DOM effect under open Shadow DOM retargeting.",
      violation: "A document click listener changes DOM state because the browser retargets the internal click to the shadow host.",
      witness: {
        original: label(observed.original),
        target: label(observed.target),
        shadowHosts: observed.hosts.map(label),
        composedPath: observed.visiblePath.map(label),
        observedEffects: observed.effects,
        originalTargetEffects: ideal.effects,
        boundary: observed.boundary.map(({ operation, boundary, target, inside }) => ({ operation, boundary: label(boundary), target: label(target), inside })),
        pathBoundary: ideal.boundary.map(({ operation, boundary, target, inside }) => ({ operation, boundary: label(boundary), target: label(target), inside })),
      },
    })
  }
}
