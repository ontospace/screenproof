import type { Node } from "../../../lang/ts"
import { delay, exactBoundValue, intersectAll, reset, sampleZone, zeroZone, oneTimeUnit } from "../../../check/timing/exact-zone"
import { Boundary } from "../nav/model"
import type { Scheduler } from "../nav/schedule"
import { ACTIVATION, seq, term, type PolicySink, type SiteOf } from "./model"
import type { ActivationApi, ActivationOptions, Gate } from "./options"

type ActivationEvent =
  | { readonly type: "gesture" | "spend"; readonly time: number; readonly source: string }
  | {
      readonly type: "call"
      readonly api: ActivationApi
      readonly time: number
      readonly requires: boolean
      readonly consumes: boolean
      readonly eligible: boolean
      readonly source: ReturnType<SiteOf>
    }

const elapsedClock = new Set([2])
const activationClock = new Set([1])

/** Clocks run on the declared virtual host schedule. The elapsed clock is
 * reset before each scheduler advance; the age clock is reset only by input. */
class Clock {
  private zone = zeroZone(3)
  private time = 0

  update(now: number): void {
    if (now === this.time) return
    if (!Number.isSafeInteger(now) || now < this.time) throw new Boundary("The activation trace has an invalid elapsed time.")
    const increment = exactBoundValue(now - this.time)
    const next = intersectAll(delay(reset(this.zone, elapsedClock)), [
      { i: 2, j: 0, value: increment, strict: false },
      { i: 0, j: 2, value: -increment, strict: false },
    ])
    if (next === undefined) throw new Boundary("The activation timing constraints are inconsistent.")
    this.zone = next
    this.time = now
  }

  activate(now: number): void {
    this.update(now)
    this.zone = reset(this.zone, activationClock)
  }

  elapsed(now: number): number {
    this.update(now)
    const time = sampleZone(this.zone)[0]
    const result = Number(time)
    if (!Number.isSafeInteger(result) || result < 0) throw new Boundary("The declared host schedule needs an exact millisecond clock value.")
    return result
  }
}

const real = (value: number): string => {
  if (Number.isSafeInteger(value)) return `${value}.0`
  const units = exactBoundValue(value)
  let numerator = units
  let denominator = oneTimeUnit
  while ((numerator & 1n) === 0n && (denominator & 1n) === 0n) {
    numerator >>= 1n
    denominator >>= 1n
  }
  return `(${numerator}.0 / ${denominator}.0)`
}
const encodeEvent = (event: ActivationEvent): string =>
  event.type === "call" ? term("Use", real(event.time), event.requires, event.consumes, event.eligible) : term(event.type === "gesture" ? "Grant" : "Spend", real(event.time))

export class Activation {
  private readonly clock = new Clock()
  private readonly events: ActivationEvent[] = []
  private live = false
  private sticky = false

  constructor(
    private readonly queue: Scheduler,
    private readonly options: ActivationOptions,
    private readonly sink: PolicySink,
    private readonly site: SiteOf
  ) {}

  grant(source: string): void {
    const time = this.queue.now
    this.clock.activate(time)
    this.live = true
    this.sticky = true
    this.events.splice(0, this.events.length, { type: "gesture", time, source })
  }

  spend(source: string): void {
    this.live = false
    this.events.push({ type: "spend", time: this.queue.now, source })
  }

  get hasBeenActive(): boolean {
    return this.sticky
  }

  isActive(node: Node): boolean {
    if (!this.live) return false
    const duration = this.options.durationMs
    if (duration === undefined) throw new Boundary("Declare activationDurationMs for the browser profile before reading transient activation.", node)
    return this.clock.elapsed(this.queue.now) < duration
  }

  access(api: ActivationApi, node: Node, eligible = true, consume?: () => void, reachesGate = true): boolean {
    if (!reachesGate) return false
    const duration = this.options.durationMs
    const gate: Gate | undefined = this.options.gate[api] ?? (api === "showPicker" || api === "Element.requestFullscreen" ? "consumes" : undefined)
    if (gate === undefined) {
      this.sink.issue(ACTIVATION, node, `Declare the browser's activation gate for ${api}.`)
      throw new Boundary(`The browser's activation gate for ${api} is unavailable.`, node)
    }
    if (duration === undefined) {
      this.sink.issue(ACTIVATION, node, "Declare activationDurationMs for the selected browser profile.")
      if (gate === "permission") return eligible
      throw new Boundary("The selected browser's transient activation duration is unavailable.", node)
    }
    if (this.events.length >= 32) throw new Boundary("The activation history exceeded the 32-transition proof bound.", node)
    const time = this.queue.now
    const elapsed = this.clock.elapsed(time)
    const required = gate === "consumes" || gate === "requires"
    const used = gate === "consumes" || gate === "optional-consumption"
    const active = this.live && elapsed < duration
    this.sink.observe(
      ACTIVATION,
      node,
      api,
      term("ActivationConforms", seq(this.events.map(encodeEvent)), real(duration), real(time), real(elapsed), required),
      `${api} meets the selected browser's activation gate on the declared host schedule.`,
      `${api} reaches its activation gate without a live transient activation in this profile.`,
      {
        api,
        gate,
        durationMs: duration,
        elapsedMs: elapsed,
        atMs: time,
        eligible,
        transitions: this.events.slice(),
        scheduler: this.queue.trace.slice(),
      }
    )
    this.events.push({ type: "call", api, time, requires: required, consumes: used, eligible, source: this.site(node) })
    if (active && used && eligible) {
      this.live = false
      consume?.()
    }
    return (!required || active) && eligible
  }
}
