import type { AriaLiveFinding, AriaLivePoliteness, AriaLivePolicy, AriaLiveTransition } from "./index"

// Durations are decimal milliseconds. Give every finite input its exact
// integer representation on a common scale before adding or comparing.
const decimal = (n: number) => {
  if (!Number.isFinite(n)) throw new TypeError("Every timestamp and duration must be finite.")
  const [mantissa, exponent] = n.toString().split("e")
  const [whole, fraction = ""] = mantissa!.split(".")
  return { coefficient: BigInt(whole! + fraction), digits: fraction.length - Number(exponent ?? 0) }
}
export const clock = (times: readonly number[], p: AriaLivePolicy) => {
  const lead = p.minPreMountLeadMs ?? 16,
    linger = p.minPostAnnouncePersistMs ?? 50
  const window = p.windowMs ?? 1000,
    dedupe = p.dedupeWindowMs ?? 1000
  const count = p.maxAnnouncementsPerWindow ?? 3,
    interrupts = p.maxAssertivePerWindow ?? 2
  if ([lead, linger, dedupe].some((n) => n < 0) || window <= 0 || [count, interrupts].some((n) => !Number.isSafeInteger(n) || n < 0))
    throw new RangeError("Invalid live-region persistence, rate or deduplication threshold.")
  let digits = 0
  for (const n of [lead, linger, window, dedupe, ...times]) digits = Math.max(digits, decimal(n).digits)
  const scale = (n: number) => {
    const parts = decimal(n)
    return parts.coefficient * 10n ** BigInt(digits - parts.digits)
  }
  const ms = (time: bigint) => Number(String(time) + "e-" + digits)
  return { scale, ms, lead: scale(lead), linger: scale(linger), window: scale(window), dedupe: scale(dedupe), count, interrupts, off: p.disallowOffAnnounce ?? true }
}
export type Clock = ReturnType<typeof clock>
interface Region {
  readonly mounted?: bigint
  readonly ever: boolean
  readonly mode: AriaLivePoliteness
  readonly last?: bigint
  readonly calls: readonly bigint[]
  readonly messages: ReadonlyMap<string, bigint>
}
export interface Monitor {
  readonly regions: ReadonlyMap<string, Region>
  readonly interrupts: readonly bigint[]
}
export const start = (): Monitor => ({ regions: new Map(), interrupts: [] })
const current = (recent: readonly bigint[], time: bigint, window: bigint) => recent.filter((t) => time - t < window)
const latest = (recent: readonly bigint[], limit: number) => (recent.length > limit ? recent.slice(-limit) : recent)

/** Keep the shortest suffix that decides the next limit test. Older
 * announcements expire first, so dropping them cannot hide a violation. */
export const advance = (
  input: Monitor,
  p: Clock,
  tx: Pick<AriaLiveTransition, "event" | "politeness" | "message">,
  regionId: string,
  time: bigint,
  index: number,
  finite: boolean
) => {
  const findings: AriaLiveFinding[] = []
  const regions = new Map(input.regions)
  let interrupts = current(input.interrupts, time, p.window)
  let localCount = 0
  const timeMs = p.ms(time)
  if (!Number.isFinite(timeMs)) throw new RangeError("The live-region time exceeds the reportable range.")
  const issue = (code: AriaLiveFinding["code"], message: string, severity: "error" | "warn" = "error") =>
    findings.push({ code, message, severity, regionId, timeMs, eventIndex: index })
  if (tx.event !== "tick") {
    const region: Region = regions.get(regionId) ?? { mode: "polite", ever: false, calls: [], messages: new Map() }
    const politeness = tx.politeness ?? region.mode
    if (tx.event === "mount" || tx.event === "unmount") {
      if (region.mounted !== undefined && region.last !== undefined && time - region.last < p.linger)
        issue(
          "unmount-before-persist",
          "Region " + JSON.stringify(regionId) + " disappeared " + p.ms(time - region.last) + "ms after an announcement (minimum " + p.ms(p.linger) + "ms)."
        )
      regions.set(regionId, {
        ever: tx.event === "mount" || region.ever,
        calls: region.calls,
        messages: region.messages,
        mode: tx.event === "mount" ? (tx.politeness ?? "polite") : region.mode,
        ...(tx.event === "mount" ? { mounted: time } : {}),
      })
    } else {
      const name = "Region " + JSON.stringify(regionId)
      if (region.mounted === undefined) {
        if (region.ever) issue("announce-after-unmount", name + " received an announcement after unmount.")
        else issue("announce-before-mount", name + " received an announcement before mount.")
      } else if (time - region.mounted < p.lead) {
        issue("announce-on-mount-tick", name + " announced " + p.ms(time - region.mounted) + "ms after mount (minimum " + p.ms(p.lead) + "ms).")
      }
      if (p.off && politeness === "off") issue("announce-on-off-region", name + " announces with aria-live off.", "warn")
      const calls = current(region.calls, time, p.window)
      calls.push(time)
      localCount = calls.length
      if (localCount > p.count) issue("rate-limit-storm", name + " exceeded " + p.count + " announcements in " + p.ms(p.window) + "ms.")
      if (politeness === "assertive") {
        interrupts.push(time)
        if (interrupts.length > p.interrupts)
          issue("assertive-storm", "More than " + p.interrupts + " assertive announcements occurred across live regions in " + p.ms(p.window) + "ms.")
      }
      const messages = new Map([...region.messages].filter(([, at]) => time - at < p.dedupe))
      if (tx.message !== undefined && p.dedupe > 0n) {
        if (messages.has(tx.message)) issue("duplicate-announcement", name + " repeats " + JSON.stringify(tx.message) + " within " + p.ms(p.dedupe) + "ms.", "warn")
        messages.set(tx.message, time)
      }
      regions.set(regionId, { ...region, last: time, calls: finite ? calls : latest(calls, p.count + 1), messages })
    }
  }
  const next = { regions, interrupts: finite ? interrupts : latest(interrupts, p.interrupts + 1) }
  return { next, findings, localCount, assertiveCount: interrupts.length }
}

// Future observations depend only on relative clock ages. Once an age
// reaches its threshold, no nonnegative delay can make it relevant again.
// Integer time quanta, finitely many messages and bounded suffixes make the
// product finite even for cycles of zero duration.
export const canonical = (node: string, state: Monitor, time: bigint, p: Clock) => {
  const age = (at: bigint | undefined, limit: bigint) => (at === undefined ? null : String(time - at < limit ? time - at : limit))
  const window = (calls: readonly bigint[]) => current(calls, time, p.window).map((t) => String(time - t))
  const regions = [...state.regions.keys()].sort().map((id) => {
    const r = state.regions.get(id)!
    const recent = [...r.messages.keys()].sort().flatMap((m) => {
      const at = r.messages.get(m)!
      return time - at < p.dedupe ? [[m, String(time - at)]] : []
    })
    return [id, r.ever, r.mode, age(r.mounted, p.lead), age(r.last, p.linger), window(r.calls), recent]
  })
  return JSON.stringify([node, regions, window(state.interrupts)])
}
