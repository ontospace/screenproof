import { ints, seq, term } from "./model"

export interface ByteCall {
  readonly decoder: number
  readonly bytes: Uint8Array
  readonly stream: boolean
  readonly fatal: boolean
  readonly ignoreBOM: boolean
}

interface Pending {
  readonly need: number
  readonly prefix: number
  readonly lower: number
  readonly upper: number
}
interface State {
  readonly pending: Pending
  readonly bomSeen: boolean
  readonly streaming: boolean
}
interface Transition {
  readonly next: Pending
  readonly points: readonly number[]
}
interface Execution {
  readonly obligations: readonly string[]
  readonly points: readonly number[]
  readonly fatal: boolean
}

const ready: Pending = { need: 0, prefix: 0, lower: 128, upper: 191 }
const start: State = { pending: ready, bomSeen: false, streaming: false }
const pending = ({ need, prefix, lower, upper }: Pending): string => term("Pending", need, prefix, lower, upper)
const state = ({ pending: raw, bomSeen, streaming }: State): string => term("Decoder", pending(raw), bomSeen, streaming)

const lead = (byte: number): Transition => {
  if (byte < 128) return { next: ready, points: [byte] }
  if (byte >= 194 && byte <= 223) return { next: { need: 1, prefix: byte - 192, lower: 128, upper: 191 }, points: [] }
  if (byte >= 224 && byte <= 239) return { next: { need: 2, prefix: byte - 224, lower: byte === 224 ? 160 : 128, upper: byte === 237 ? 159 : 191 }, points: [] }
  if (byte >= 240 && byte <= 244) return { next: { need: 3, prefix: byte - 240, lower: byte === 240 ? 144 : 128, upper: byte === 244 ? 143 : 191 }, points: [] }
  return { next: ready, points: [-1] }
}

const consume = (before: Pending, byte: number): Transition => {
  if (before.need === 0) return lead(byte)
  if (byte < before.lower || byte > before.upper) {
    const restarted = lead(byte)
    return { next: restarted.next, points: [-1, ...restarted.points] }
  }
  const codePoint = before.prefix * 64 + byte - 128
  if (before.need === 1) return { next: ready, points: [codePoint] }
  return { next: { need: before.need - 1, prefix: codePoint, lower: 128, upper: 191 }, points: [] }
}

const lower = (calls: readonly ByteCall[]): Execution => {
  const states = new Map<number, State>()
  const obligations: string[] = []
  const output: number[] = []
  for (const call of calls) {
    const before = states.get(call.decoder) ?? start
    const active = before.streaming ? before : start
    obligations.push(term("Utf8Start", state(before), state(active)))
    let cursor = active.pending
    const raw: number[] = []
    for (const byte of call.bytes) {
      const step = consume(cursor, byte)
      obligations.push(term("Utf8ByteValid", pending(cursor), byte, pending(step.next), ints(step.points)))
      raw.push(...step.points)
      cursor = step.next
    }
    const flush = !call.stream && cursor.need > 0 ? [-1] : []
    obligations.push(term("Utf8FlushValid", pending(cursor), call.stream, ints(flush)))
    raw.push(...flush)
    let seen = active.bomSeen
    const observed: number[] = []
    for (const point of raw) {
      const decoded = point === -1 ? [65533] : point === 65279 && !call.ignoreBOM && !seen ? [] : [point]
      obligations.push(term("Utf8PointValid", point, call.ignoreBOM, seen, ints(decoded)))
      observed.push(...decoded)
      seen = true
    }
    const fatal = call.fatal && raw.includes(-1)
    obligations.push(term("Utf8FatalValid", call.fatal, seq(raw), fatal))
    states.set(call.decoder, { pending: cursor, bomSeen: seen, streaming: call.stream })
    if (fatal) return { obligations, points: output, fatal }
    output.push(...observed)
  }
  return { obligations, points: output, fatal: false }
}

export const lowerUtf8Trace = (calls: readonly ByteCall[], reference: Uint8Array, finalized: boolean) => {
  const first = calls[0]!
  const actual = lower(calls)
  const continuous = lower([{ ...first, bytes: reference, stream: !finalized }])
  return {
    certificate: [...new Set([...actual.obligations, ...continuous.obligations])].join(" && "),
    relation: term("Utf8Equivalent", ints(actual.points), actual.fatal, ints(continuous.points), continuous.fatal),
  }
}
