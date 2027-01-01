import { runtimeThrow } from "./errors"
import type { Node } from "../../../lang/ts"
import { RecordValue, type Value } from "../nav/values"
import { TEXT, type Member } from "./model"
import { ByteValue, collectBytes } from "./streams"
import type { FetchHost } from "./host"
import { lowerUtf8Trace } from "./utf8-trace"

class DecoderValue extends RecordValue {
  constructor(
    readonly id: number,
    readonly native: TextDecoder
  ) {
    super("TextDecoder")
  }
}

interface Call {
  readonly site: Node
  readonly bytes: Uint8Array
  readonly decoder: number
  readonly stream: boolean
  readonly fatal: boolean
  readonly ignoreBOM: boolean
  readonly missing: boolean
  error: boolean
}

interface Run {
  readonly calls: Call[]
  readonly source: number | undefined
  incomplete?: boolean
}
const CAP = 160

export class Decoders {
  readonly runs = new Set<Run>()
  readonly byDecoder = new Map<DecoderValue, Run>()
  readonly byStream = new Map<number, Run>()
  constructor(readonly host: FetchHost) {}

  async create(label: Value, options: Value, site: Node): Promise<Value> {
    const { host } = this
    const encoding = host.string(label ?? "utf-8", site)
    const fatal = host.vm.truth(await host.field(options, "fatal", site), site)
    const ignoreBOM = host.vm.truth(await host.field(options, "ignoreBOM", site), site)
    try {
      return new DecoderValue(host.id(), new globalThis.TextDecoder(encoding, { fatal, ignoreBOM }))
    } catch (error) {
      if (error instanceof RangeError) throw runtimeThrow("RangeError")
      throw error
    }
  }

  read(receiver: Value, key: string): Member {
    if (!(receiver instanceof DecoderValue)) return undefined
    if (key === "decode") return { value: this.host.method(receiver, key, async ([input, options], site) => await this.decode(receiver, input, options, site)) }
    if (key === "encoding") return { value: receiver.native.encoding }
    if (key === "fatal") return { value: receiver.native.fatal }
    if (key === "ignoreBOM") return { value: receiver.native.ignoreBOM }
    return undefined
  }

  private async decode(decoder: DecoderValue, input: Value, options: Value, site: Node): Promise<Value> {
    const { host } = this
    if (input !== undefined && !(input instanceof ByteValue)) throw runtimeThrow("TypeError")
    if (decoder.native.encoding !== "utf-8" && host.active.has(TEXT)) {
      host.issue(TEXT, site, "The stream-cut kernel supports UTF-8. This decoder uses a different encoding.")
    }
    const stream = host.vm.truth(await host.field(options, "stream", site), site)
    const nativeBytes = input?.bytes
    if (decoder.native.encoding === "utf-8") {
      const source = input?.source
      const prior = this.byDecoder.get(decoder)
      const run = (source === undefined ? prior : this.byStream.get(source)) ?? { calls: [], source }
      if (prior !== undefined && prior !== run && prior.calls.at(-1)?.stream) {
        host.issue(TEXT, site, "The decoder carries streaming state between different input streams.")
        for (const call of prior.calls) host.issue(TEXT, call.site, "This decoder later carries unfinished state to a different stream.")
        run.incomplete = true
        prior.incomplete = true
      }
      this.runs.add(run)
      this.byDecoder.set(decoder, run)
      if (source !== undefined) this.byStream.set(source, run)
      const bytes = nativeBytes?.slice() ?? new Uint8Array()
      const fatal = decoder.native.fatal
      const ignoreBOM = decoder.native.ignoreBOM
      const call: Call = { site, bytes, decoder: decoder.id, stream, fatal, ignoreBOM, missing: input === undefined, error: false }
      run.calls.push(call)
      try {
        return decoder.native.decode(nativeBytes, { stream })
      } catch (error) {
        if (!(error instanceof TypeError)) throw error
        call.error = true
        throw runtimeThrow("TypeError")
      }
    }
    try {
      return decoder.native.decode(nativeBytes, { stream })
    } catch (error) {
      if (error instanceof TypeError) throw runtimeThrow("TypeError")
      throw error
    }
  }

  finish(): void {
    for (const run of this.runs) {
      if (run.incomplete) continue
      const calls = run.calls
      const first = calls[0]!
      const last = calls[calls.length - 1]!
      const source = run.source === undefined ? undefined : this.host.streams.sources.get(run.source)
      const fed = calls.filter((call) => !call.missing)
      const allRead = source?.closed === true && !source.cancelled && source.sourceChunks.length === fed.length
      const more =
        last.error && source?.closing === true && source.sourceChunks.every((chunk) => chunk instanceof ByteValue)
          ? (source.sourceChunks as ByteValue[]).slice(fed.length).map((chunk) => chunk.bytes)
          : []
      if (fed.length + more.length < 2) continue
      const reference = collectBytes([...fed.map(({ bytes }) => bytes), ...more])
      const site = calls.find((call) => !call.stream && !call.missing)?.site ?? first.site
      if (reference.length > CAP || calls.length > 16) {
        this.host.issue(TEXT, site, "The UTF-8 projection exceeds 160 bytes or 16 decode calls.")
        continue
      }
      if (calls.some(({ fatal, ignoreBOM }) => fatal !== first.fatal || ignoreBOM !== first.ignoreBOM)) {
        this.host.issue(TEXT, site, "Decoders on the same stream use different fatal or BOM policies.")
        continue
      }
      const finalized = allRead || more.length > 0 || !last.stream
      const trace = lowerUtf8Trace(calls, reference, finalized)
      const history = calls.map(({ site: at, bytes, ...rest }) => ({ ...rest, site: this.host.site(at), bytes: [...bytes] }))
      this.host.emit({
        rule: TEXT,
        node: site,
        property: "The reached UTF-8 decode sequence agrees with decoding the same logical byte sequence continuously.",
        proposition: trace.relation,
        certificate: trace.certificate,
        violation: "The decoder resets at a chunk boundary or ends without a required flush. The split UTF-8 sequence decodes differently.",
        evidence: { source: run.source ?? null, calls: history, reference: [...reference], finalized },
        replay: async () => replayDecode(calls, reference, finalized),
      })
    }
  }
}

const replayDecode = (calls: readonly Call[], reference: Uint8Array, finalized: boolean): Readonly<Record<string, unknown>> | undefined => {
  const first = calls[0]!
  const baseline = new globalThis.TextDecoder("utf-8", { fatal: first.fatal, ignoreBOM: first.ignoreBOM })
  let expected = ""
  let baselineError = false
  try {
    expected = baseline.decode(reference, { stream: !finalized })
  } catch (error) {
    if (!(error instanceof TypeError)) throw error
    baselineError = true
  }
  const decoders = new Map<number, TextDecoder>()
  let observed = ""
  let observedError = false
  try {
    for (const call of calls) {
      const decoder = decoders.get(call.decoder) ?? new globalThis.TextDecoder("utf-8", { fatal: call.fatal, ignoreBOM: call.ignoreBOM })
      decoders.set(call.decoder, decoder)
      observed += decoder.decode(call.bytes, { stream: call.stream })
    }
  } catch (error) {
    if (!(error instanceof TypeError)) throw error
    observedError = true
  }
  if (baselineError === observedError && (baselineError || expected === observed)) return undefined
  return { baseline: baselineError ? "TypeError" : expected, observed: observedError ? "TypeError" : observed, finalized }
}
