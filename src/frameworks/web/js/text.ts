import type { Node } from "../../../lang/ts"
import { bool, concrete, fork, isKind, num, REGEXP, scalar, step, TEXT, unknown, type Model, type HeapObject, type Ref, type State, type Steps, type Value } from "./model"
import { and, any, compare, constant, inputTerm, not, type Num } from "./numeric"
import { codeUnits, sequence } from "./obligations"
import { patternCost, replayAmbiguity, sampleAccepted, type CostResult } from "./regex-cost"
import { endOffsets, parseGrammar, type Grammar } from "./regex-grammar"
import { toNumber, toText } from "./operators"

const hi = (c: number): boolean => c >= 0xd800 && c <= 0xdbff
const lo = (c: number): boolean => c >= 0xdc00 && c <= 0xdfff
const between = (units: readonly number[], index: number): boolean => index > 0 && index < units.length && hi(units[index - 1]!) && lo(units[index]!)
const utf16 = (units: readonly number[]): string => sequence(units, (n) => `${hi(n) ? "HighSurrogate" : lo(n) ? "LowSurrogate" : "Bmp"}(${n})`)
const clamp = (offset: number, length: number, substring: boolean): number => Math.max(0, Math.min(length, !substring && offset < 0 ? length + offset : offset))
const finiteOffset = (offset: number): number => (Number.isNaN(offset) ? 0 : Number.isFinite(offset) ? Math.trunc(offset) : Math.sign(offset) * Number.MAX_SAFE_INTEGER)
const loneSurrogate = (text: string): boolean => {
  const units = codeUnits(text)
  return units.some((c, i) => (hi(c) ? !lo(units[i + 1] ?? 0) : lo(c) && !hi(units[i - 1] ?? 0)))
}

const replaySlice = (text: string, start: number, end: number | undefined, substring: boolean): Readonly<Record<string, unknown>> | undefined => {
  const units = codeUnits(text)
  const a = clamp(start, units.length, substring),
    b = end === undefined ? units.length : clamp(end, units.length, substring)
  if (a === b || (!substring && b < a) || (!between(units, a) && !between(units, b))) return undefined
  const result = substring ? text.substring(start, end) : text.slice(start, end)
  return loneSurrogate(result) ? { input: text, start, end, boundaries: [a, b], outputUnits: codeUnits(result) } : undefined
}

const sliceWitness = (start: number, end: number | undefined, substring: boolean): Readonly<Record<string, unknown>> | undefined => {
  for (let size = 2; size <= 320; size++) {
    const a = clamp(start, size, substring),
      b = end === undefined ? size : clamp(end, size, substring)
    if (a === b || (!substring && b < a)) continue
    const boundary = [a, b].find((position) => position > 0 && position < size)
    if (boundary === undefined) continue
    const sample = "a".repeat(boundary - 1) + "😀" + "a".repeat(size - boundary - 1)
    return replaySlice(sample, start, end, substring)
  }
  return undefined
}

export const sliceText = (model: Model, s: State, node: Node, mode: string, input: Value, args: readonly Value[]): Value => {
  const firstTerm = args[0] === undefined ? undefined : toNumber(model, s, args[0])
  const lastTerm = args[1] === undefined ? undefined : toNumber(model, s, args[1])
  const endIsLength = isKind(input, "text") && lastTerm?.lengthOf === input.id
  const first = args[0] === undefined ? 0 : firstTerm?.literal
  const last = endIsLength ? undefined : lastTerm?.literal
  if (first === undefined || (args[1] !== undefined && last === undefined && !endIsLength)) {
    model.issue(TEXT, node, "Slice offsets must be related to the input's UTF-16 boundaries. A symbolic offset is unresolved here.")
    return unknown("The slice position is unresolved.")
  }
  const substring = mode === "substring"
  const start = finiteOffset(first)
  const end = last === undefined ? undefined : finiteOffset(last)
  const base = {
    kind: "ground" as const,
    rule: TEXT as typeof TEXT,
    site: model.location(node),
    subject: `UTF-16 ${mode}`,
    property: "The selected string interval never cuts a surrogate pair within the input.",
    violation: `This ${mode} can cut a UTF-16 surrogate pair and produce an unpaired code unit.`,
  }
  if (typeof input === "string") {
    const units = codeUnits(input)
    model.emit(s, {
      ...base,
      proposition: `SlicePreservesPairs(${utf16(units)}, ${start}, ${end ?? units.length}, ${substring})`,
      evidence: { model: "UTF-16 code units and ECMAScript slice offsets", input, units, start, end, substring },
      replay: async () => replaySlice(input, start, end, substring),
    })
    return substring ? input.substring(first, last) : input.slice(first, last)
  }
  if (isKind(input, "text")) {
    const witness = sliceWitness(start, end, substring)
    if (witness !== undefined && typeof witness.input === "string") {
      const units = codeUnits(witness.input)
      model.emit(s, {
        ...base,
        proposition: `SlicePreservesPairs(${utf16(units)}, ${start}, ${end ?? units.length}, ${substring})`,
        evidence: { model: "UTF-16 code units", symbolicInput: input.name, start, end, substring, witnessLengthBound: 320 },
        replay: async () => (s.externals.has(`${input.id}:nonempty`) || s.externals.has(`${input.id}:numeric`) || s.externals.has(`${input.id}:length`) ? undefined : witness),
      })
    } else
      model.emit(s, {
        ...base,
        proposition: `AllTextSlicePreservesPairs(${start}, ${end ?? 0}, ${substring}, ${end !== undefined})`,
        evidence: { model: "unit boundary relation for all input lengths", symbolicInput: input.name, start, end, substring },
        replay: async () => undefined,
      })
    return unknown("The projected slice output still has unresolved contents.")
  }
  model.issue(TEXT, node, "The receiver's string identity or its UTF-16 contents could not be established.")
  return unknown("Slice receiver could not be projected.")
}

interface Recall {
  readonly result: boolean
  readonly initial: number
  readonly after: number
  readonly index?: number
  readonly match?: string
}
const executeRegular = (text: string, grammar: Grammar, ends: readonly number[], flags: string, initial: number): Recall => {
  const sticky = flags.includes("y"),
    stateful = sticky || flags.includes("g")
  let cursor = stateful ? Math.max(0, initial) : 0
  if (grammar.unicode && between(codeUnits(text), cursor)) cursor--
  while (cursor < ends.length) {
    const end = ends[cursor]!
    if (end >= cursor) return { result: true, initial, after: stateful ? end : initial, index: cursor, match: text.slice(cursor, end) }
    if (sticky) break
    cursor += grammar.unicode && (text.codePointAt(cursor) ?? 0) > 0xffff ? 2 : 1
  }
  return { result: false, initial, after: stateful ? 0 : initial }
}

interface NativeMatch {
  readonly run: Recall
  readonly captures: RegExpExecArray | null
}
const nativeRegular = (source: string, flags: string, input: string, initial: number): NativeMatch => {
  const re = new RegExp(source, flags)
  re.lastIndex = initial
  const result = re.exec(input)
  return { run: { result: result !== null, initial, after: re.lastIndex, ...(result === null ? {} : { index: result.index, match: result[0] }) }, captures: result }
}
const matchArray = (model: Model, state: State, text: string, outcome: Recall, captures: RegExpExecArray | null | undefined): Ref => {
  const properties = new Map<string, Value>([
    ["index", num(outcome.index ?? 0)],
    ["input", text],
  ])
  const groups = captures?.groups
  properties.set("groups", groups === undefined ? undefined : model.alloc(state, { kind: "record", properties: new Map(Object.entries(groups)) }))
  const offsets = captures?.indices
  if (offsets !== undefined) {
    const pair = (indexes: readonly number[] | undefined): Value =>
      indexes === undefined ? undefined : model.alloc(state, { kind: "array", properties: new Map(), elements: indexes.map(num) })
    const named =
      offsets.groups === undefined
        ? undefined
        : model.alloc(state, { kind: "record", properties: new Map(Object.entries(offsets.groups).map(([key, value]) => [key, pair(value)])) })
    properties.set("indices", model.alloc(state, { kind: "array", properties: new Map([["groups", named]]), elements: offsets.map(pair) }))
  }
  return model.alloc(state, { kind: "array", properties, elements: captures ?? [outcome.match] })
}
const same = (x: Recall, y: Recall): boolean => x.result === y.result && x.after === y.after && x.index === y.index && x.match === y.match

const cost = (model: Model, state: State, site: Node, grammar: Grammar, source: string, flags: string): CostResult | undefined => {
  const result = patternCost(grammar)
  if (typeof result === "string") {
    model.issue(TEXT, site, result)
    return undefined
  }
  model.emit(state, {
    kind: "bounded",
    rule: TEXT as typeof TEXT,
    site: model.location(site),
    subject: "regular-pattern abstract matching cost",
    property: "The finite regular-pattern automaton has no overlapping repeated derivations in its explored products.",
    violation: "The lowered pattern has overlapping repeated derivations with superlinear abstract matching cost.",
    status: result.status,
    evidence: {
      model: "finite automata of consuming and epsilon pattern transitions",
      source,
      flags,
      ...result,
      scope: "ambiguity of abstract derivations; engine optimizations and elapsed time are outside the model",
    },
    replay: async () => (replayAmbiguity(grammar, result) ? { class: result.class, origin: result.origin, synchronizedTransitions: result.transitionPairs } : undefined),
  })
  return result
}

const symbolicCursor = (model: Model, s: State, site: Node, receiver: Ref, object: HeapObject, grammar: Grammar, text: string, n: Num, returnsMatch: boolean): Steps => {
  const projected = object.regex!
  const { source, flags } = projected
  const units = codeUnits(text)
  const table = endOffsets(grammar, text)
  if (grammar.unicode) for (let i = 1; i < units.length; i++) if (between(units, i)) table[i] = -1
  const clear = executeRegular(text, grammar, table, flags, 0)
  const execute = (cursor: number): Recall => executeRegular(text, grammar, table, flags, grammar.unicode && between(units, cursor) ? cursor - 1 : cursor)
  const equivalent = (outcome: Recall): boolean => outcome.result === clear.result && (!returnsMatch || (outcome.index === clear.index && outcome.match === clear.match))
  const classes = Array.from({ length: text.length + 2 }, (_, cursor) => ({
    cursor,
    result: execute(cursor),
    condition:
      cursor === 0
        ? not(compare(">=", n, constant<number>(1)))
        : cursor > text.length
          ? compare(">=", n, constant<number>(cursor))
          : and(compare(">=", n, constant<number>(cursor)), compare("<", n, constant<number>(cursor + 1))),
  }))
  const abstractCost = patternCost(grammar)
  const replaySafe = typeof abstractCost !== "string" && abstractCost.status === "holds"
  const property = any(classes.filter((clazz) => equivalent(clazz.result)).map((clazz) => clazz.condition))
  model.emit(s, {
    kind: "symbolic",
    rule: REGEXP,
    site: model.location(site),
    subject: "RegExp entry cursor",
    property: "The reached cursor classes agree with a fresh RegExp result for this text.",
    violation: "The reached cursor can change the RegExp result compared with a fresh match.",
    condition: property,
    evidence: { model: "ToLength partition over ordered RegExp endpoints", source, flags, text, endpoints: table, allocation: receiver.id },
    replay: async (w) => {
      if (!replaySafe) return undefined
      const raw = n.eval(w),
        before = finiteOffset(raw)
      const expected = execute(Math.max(0, before))
      const actual = nativeRegular(source, flags, text, raw).run
      const reference = nativeRegular(source, flags, text, 0).run
      return !same(expected, actual) || !same(clear, reference) || equivalent(actual) ? undefined : { input: text, before: raw, actual, fresh: reference }
    },
  })
  return classes.map(({ condition, result, cursor }) => {
    const state = fork(s, and(s.path, condition))
    state.heap.set(receiver.id, { ...object, regex: { ...projected, lastIndex: num(result.after), uses: projected.uses + 1 } })
    if (!returnsMatch) return { state, value: bool(result.result) }
    if (!result.result) return { state, value: null }
    const native = replaySafe ? nativeRegular(source, flags, text, cursor) : undefined
    if (native !== undefined && !same(result, native.run)) return { state, value: unknown("Symbolic cursor class failed native replay.") }
    if (native === undefined && grammar.carriesCaptures) return { state, value: unknown("The symbolic cursor class has unavailable captures.") }
    return { state, value: matchArray(model, state, text, result, native?.captures) }
  })
}

export const regexCall = (model: Model, s: State, site: Node, receiver: Value, raw: Value, returnsMatch: boolean): Steps => {
  const object = isKind(receiver, "ref") ? s.heap.get(receiver.id) : undefined
  const projected = object?.regex
  if (projected === undefined || !isKind(receiver, "ref")) return step(s, unknown("The RegExp allocation is unresolved."))
  const { source, flags } = projected
  const stateful = flags.includes("g") || flags.includes("y")
  const grammar = parseGrammar(source, flags)
  if (typeof grammar === "string") {
    if (stateful) model.issue(REGEXP, site, grammar)
    model.issue(TEXT, site, grammar)
    return step(s, unknown(grammar))
  }
  const arg = toText(raw)
  const checkedCost = isKind(arg, "text") ? cost(model, s, site, grammar, source, flags) : undefined
  const rawCursor = projected.lastIndex
  if (typeof rawCursor === "bigint" || typeof rawCursor === "symbol" || isKind(rawCursor, "integer"))
    return step(s, { kind: "exception", value: "TypeError: RegExp lastIndex cannot convert to Number" })
  const cursorTerm = stateful ? toNumber(model, s, rawCursor) : constant<number>(0)
  const initial = cursorTerm?.literal
  if (initial === undefined && cursorTerm !== undefined && typeof arg === "string" && arg.length <= 48)
    return symbolicCursor(model, s, site, receiver, object!, grammar, arg, cursorTerm, returnsMatch)
  if (initial === undefined) {
    model.issue(REGEXP, site, "The RegExp.lastIndex write is not a concrete cursor.")
    return step(s, unknown("RegExp cursor is unresolved."))
  }
  const reset = !stateful || Math.max(0, finiteOffset(initial)) === 0
  if (stateful && isKind(arg, "text") && reset)
    model.emit(s, {
      kind: "ground",
      rule: REGEXP,
      site: model.location(site),
      subject: "RegExp entry cursor",
      property: "This RegExp use starts from the same cursor as a fresh allocation for every input.",
      violation: "This RegExp use observes a non-fresh cursor.",
      proposition: `forall ends: seq<int> :: StableRegExpUse(RegExpState(${flags.includes("g")}, ${flags.includes("y")}, ${finiteOffset(initial)}), ends, ${returnsMatch})`,
      evidence: { model: "RegExpBuiltinExec cursor initialization", allocation: receiver.id, flags, lastIndex: initial, uses: projected.uses },
      replay: async () => undefined,
    })
  if (s.overapproximation && isKind(arg, "text")) {
    if (stateful)
      s.heap.set(receiver.id, {
        ...object!,
        regex: { ...projected, lastIndex: num(inputTerm<number>({ id: `c${model.id()}`, name: "post-match cursor", sort: "number" })), uses: projected.uses + 1 },
      })
    return step(s, returnsMatch ? unknown("Symbolic exec result is unresolved.") : bool(inputTerm<boolean>({ id: `b${model.id()}`, name: "match result", sort: "bool" })))
  }
  let texts: string[]
  if (typeof arg === "string") texts = [arg]
  else if (isKind(arg, "text") && checkedCost?.status === "holds" && !s.externals.has(`${arg.id}:numeric`) && !s.externals.has(`${arg.id}:nonempty`)) {
    const accepted = sampleAccepted(grammar, 20)
    texts = [...new Set(["", ...(accepted === undefined ? [] : [accepted])])]
    if (stateful && !reset) model.issue(REGEXP, site, "The reachable cursor is known, but only a bounded subset of input strings can be replayed at this use.")
  } else return step(s, unknown("The regular-pattern match has unresolved input code units."))
  if (texts.some((text) => text.length > 320)) {
    model.issue(REGEXP, site, "The string exceeds the 320-code-unit match exploration limit.")
    return step(s, unknown("The bounded regular-pattern match is incomplete."))
  }
  const abstractCost = checkedCost ?? patternCost(grammar)
  const canNativeReplay = typeof abstractCost !== "string" && abstractCost.status === "holds"
  const concreteRuns: Steps = texts.map((text) => {
    const state = typeof arg === "string" ? s : fork(s)
    if (isKind(arg, "text")) state.samples.set(arg.id, text)
    const ends = endOffsets(grammar, text)
    // AdvanceStringIndex never starts a Unicode search at a trailing surrogate.
    if (grammar.unicode) for (let i = 1; i < text.length; i++) if (between(codeUnits(text), i)) ends[i] = -1
    let cursor = finiteOffset(initial)
    if (grammar.unicode && between(codeUnits(text), cursor)) cursor--
    const actual = executeRegular(text, grammar, ends, flags, cursor)
    const fresh = executeRegular(text, grammar, ends, flags, 0)
    const native = canNativeReplay ? nativeRegular(source, flags, text, initial) : undefined
    const matched = native === undefined || same({ ...actual, initial }, native.run)
    if (stateful && !matched) model.issue(REGEXP, site, "The projected match disagrees with the native ECMAScript replay.")
    if (stateful && matched && (typeof arg === "string" || !reset))
      model.emit(state, {
        kind: "ground",
        rule: REGEXP,
        site: model.location(site),
        subject: "RegExp entry cursor",
        property: "With the reachable RegExp cursor, this test or exec result agrees with a fresh cursor.",
        violation: "A previous use leaves a RegExp cursor that changes this test or exec result.",
        proposition: `StableRegExpUse(RegExpState(${flags.includes("g")}, ${flags.includes("y")}, ${cursor}), ${sequence(ends, (end) => end)}, ${returnsMatch})`,
        evidence: {
          model: "RegExpBuiltinExec input, ordered match endpoints and cursor transition",
          allocation: receiver.id,
          source,
          flags,
          input: text,
          before: initial,
          after: actual.after,
          orderedEnds: ends,
          uses: projected.uses,
          trace: [...state.trace],
        },
        replay: async () => {
          if (native === undefined || !matched) return undefined
          const freshNative = nativeRegular(source, flags, text, 0).run
          if (!same(fresh, freshNative)) return undefined
          if (
            returnsMatch
              ? native.run.index === freshNative.index && native.run.match === freshNative.match && native.run.result === freshNative.result
              : native.run.result === freshNative.result
          )
            return undefined
          return { input: text, before: initial, actual: native.run, fresh: freshNative }
        },
      })
    if (!matched) return { state, value: unknown("The matcher could not be replayed exactly.") }
    state.trace.push(`${returnsMatch ? "exec" : "test"}(${receiver.id}): ${initial} -> ${actual.after}`)
    state.heap.set(receiver.id, { ...object!, regex: { ...projected, lastIndex: stateful ? num(actual.after) : projected.lastIndex, uses: projected.uses + 1 } })
    if (!returnsMatch || !actual.result) return { state, value: returnsMatch ? null : bool(actual.result) }
    if (native === undefined && grammar.carriesCaptures) return { state, value: unknown("Capture values need native replay for this regular pattern.") }
    return { state, value: matchArray(model, state, text, actual, native?.captures) }
  })
  if (!isKind(arg, "text") || s.overapproximation) return concreteRuns
  // Unknown texts have a complete (overapproximated) control lane as well
  // as the concrete replay lanes. A sample can refute but never prove the
  // string domain, and a nondeterministic result cannot become a witness.
  const modeled = { ...fork(s), overapproximation: true }
  if (stateful)
    modeled.heap.set(receiver.id, {
      ...object!,
      regex: {
        ...projected,
        lastIndex: num(inputTerm<number>({ id: `c${model.id()}`, name: "post-match cursor", sort: "number" })),
        uses: projected.uses + 1,
      },
    })
  const result = returnsMatch
    ? unknown("A symbolic exec result has unresolved captures and match position.")
    : bool(inputTerm<boolean>({ id: `b${model.id()}`, name: "match result", sort: "bool" }))
  return [...concreteRuns, { state: modeled, value: result }]
}

export const stringCall = (model: Model, state: State, site: Node, name: string, receiver: Value, args: readonly Value[]): Value => {
  if (name === "slice" || name === "substring") return sliceText(model, state, site, name, receiver, args)
  if (typeof receiver !== "string" || !args.every(concrete)) return unknown("The string operation has unresolved inputs.")
  const a = scalar(args[0]),
    b = scalar(args[1])
  if (name === "toString") return receiver
  if (name === "trim") return receiver.trim()
  if (name === "charAt") return receiver.charAt(Number(a))
  if (name === "charCodeAt") return num(receiver.charCodeAt(Number(a)))
  if (name === "codePointAt") {
    const point = receiver.codePointAt(Number(a))
    return point === undefined ? undefined : num(point)
  }
  if (name === "isWellFormed") return bool(!loneSurrogate(receiver))
  if (name === "toWellFormed") return String.fromCodePoint(...[...receiver].map((c) => (loneSurrogate(c) ? 0xfffd : c.codePointAt(0)!)))
  if (name === "includes") return bool(receiver.includes(String(a), Number(b ?? 0)))
  if (name === "startsWith") return bool(receiver.startsWith(String(a), Number(b ?? 0)))
  if (name === "endsWith") return bool(receiver.endsWith(String(a), b === undefined ? undefined : Number(b)))
  if (name === "concat") return receiver.concat(...args.map((v) => String(scalar(v))))
  if (name === "repeat" && Number(a) >= 0 && Number(a) <= 320) return receiver.repeat(Number(a))
  return unknown(`String.${name} lies outside the projected operations.`)
}
