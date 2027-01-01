import { isHigh, isLow } from "./alphabet"
import { LanguageLimit, type Derivatives, type Language } from "./language"
import type { compileRewrite } from "./transducer"

type Machine = ReturnType<typeof compileRewrite>
interface Run {
  readonly input: string
  readonly buffer: string
}
export interface Search {
  readonly machine: Machine
  readonly alphabet: readonly string[]
  checked: number
  explored: number
  edges: number
}

const edge = (search: Search) => {
  if (++search.edges > 4_000_000) throw new LanguageLimit("Transducer product transition budget reached.")
}
const state = (search: Search) => {
  if (++search.explored > 100_000) throw new LanguageLimit("Transducer product state budget reached.")
}

interface Residual {
  readonly node: Language
  readonly high: string
}

const advance = (d: Derivatives, start: Residual, chunk: string, unicode: boolean, final: boolean): Residual => {
  if (!unicode) return { node: d.read(start.node, chunk), high: "" }
  let { node, high } = start
  for (let i = 0; i < chunk.length; i++) {
    const unit = chunk[i]!
    if (high) {
      if (isLow(unit)) {
        node = d.step(node, high + unit)
        high = ""
        continue
      }
      node = d.step(node, high)
      high = ""
    }
    if (isHigh(unit)) high = unit
    else node = d.step(node, unit)
  }
  if (final && high) return { node: d.step(node, high), high: "" }
  return { node, high }
}

/** Reachability in rewrite-prefix × residual-output-language. Pending high
 * surrogates belong to the state because an output boundary can split a pair. */
export const outputWitness = (search: Search, d: Derivatives, forbidden: Language, unicode: boolean): string | undefined => {
  const { machine, alphabet } = search
  const queue: (Run & Residual)[] = []
  const visited = new Set<string>()
  const admit = (buffer: string, residual: Residual, input: string) => {
    const key = JSON.stringify([buffer, residual.node.id, residual.high])
    if (visited.has(key) || residual.node === d.empty) return
    visited.add(key)
    state(search)
    queue.push({ buffer, ...residual, input })
  }
  admit("", { node: forbidden, high: "" }, "")
  for (const current of queue) {
    search.checked++
    if (advance(d, current, machine.finish(current.buffer), unicode, true).node.nullable) return current.input
    for (const symbol of alphabet) {
      edge(search)
      const { emitted, rest } = machine.read(current.buffer + symbol)
      admit(rest, advance(d, current, emitted, unicode, false), current.input + symbol)
    }
  }
  return undefined
}

export const matches = (d: Derivatives, language: Language, unicode: boolean, text: string): boolean => advance(d, { node: language, high: "" }, text, unicode, true).node.nullable

interface Pair extends Run {
  readonly twice: string
  readonly leftDelay: string
  readonly rightDelay: string
}

/**
 * Compare T with T∘T. Every input prefix is itself a legal complete word.
 * At a pair of states their two fixed terminal outputs uniquely determine
 * the unmatched suffix on either side, if completion agrees. Check that
 * equality on EVERY incoming edge before merging an already visited pair.
 */
export const idempotenceWitness = (search: Search): string | undefined => {
  const { machine, alphabet } = search
  const queue: Pair[] = [{ input: "", buffer: "", twice: "", leftDelay: "", rightDelay: "" }]
  const key = (a: string, b: string) => JSON.stringify([a, b])
  const visited = new Set([key("", "")])
  state(search)
  for (const current of queue) {
    for (const symbol of alphabet) {
      edge(search)
      const once = machine.read(current.buffer + symbol)
      const twice = machine.read(current.twice + once.emitted)
      const left = current.leftDelay + once.emitted
      const right = current.rightDelay + twice.emitted
      const flush = machine.finish(once.rest)
      search.checked++
      if (left + flush !== right + machine.finish(twice.rest + flush)) return current.input + symbol
      const next = key(once.rest, twice.rest)
      if (visited.has(next)) continue
      visited.add(next)
      state(search)
      const common = Math.min(left.length, right.length)
      queue.push({ input: current.input + symbol, buffer: once.rest, twice: twice.rest, leftDelay: left.slice(common), rightDelay: right.slice(common) })
    }
  }
  return undefined
}
