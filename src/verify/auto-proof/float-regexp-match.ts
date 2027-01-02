// Stateless regular expressions on concrete UTF-16 strings. A prioritized
// Thompson machine keeps ECMAScript's first successful alternative, greediness
// and captures. No user-supplied repetition is executed by the host engine.
import { RegExpParser, type AST, visitRegExpAST } from "@eslint-community/regexpp"

type Step =
  | { kind: "accept" }
  | { kind: "test"; atom: RegExp; next: Step }
  | { kind: "start" | "end" | "word" | "nonword"; next: Step }
  | { kind: "save"; slot: number; next: Step }
  | { kind: "clear"; from: number; until: number; next: Step }
  | { kind: "split"; primary: Step; fallback: Step }
type Registers = readonly (number | undefined)[]
type Thread = { at: Step; marks: Registers }
export interface Match {
  readonly index: number
  readonly indices?: readonly (readonly [number, number] | undefined)[]
  readonly fields: readonly (string | undefined)[]
}
const parser = new RegExpParser({ ecmaVersion: 2025 })

const patternBudget = 128

const consumes = (part: AST.Element): boolean => {
  if (part.type === "Group" || part.type === "CapturingGroup") return part.alternatives.every((a) => a.elements.some(consumes))
  if (part.type === "Quantifier") return part.min > 0 && consumes(part.element)
  return part.type === "Character" || part.type === "CharacterSet" || part.type === "CharacterClass"
}

const compile = (source: string, flags: string) => {
  const root = parser.parsePattern(source, 0, source.length, parser.parseFlags(flags))
  const groups = new Map<AST.CapturingGroup, number>()
  visitRegExpAST(root, {
    onCapturingGroupEnter: (group) => {
      groups.set(group, groups.size + 1)
    },
  })
  const alternatives = (choices: readonly AST.Alternative[], end: Step): Step => {
    let start: Step | undefined
    for (let i = choices.length - 1; i >= 0; i--) {
      const first = choices[i]!.elements.reduceRight<Step>((next, part) => emit(part, next), end)
      start = start ? { kind: "split", primary: first, fallback: start } : first
    }
    return start!
  }
  // Count emitted elements as well as source units. Nested repetitions
  // can expand multiplicatively, even when the source is very short.
  let remaining = patternBudget
  const emit = (part: AST.Element, next: Step): Step => {
    if (--remaining < 0) throw Error("Expanded RegExp exceeds pattern budget")
    switch (part.type) {
      case "Character":
      case "CharacterSet":
      case "CharacterClass":
        // A single atom consumes one code point with u, one code unit
        // otherwise. No string-valued Unicode sets enter this machine.
        return { kind: "test", atom: new RegExp("^(?:" + part.raw + ")$", flags), next }
      case "Assertion":
        if (part.kind === "start" || part.kind === "end") return { kind: part.kind, next }
        if (part.kind === "word") return { kind: part.negate ? "nonword" : "word", next }
        break
      case "CapturingGroup": {
        const slot = groups.get(part)! * 2
        return { kind: "save", slot, next: alternatives(part.alternatives, { kind: "save", slot: slot + 1, next }) }
      }
      case "Group":
        if (!part.modifiers) return alternatives(part.alternatives, next)
        break
      case "Quantifier": {
        const child = part.element
        // RepeatMatcher suppresses an optional iteration that consumed
        // nothing. A nullable body needs a progress test at its back edge.
        if (!consumes(child)) break
        const enclosed = [...groups].filter(([g]) => g.start >= child.start && g.end <= child.end)
        // Group numbers are contiguous in a subtree. Clear only the
        // registers in this repetition, on the taken path. Exiting retains
        // the last successful captures, even if a later attempt failed.
        const iteration = (suffix: Step): Step => {
          const entry = emit(child, suffix)
          if (part.max <= 1 || !enclosed.length) return entry
          return { kind: "clear", from: 2 * enclosed[0]![1], until: 2 * (enclosed.at(-1)![1] + 1), next: entry }
        }
        if (Number.isFinite(part.max)) {
          if (part.max > remaining) break
          // Build right to left. An optional iteration can either take
          // the whole remaining suffix or exit the repetition entirely.
          let cursor = next
          for (let count = part.max; count > 0; count--) {
            const take = iteration(cursor)
            cursor = count <= part.min ? take : { kind: "split", primary: part.greedy ? take : next, fallback: part.greedy ? next : take }
          }
          return cursor
        }
        if (Math.max(1, part.min) > remaining) break
        const fork: Extract<Step, { kind: "split" }> = { kind: "split", primary: next, fallback: next }
        const take = iteration(fork)
        if (part.greedy) fork.primary = take
        else fork.fallback = take
        let cursor: Step = part.min === 0 ? fork : take
        for (let count = 1; count < part.min; count++) cursor = iteration(cursor)
        return cursor
      }
    }
    throw Error("Unsupported RegExp transition")
  }
  return { entry: alternatives(root.alternatives, { kind: "accept" }), count: groups.size }
}

const lineBreak = (ch: string | undefined) => ch !== undefined && /[\n\r\u2028\u2029]/.test(ch)

export const concreteMatch = (text: string, source: string, flags: string): Match | null | undefined => {
  if (source.length > patternBudget || /[^dimsu]/.test(flags)) return
  let program: ReturnType<typeof compile>
  try {
    program = compile(source, flags.replace("d", ""))
  } catch {
    return
  }
  let pending: Thread[] = []
  let result: Registers | undefined
  const unicode = flags.includes("u")
  const multiline = flags.includes("m")
  const wordAtom = unicode && flags.includes("i") ? /\w/iu : /\w/
  // Captures, lastIndex, and match.index are all UTF-16 offsets, even
  // when AdvanceStringIndex consumes both halves of a surrogate pair.
  let previous: string | undefined
  for (let i = 0; i <= text.length;) {
    const width = unicode && (text.codePointAt(i) ?? 0) > 0xffff ? 2 : 1
    const current = i < text.length ? text.slice(i, i + width) : undefined
    if (!result) pending.push({ at: program.entry, marks: [i] })
    // Two executions at the same instruction and offset have the same
    // possible continuations (backreferences are unsupported). Retain
    // the registers from the first, highest-priority execution.
    const visited = new Set<Step>()
    const stack = pending.reverse()
    pending = []
    while (stack.length) {
      const { at, marks } = stack.pop()!
      if (visited.has(at)) continue
      visited.add(at)
      if (at.kind === "accept") {
        const saved = marks.slice()
        saved[1] = i
        result = saved
        // Higher-priority paths that consumed a character can still win.
        break
      }
      if (at.kind === "test") {
        if (current !== undefined && at.atom.test(current)) pending.push({ at: at.next, marks })
      } else if (at.kind === "split") {
        stack.push({ at: at.fallback, marks }, { at: at.primary, marks })
      } else if (at.kind === "save" || at.kind === "clear") {
        const saved = marks.slice()
        if (at.kind === "clear") saved.fill(undefined, at.from, at.until)
        else saved[at.slot] = i
        stack.push({ at: at.next, marks: saved })
      } else {
        const boundary =
          at.kind === "start"
            ? i === 0 || (multiline && lineBreak(previous))
            : at.kind === "end"
              ? i === text.length || (multiline && lineBreak(current))
              : (wordAtom.test(previous ?? "") !== wordAtom.test(current ?? "")) === (at.kind === "word")
        if (boundary) stack.push({ at: at.next, marks })
      }
    }
    previous = current
    i += width
    if (!pending.length && result) break
  }
  if (!result) return null
  const fields = Array.from({ length: program.count + 1 }, (_, index) => {
    const start = result[index * 2],
      end = result[index * 2 + 1]
    return start === undefined || end === undefined ? undefined : text.slice(start, end)
  })
  const index = result[0]!
  if (!flags.includes("d")) return { fields, index }
  const indices = fields.map((v, i) => (v === undefined ? undefined : ([result![2 * i]!, result![2 * i + 1]!] as const)))
  return { fields, index, indices }
}
