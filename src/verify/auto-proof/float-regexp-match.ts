// Stateless regular expressions on concrete UTF-16 strings. A prioritized
// Thompson machine keeps ECMAScript's first successful alternative, greediness
// and captures. No user-supplied repetition is executed by the host engine.
import { RegExpParser, type AST, visitRegExpAST } from "@eslint-community/regexpp"

type Step =
  | { kind: "accept" }
  | { kind: "test"; atom: RegExp; next: Step }
  | { kind: "start" | "end" | "word" | "nonword"; next: Step }
  | { kind: "save"; slot: number; next: Step }
  | { kind: "split"; primary: Step; fallback: Step }
type Thread = { at: Step; marks: readonly number[] }
export interface Match {
  readonly index: number
  readonly indices?: readonly (readonly [number, number] | undefined)[]
  readonly fields: readonly (string | undefined)[]
}
const parser = new RegExpParser({ ecmaVersion: 2025 })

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
  const emit = (part: AST.Element, next: Step): Step => {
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
        // Repeated captures require clearing all enclosed group registers
        // on each attempt. Support a group only as a nonempty optional part.
        if (child.type === "CapturingGroup" || child.type === "Group") {
          if (part.max !== 1 || !child.alternatives.every((a) => a.elements.some((e) => e.type === "Character" || e.type === "CharacterSet" || e.type === "CharacterClass"))) break
        } else if (child.type !== "Character" && child.type !== "CharacterSet" && child.type !== "CharacterClass") break
        if (part.min > 1 || (part.max !== 1 && part.max !== Infinity)) break
        const fork: Extract<Step, { kind: "split" }> = { kind: "split", primary: next, fallback: next }
        const take = emit(child, part.max === 1 ? next : fork)
        if (part.greedy) fork.primary = take
        else fork.fallback = take
        return part.min === 1 ? take : fork
      }
    }
    throw Error("Unsupported RegExp transition")
  }
  return { entry: alternatives(root.alternatives, { kind: "accept" }), count: groups.size }
}

const lineBreak = (ch: string | undefined) => ch !== undefined && /[\n\r\u2028\u2029]/.test(ch)

export const concreteMatch = (text: string, source: string, flags: string): Match | null | undefined => {
  if (source.length > 128 || /[^dimsu]/.test(flags)) return
  let program: ReturnType<typeof compile>
  try {
    program = compile(source, flags.replace("d", ""))
  } catch {
    return
  }
  let pending: Thread[] = []
  let result: readonly number[] | undefined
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
      } else if (at.kind === "save") {
        const saved = marks.slice()
        saved[at.slot] = i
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
