// On a successful match, sequence composes capture facts by union. A
// choice intersects must facts and unions may facts. Negative assertions
// and zero-count repetitions discard all captures in their subprogram.
import { RegExpParser, visitRegExpAST, type AST } from "@eslint-community/regexpp"

interface Facts {
  readonly may: Set<number>
  readonly must: Set<number>
}
export interface CaptureShape {
  readonly groups: number
  readonly required: ReadonlySet<number>
  readonly possible: ReadonlySet<number>
  readonly names: ReadonlyMap<string, readonly number[]>
  readonly indices: boolean
}

const parser = new RegExpParser({ ecmaVersion: 2025 })
const empty = (): Facts => ({ must: new Set(), may: new Set() })
const merge = (target: Set<number>, source: Set<number>) => {
  for (const id of source) target.add(id)
}

export const captureShape = (source: string, flags: string): CaptureShape | undefined => {
  try {
    const options = parser.parseFlags(flags)
    const pattern = parser.parsePattern(source, 0, source.length, options)
    const slots = new Map<AST.CapturingGroup, number>()
    const names = new Map<string, number[]>()
    visitRegExpAST(pattern, {
      onCapturingGroupEnter: (group) => {
        const id = slots.size + 1
        slots.set(group, id)
        if (group.name !== null) {
          const ids = names.get(group.name) ?? []
          ids.push(id)
          names.set(group.name, ids)
        }
      },
    })
    const choice = (alts: readonly AST.Alternative[]): Facts => {
      let joined: Facts | undefined
      for (const alternative of alts) {
        const seq = empty()
        for (const part of alternative.elements) {
          const c = transfer(part)
          merge(seq.may, c.may)
          merge(seq.must, c.must)
        }
        if (!joined) joined = seq
        else {
          merge(joined.may, seq.may)
          for (const id of joined.must) if (!seq.must.has(id)) joined.must.delete(id)
        }
      }
      return joined ?? empty()
    }
    const transfer = (node: AST.Element): Facts => {
      switch (node.type) {
        case "CapturingGroup": {
          const nested = choice(node.alternatives)
          const id = slots.get(node)!
          nested.must.add(id)
          nested.may.add(id)
          return nested
        }
        case "Group":
          return choice(node.alternatives)
        case "Assertion":
          return (node.kind === "lookahead" || node.kind === "lookbehind") && !node.negate ? choice(node.alternatives) : empty()
        case "Quantifier": {
          if (node.max === 0) return empty()
          const inner = transfer(node.element)
          if (node.min === 0) inner.must.clear()
          return inner
        }
        default:
          return empty()
      }
    }
    const { may, must } = choice(pattern.alternatives)
    return { groups: slots.size, required: must, possible: may, names, indices: options.hasIndices }
  } catch {
    return undefined
  }
}
