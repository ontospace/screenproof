import type { TsNode } from "../ast-utils"
import { concreteValue, STEP_LIMIT, type FloatModel, type Value } from "./float-model"
import { constOf } from "./float-terms"

// Generate guesses from *evaluated* comparisons. No guessed value, count
// or observed edge is evidence. A fresh execution has to establish that.
// Expand an input only on the first visit to a comparison or branch arm
// for each call site, distinguishing comparisons with editable operands.
// The set of such edges in the lowered program is finite.
export class TextInputs {
  readonly cases = new Set(["", String.fromCharCode(32), String.fromCharCode(33)])
  readonly #edges = new Map<TsNode, Map<TsNode, number>>()
  readonly #alphabet = new Set(this.cases)

  #first(node: TsNode, value: unknown, caller: TsNode = node, editable = false): boolean {
    if (typeof value !== "boolean") return false
    const contexts = this.#edges.get(node) ?? new Map()
    const previous = contexts.get(caller) ?? 0
    const next = previous | ((value ? 1 : 2) << (editable ? 2 : 0))
    contexts.set(caller, next)
    this.#edges.set(node, contexts)
    return previous !== next
  }

  trace(input: string) {
    const next = new Set<string>()
    let progress = false
    const last = input.at(-1)
    const start = last === undefined ? 0 : input.split("").findLastIndex((ch) => ch !== last) + 1
    const append = (text: string) => {
      if (text.length <= STEP_LIMIT && !this.cases.has(text)) next.add(text)
    }
    const propose = (left: Value, right: Value, op: string) => {
      const a = concreteValue(left)
      const b = concreteValue(right)
      if (typeof a === "string" && typeof b === "string" && a !== b && input.endsWith(a)) {
        if (a.length !== 1 && a !== input) return
        const prefix = input.slice(0, input.length - a.length)
        append(prefix + b)
        if (b.length === 1 && (op.includes("<") || op.includes(">"))) {
          // A representative of each observed ordered character range.
          const sample = op === ">" ? String.fromCharCode(b.charCodeAt(0) + 1) : b
          this.#alphabet.add(sample)
          append(prefix + sample)
        }
      }
      if (!last || typeof b !== "number" || !Number.isSafeInteger(b) || b < 0 || b > STEP_LIMIT || !op.includes("=")) return
      if (a === input.length - start && a !== b && start + b <= STEP_LIMIT) append(input.slice(0, start) + last.repeat(b))
    }
    const observe: NonNullable<FloatModel["compareInput"]> = (node, op, a, b, result, caller) => {
      const before = next.size
      propose(a, b, op)
      propose(
        b,
        a,
        op.replace(/[<>]/g, (c) => (c === "<" ? ">" : "<"))
      )
      progress = this.#first(node, concreteValue(result), caller, next.size > before) || progress
    }
    const expand = (model: FloatModel) => {
      for (const o of model.obligations)
        if (o.branchGuard && o.bad && o.state.concrete && !o.state.gaps.size && !o.state.effects) progress = this.#first(o.node, constOf(o.bad)) || progress
      if (!progress) return
      for (const c of this.#alphabet) append(input + c)
      if (start) append(input + input[start - 1])
      for (const candidate of next) this.cases.add(candidate)
    }
    return { observe, expand }
  }
}
