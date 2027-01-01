// Z3 renders an FP value as a nested S-expression. The printer may use
// binary, decimal or hexadecimal bit-vector tokens in the same session.
import { decodeFloat64Smt } from "./ts-dafny/fp-numeric"

export const readSexpForm = (s: string, start: number): { readonly text: string; readonly end: number } | undefined => {
  let i = start
  while (i < s.length && /\s/.test(s[i]!)) i += 1
  if (i >= s.length) return undefined
  if (s[i] !== "(") {
    let j = i
    while (j < s.length && !/[\s()]/.test(s[j]!)) j += 1
    return { text: s.slice(i, j), end: j }
  }
  for (let depth = 0, j = i; j < s.length; j += 1) {
    if (s[j] === "(") depth += 1
    else if (s[j] === ")" && --depth === 0) return { text: s.slice(i, j + 1), end: j + 1 }
  }
  return undefined
}

export const readSmtConstantForms = function* (model: string, prefix: string): IterableIterator<readonly [string, string, string]> {
  for (const m of model.matchAll(/\(define-fun\s+([A-Za-z0-9_]+)\s+/g)) {
    if (!m[1]!.startsWith(prefix)) continue
    const args = readSexpForm(model, m.index + m[0].length)
    if (args?.text !== "()") continue
    const sort = readSexpForm(model, args.end)
    if (sort === undefined) continue
    const form = readSexpForm(model, sort.end)
    if (form !== undefined) yield [m[1]!.slice(prefix.length), sort.text, form.text]
  }
}

export const readFloatBindings = (model: string, prefix: string): Map<string, number | boolean> => {
  const map = new Map<string, number | boolean>()
  for (const [name, , form] of readSmtConstantForms(model, prefix)) {
    const value = decodeFloat64Smt(form)
    if (value !== undefined) map.set(name, value)
  }
  return map
}
