import { canonical, fold } from "./alphabet"
import type { SanitizerSpec } from "./index"

interface Step {
  readonly emitted: string
  readonly rest: string
}
interface State {
  readonly next: Map<string, State>
  output?: string
}
const initial = (): State => ({ next: new Map() })

/** Subsequential transducer. Retain the ambiguous suffix until a longer
 * match is impossible or the input ends. Ties use declaration order. */
export const compileRewrite = (spec: SanitizerSpec) => {
  const root = initial()
  for (const rule of spec.rules) {
    if (!rule.from.length) continue
    let state = root
    const key = spec.caseInsensitive ? fold(rule.from) : rule.from
    for (let i = 0; i < key.length; i++) {
      const c = key[i]!
      const child: State = state.next.get(c) ?? initial()
      state.next.set(c, child)
      state = child
    }
    state.output ??= rule.to
  }
  const read = (text: string, final = false): Step => {
    let offset = 0
    let emitted = ""
    while (offset < text.length) {
      let state: State | undefined = root
      let end = offset
      let replacement: string | undefined
      let position = offset
      while (state && position < text.length) {
        const c = text[position++]!
        state = state.next.get(spec.caseInsensitive ? canonical(c) : c)
        if (state?.output !== undefined) {
          replacement = state.output
          end = position
        }
      }
      if (!final && state && state.next.size > 0) break
      if (replacement === undefined) emitted += text[offset++]
      else {
        emitted += replacement
        offset = end
      }
    }
    return { emitted, rest: text.slice(offset) }
  }
  return { read, finish: (text: string) => read(text, true).emitted }
}
