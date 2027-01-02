import type { IrExpr } from "./types"

// CanonicalNumericIndexString restricted to JavaScript array indices. The
// round trip excludes leading zeroes, exponents, signs and whitespace.
const rank = (key: string): number => {
  const n = Number(key)
  return Number.isInteger(n) && n >= 0 && n < 0xffffffff && String(n) === key ? n : 0xffffffff
}

export const keySequence = { kind: "seq", elem: { kind: "prim", name: "string" } } as const

/** First insertion fixes the position; later writes replace only the
 * payload. Constant-fold exactly the same stable order as SpInsertKey. */
export const enumerateKeys = (names: readonly IrExpr[]): IrExpr => {
  if (names.every((e): e is Extract<IrExpr, { kind: "string" }> => e.kind === "string")) {
    const ordered = [...new Set(names.map((e) => e.value))].sort((a, b) => rank(a) - rank(b))
    return { kind: "seq", elems: ordered.map((value) => ({ kind: "string", value })) }
  }
  return names.reduce<IrExpr>((keys, key) => ({ kind: "call", name: "SpInsertKey", args: [keys, key], returnType: keySequence }), { kind: "seq", elems: [] })
}
