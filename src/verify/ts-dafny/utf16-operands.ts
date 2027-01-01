interface Operands {
  readonly indices: readonly number[]
  readonly kind: "key" | "code" | "direct" | "clamped" | "last"
  /** A clamped operation needs no receiver length to represent infinity. */
  readonly clampInfinity?: true
}

const OPERANDS: Readonly<Record<string, Operands>> = {
  SpUtf16Index: { indices: [1], kind: "key" },
  SpUtf16FromCharCode: { indices: [0], kind: "code" },
  StrCharAt: { indices: [1], kind: "direct" },
  SpUtf16CharCodeAt: { indices: [1], kind: "direct" },
  SpUtf16CodePointAt: { indices: [1], kind: "direct" },
  SpUtf16At: { indices: [1], kind: "direct" },
  StrSlice: { indices: [1, 2], kind: "clamped" },
  StrSubstring: { indices: [1, 2], kind: "clamped", clampInfinity: true },
  StrStartsWithAt: { indices: [2], kind: "clamped", clampInfinity: true },
  StrEndsWithAt: { indices: [2], kind: "clamped", clampInfinity: true },
  StrIndexOfClamp: { indices: [2], kind: "clamped" },
  StrLastIndexOfClamp: { indices: [2], kind: "last" },
}

export const utf16OperatedPositions = (name: string): Operands | undefined => (Object.hasOwn(OPERANDS, name) ? OPERANDS[name] : undefined)
