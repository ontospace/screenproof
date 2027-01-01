// The one S-expression reader for SMT-LIB text and solver output. Every Z3 model reader uses it.
// Malformed or truncated output has no value. A caller must treat `undefined` as unknown and must
// not replace it with a default. This is different from a complete model that omits a variable.

export type SmtTokenKind = "open" | "close" | "atom" | "quoted" | "string" | "unclosed"

const isSpace = (code: number): boolean => code === 32 || (code >= 9 && code <= 13) || (code > 127 && /\s/.test(String.fromCharCode(code)))
// White space and ( ) ; " | end an atom.
const endsAtom = (code: number): boolean => code === 40 || code === 41 || code === 59 || code === 34 || code === 124 || isSpace(code)

/** Visit tokens with their source offsets. White space and comments are skipped. The scan stops when `visit` returns false. */
export const scanSmtTokens = (source: string, visit: (kind: SmtTokenKind, start: number, end: number) => boolean): void => {
  let i = 0
  while (i < source.length) {
    const start = i
    const code = source.charCodeAt(i++)
    if (isSpace(code)) continue
    let kind: SmtTokenKind = "atom"
    if (code === 59) {
      while (i < source.length && source[i] !== "\n" && source[i] !== "\r") i += 1
      continue
    }
    if (code === 40) kind = "open"
    else if (code === 41) kind = "close"
    else if (code === 34 || code === 124) {
      const quote = code === 34 ? '"' : "|"
      let close = source.indexOf(quote, i)
      // In a string, two quotation marks are one escaped mark.
      while (quote === '"' && close >= 0 && source[close + 1] === '"') close = source.indexOf(quote, close + 2)
      kind = close < 0 ? "unclosed" : quote === '"' ? "string" : "quoted"
      i = close < 0 ? source.length : close + 1
    } else while (i < source.length && !endsAtom(source.charCodeAt(i))) i += 1
    if (!visit(kind, start, i)) return
  }
}

export type SmtNode =
  | { readonly kind: "atom"; readonly text: string }
  /** `text` is the content between the quotes, with `""` already reduced to `"`. */
  | { readonly kind: "string"; readonly text: string }
  /** `text` is the symbol name without the bars. */
  | { readonly kind: "quoted"; readonly text: string }
  | { readonly kind: "list"; readonly items: readonly SmtNode[] }

/** All top-level S-expressions, or undefined when the text is malformed or truncated. */
export const readSmtNodes = (source: string): readonly SmtNode[] | undefined => {
  const root: SmtNode[] = []
  const open: SmtNode[][] = [root]
  let items = root
  let valid = true
  scanSmtTokens(source, (kind, start, end) => {
    if (kind === "open") {
      const children: SmtNode[] = []
      items.push({ kind: "list", items: children })
      open.push((items = children))
    } else if (kind === "close") {
      open.pop()
      if (open.length === 0) return (valid = false)
      items = open.at(-1)!
    } else if (kind === "unclosed") return (valid = false)
    else if (kind === "atom") items.push({ kind, text: source.slice(start, end) })
    else items.push({ kind, text: kind === "string" ? source.slice(start + 1, end - 1).replaceAll('""', '"') : source.slice(start + 1, end - 1) })
    return true
  })
  return valid && open.length === 1 ? root : undefined
}

const isAtom = (node: SmtNode | undefined, text: string): boolean => node?.kind === "atom" && node.text === text
const symbolName = (node: SmtNode | undefined): string | undefined => (node?.kind === "atom" || node?.kind === "quoted" ? node.text : undefined)
const listOf = (node: SmtNode | undefined): readonly SmtNode[] | undefined => (node?.kind === "list" ? node.items : undefined)

const MAX_LET_DEPTH = 1024
type Scope = ReadonlyMap<string, SmtNode>

/** Replace `let` variables by their values. Bindings of one `let` are parallel. Binders other than `let` are not values. */
const expandLets = (node: SmtNode, scope: Scope, depth = 0): SmtNode | undefined => {
  if (depth > MAX_LET_DEPTH) return undefined
  if (node.kind !== "list") return (node.kind === "string" ? undefined : scope.get(node.text)) ?? node
  const [head, bindings, body] = node.items
  if (["forall", "exists", "lambda", "match"].some((binder) => isAtom(head, binder))) return node
  if (isAtom(head, "let")) {
    const pairs = listOf(bindings)
    if (pairs === undefined || body === undefined || node.items.length !== 3) return undefined
    const inner = new Map(scope)
    for (const pair of pairs) {
      const [name, value, extra] = listOf(pair) ?? []
      const id = symbolName(name)
      const expanded = value === undefined ? undefined : expandLets(value, scope, depth + 1)
      if (id === undefined || expanded === undefined || extra !== undefined) return undefined
      inner.set(id, expanded)
    }
    return expandLets(body, inner, depth + 1)
  }
  const items: SmtNode[] = []
  for (const item of node.items) {
    const expanded = expandLets(item, scope, depth + 1)
    if (expanded === undefined) return undefined
    items.push(expanded)
  }
  return { kind: "list", items }
}

/** One term with its `let` bindings expanded, or undefined when the text is not exactly one complete term. */
export const readSmtTerm = (source: string): SmtNode | undefined => {
  const nodes = readSmtNodes(source)
  return nodes?.length === 1 ? expandLets(nodes[0]!, new Map()) : undefined
}

/** Canonical text with single spaces. Use it to compare sorts. */
export const printSmtNode = (node: SmtNode): string => {
  if (node.kind === "atom") return node.text
  if (node.kind === "quoted") return `|${node.text}|`
  if (node.kind === "string") return `"${node.text.replaceAll('"', '""')}"`
  return `(${node.items.map(printSmtNode).join(" ")})`
}

export interface SmtBinding {
  /** Canonical sort text. A `get-value` response has no sort. */
  readonly sort?: string
  readonly value: SmtNode
}

/** Constants of a complete model. A name that is absent was not constrained by the solver. */
export type SmtModel = ReadonlyMap<string, SmtBinding>

const isIgnoredModelForm = (head: SmtNode | undefined): boolean => head?.kind === "atom" && (/^(?:declare|define)-/.test(head.text) || head.text === "forall")

/**
 * Read a `(get-model)` or `(get-value ...)` response: `((define-fun ...) ...)`, the older
 * `(model ...)` form, bare definitions, or `((name value) ...)` pairs. Functions with parameters
 * are not constants and are skipped. Returns undefined when the response is missing, malformed,
 * truncated, an error, or contradicts itself.
 */
export const readSmtModel = (source: string | undefined): SmtModel | undefined => {
  const nodes = source === undefined ? undefined : readSmtNodes(source)
  if (nodes === undefined || nodes.length === 0) return undefined
  const model = new Map<string, SmtBinding>()
  const add = (name: string | undefined, raw: SmtNode | undefined, sort?: SmtNode): boolean => {
    const value = raw === undefined ? undefined : expandLets(raw, new Map())
    if (name === undefined || value === undefined || model.has(name)) return false
    model.set(name, { value, ...(sort === undefined ? {} : { sort: printSmtNode(sort) }) })
    return true
  }
  const define = (form: readonly SmtNode[]): boolean => {
    const parameters = listOf(form[2])
    if (form.length !== 5 || parameters === undefined) return false
    return parameters.length > 0 || add(symbolName(form[1]), form[4], form[3])
  }
  for (const node of nodes) {
    const items = listOf(node)
    if (items === undefined) return undefined
    if (isAtom(items[0], "define-fun")) {
      if (!define(items)) return undefined
      continue
    }
    for (const entry of isAtom(items[0], "model") ? items.slice(1) : items) {
      const form = listOf(entry)
      if (form === undefined) return undefined
      if (isAtom(form[0], "define-fun")) {
        if (!define(form)) return undefined
      } else if (!isIgnoredModelForm(form[0]) && (form.length !== 2 || !add(form[0] === undefined ? undefined : (symbolName(form[0]) ?? printSmtNode(form[0])), form[1])))
        return undefined
    }
  }
  return model
}

/** True when a response holds only `(error ...)` forms. */
export const isSmtError = (source: string): boolean => {
  const nodes = readSmtNodes(source)
  return nodes !== undefined && nodes.length > 0 && nodes.every((node) => isAtom(listOf(node)?.[0], "error"))
}

export const smtBoolean = (node: SmtNode | undefined): boolean | undefined => (isAtom(node, "true") ? true : isAtom(node, "false") ? false : undefined)

/** Numerator and positive denominator in lowest terms. */
export type SmtRational = readonly [bigint, bigint]

const ratio = (num: bigint, den: bigint): SmtRational | undefined => {
  if (den === 0n) return undefined
  let a = num < 0n ? -num : num
  let b = den < 0n ? -den : den
  while (b !== 0n) [a, b] = [b, a % b]
  const scale = den < 0n ? -a : a
  return [num / scale, den / scale]
}

/** Numerals, decimals, `(- x)`, `(/ x y)` and `(to_real x)`. An approximate value such as `1.41?` is not a rational. */
export const smtRational = (node: SmtNode | undefined): SmtRational | undefined => {
  if (node?.kind === "atom") {
    const parts = /^(-?)(\d+)(?:\.(\d+))?$/.exec(node.text)
    if (parts === null) return undefined
    const fraction = parts[3] ?? ""
    const digits = BigInt(parts[2]! + fraction)
    return ratio(parts[1] === "-" ? -digits : digits, 10n ** BigInt(fraction.length))
  }
  const [head, left, right, extra] = listOf(node) ?? []
  const a = left === undefined ? undefined : smtRational(left)
  if (a === undefined || extra !== undefined) return undefined
  if (right === undefined) return isAtom(head, "-") ? [-a[0], a[1]] : isAtom(head, "to_real") ? a : undefined
  const b = isAtom(head, "/") ? smtRational(right) : undefined
  return b === undefined ? undefined : ratio(a[0] * b[1], a[1] * b[0])
}

/** An integer value of sort Int, or of sort Real with denominator one. */
export const smtInteger = (node: SmtNode | undefined): bigint | undefined => {
  const value = smtRational(node)
  return value?.[1] === 1n ? value[0] : undefined
}

/** The nearest available JavaScript number. Use `smtRational` when the exact value matters. */
export const smtReal = (node: SmtNode | undefined): number | undefined => {
  const value = smtRational(node)
  const number = value === undefined ? undefined : Number(value[0]) / Number(value[1])
  return Number.isFinite(number) ? number : undefined
}

/** SMT-LIB 2.6 string value with `\u{X}` and `\uXXXX` escapes decoded. */
export const smtString = (node: SmtNode | undefined): string | undefined => {
  if (node?.kind !== "string") return undefined
  let valid = true
  const text = node.text.replace(/\\u(?:\{([\da-fA-F]{1,5})\}|([\da-fA-F]{4}))/g, (_, long: string | undefined, short: string | undefined) => {
    const code = Number.parseInt(long ?? short!, 16)
    if (code > 0x10ffff) valid = false
    return valid ? String.fromCodePoint(code) : ""
  })
  return valid ? text : undefined
}

/** A bit-vector value in binary, hexadecimal or `(_ bvN width)` notation. */
export const smtBits = (node: SmtNode | undefined, width: number): bigint | undefined => {
  if (node?.kind === "atom") {
    const binary = /^#b([01]+)$/.exec(node.text)?.[1]
    const hex = /^#x([\da-fA-F]+)$/.exec(node.text)?.[1]
    if (binary !== undefined) return binary.length === width ? BigInt(`0b${binary}`) : undefined
    return hex !== undefined && hex.length * 4 === width ? BigInt(`0x${hex}`) : undefined
  }
  const [head, digits, size, extra] = listOf(node) ?? []
  const decimal = digits?.kind === "atom" ? /^bv(\d+)$/.exec(digits.text)?.[1] : undefined
  if (!isAtom(head, "_") || decimal === undefined || !isAtom(size, String(width)) || extra !== undefined) return undefined
  const value = BigInt(decimal)
  return value < 1n << BigInt(width) ? value : undefined
}

const SPECIAL_FLOATS: ReadonlyMap<string, number> = new Map([
  ["(_ NaN 11 53)", NaN],
  ["(_ +oo 11 53)", Infinity],
  ["(_ -oo 11 53)", -Infinity],
  ["(_ +zero 11 53)", 0],
  ["(_ -zero 11 53)", -0],
])

const fromBits = (bits: bigint): number => {
  const view = new DataView(new ArrayBuffer(8))
  view.setBigUint64(0, bits)
  return view.getFloat64(0)
}

/** The Float64 whose IEEE-754 pattern is this 64-bit vector. */
export const smtFloat64Bits = (node: SmtNode | undefined): number | undefined => {
  const bits = smtBits(node, 64)
  return bits === undefined ? undefined : fromBits(bits)
}

/** A `(_ FloatingPoint 11 53)` value: `(fp s e m)`, a special value, or `((_ to_fp 11 53) bits)`. */
export const smtFloat64 = (node: SmtNode | undefined): number | undefined => {
  const items = listOf(node)
  if (node === undefined || items === undefined || items.length > 4) return undefined
  if (items.length === 2 && listOf(items[0])?.length === 4 && printSmtNode(items[0]!) === "(_ to_fp 11 53)") return smtFloat64Bits(items[1])
  if (isAtom(items[0], "_")) return SPECIAL_FLOATS.get(printSmtNode(node))
  if (!isAtom(items[0], "fp") || items.length !== 4) return undefined
  const sign = smtBits(items[1], 1)
  const exponent = smtBits(items[2], 11)
  const fraction = smtBits(items[3], 52)
  return sign === undefined || exponent === undefined || fraction === undefined ? undefined : fromBits((sign << 63n) | (exponent << 52n) | fraction)
}

/** Text of a Bool or Int value for a witness, for example `true` or `-5`. */
export const smtScalarText = (node: SmtNode | undefined): string | undefined => (smtBoolean(node) ?? smtInteger(node))?.toString()

/** The string value of one constant in a model. */
export const readSmtString = (source: string | undefined, name: string): string | undefined => smtString(readSmtModel(source)?.get(name)?.value)

/** The integer value of one constant in a model. */
export const readSmtInteger = (source: string | undefined, name: string): bigint | undefined => smtInteger(readSmtModel(source)?.get(name)?.value)
