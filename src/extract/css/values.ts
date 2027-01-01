import { cssWide, invalid, missing, unknown, unset, valueOf, type Cascade, type CssValue, type Reading } from "./cascade"
import { cssText, isIdent, isSymbol, matchingEnd, topLevelIndex, tokenizeCss, trimCss, type CssToken, type Declaration } from "./syntax"

interface VarCall {
  readonly name: string
  readonly fallback?: readonly CssToken[]
  readonly end: number
}

const isVariableCall = (tokens: readonly CssToken[], index: number): boolean => isIdent(tokens[index], "var") && tokens[index + 1]?.gap !== true && isSymbol(tokens[index + 1], "(")

const variableCall = (tokens: readonly CssToken[], index: number): VarCall | undefined => {
  const end = matchingEnd(tokens, index + 1)
  if (end < 0) return undefined
  const body = tokens.slice(index + 2, end)
  const comma = topLevelIndex(body, 0, (token) => isSymbol(token, ","))
  const head = trimCss(body.slice(0, comma < 0 ? body.length : comma))
  const name = head.length === 1 && head[0]?.kind === "ident" && head[0].value.startsWith("--") ? head[0].value : undefined
  return name === undefined ? undefined : { end, name, ...(comma === -1 ? {} : { fallback: trimCss(body.slice(comma + 1)) }) }
}

const references = (tokens: readonly CssToken[]): readonly string[] => {
  const names = new Set<string>()
  for (let i = 0; i < tokens.length; i += 1) {
    if (!isVariableCall(tokens, i)) continue
    const ref = variableCall(tokens, i)
    if (ref !== undefined) names.add(ref.name)
  }
  return [...names]
}

type Substitution = { readonly tokens: readonly CssToken[]; readonly hasVariables: boolean }

/** Variable references are computed in the declaration's element before inheritance. */
export class StyleValues {
  readonly #style: Cascade
  #parent: StyleValues | undefined
  readonly #rootVariables: Readonly<Record<string, string>>
  readonly #local = new Map<string, CssValue<readonly CssToken[]>>()
  readonly #root = new Map<string, CssValue<readonly CssToken[]>>()
  readonly #computedLocal = new Map<string, CssValue<readonly CssToken[]>>()
  readonly #computedRoot = new Map<string, CssValue<readonly CssToken[]>>()

  constructor(style: Cascade, rootVariables: Readonly<Record<string, string>>) {
    this.#style = style
    this.#rootVariables = rootVariables
  }

  private raw(name: string, root: boolean): CssValue<readonly CssToken[]> {
    const cache = root ? this.#root : this.#local
    const cached = cache.get(name)
    if (cached !== undefined) return cached
    const lower = ({ value }: Declaration): CssValue<readonly CssToken[]> => {
      const wide = cssWide(value)
      if (wide === "initial") return unset
      if (wide === "inherit" || wide === "unset") return missing
      if (wide !== undefined) return unknown(`custom property '${name}' uses ${wide}`)
      return valueOf(value)
    }
    const fromStyle = root ? this.#style.rootValue(name, [], lower) : this.#style.read(name, [], lower)
    cache.set(name, fromStyle)
    return fromStyle
  }

  private isCyclic(name: string, root: boolean): boolean | undefined {
    const seen = new Set<string>()
    const pending = [name]
    while (pending.length > 0) {
      const value = pending.pop()!
      if (seen.has(value)) continue
      if (seen.size > 64) return undefined
      seen.add(value)
      const raw = this.raw(value, root)
      if (raw.kind === "unknown") return undefined
      if (raw.kind !== "value") continue
      for (const reference of references(raw.value)) {
        if (reference === name) return true
        pending.push(reference)
      }
    }
    return false
  }

  private computeVariable(name: string, root: boolean, depth: number): CssValue<readonly CssToken[]> {
    if (depth > 64) return unknown(`custom property references exceed 64 substitutions at '${name}'`)
    const cache = root ? this.#computedRoot : this.#computedLocal
    const cached = cache.get(name)
    if (cached !== undefined) return cached
    if (this.#style.input.sheet.registeredProperties.has(name)) return unknown(`registered custom property '${name}' needs its @property computation rules`)
    const source = this.raw(name, root)
    let result = source
    if (source.kind === "value") {
      const cyclic = this.isCyclic(name, root)
      if (cyclic === true) result = unset
      else if (cyclic === undefined) result = unknown(`variable dependency graph for '${name}' cannot be closed`)
      else {
        const expanded = this.expand(source.value, root, depth + 1)
        result = expanded.kind === "value" ? valueOf(expanded.value.tokens) : expanded
      }
    } else if (source.kind === "missing") {
      if (root) {
        const inherited = this.#rootVariables[name]
        if (inherited !== undefined) {
          const expanded = this.expand(tokenizeCss(inherited), true, depth + 1)
          result = expanded.kind === "value" ? valueOf(expanded.value.tokens) : expanded
        }
      } else if (this.#style.input.document !== undefined) {
        if (this.#parent === undefined) {
          const parent = this.#style.forParent()
          this.#parent = parent === undefined ? undefined : new StyleValues(parent, this.#rootVariables)
        }
        result = this.#parent === undefined ? this.computeVariable(name, true, depth + 1) : this.#parent.computeVariable(name, false, depth + 1)
      } else if (this.#style.hasAncestorDeclaration(name)) {
        result = unknown(`an intermediate ancestor may supply '${name}'`)
      } else {
        result = this.computeVariable(name, true, depth + 1)
      }
    }
    cache.set(name, result)
    return result
  }

  private expand(tokens: readonly CssToken[], root: boolean, depth: number): CssValue<Substitution> {
    if (depth > 64) return unknown("CSS variable fallback exceeds 64 substitutions")
    const out: CssToken[] = []
    let hasVariables = false
    for (let i = 0; i < tokens.length; i += 1) {
      const token = tokens[i]!
      if (!isVariableCall(tokens, i)) {
        out.push(token)
        continue
      }
      hasVariables = true
      const call = variableCall(tokens, i)
      if (call === undefined) return unset
      const resolved = this.computeVariable(call.name, root, depth + 1)
      if (resolved.kind === "unknown") return resolved
      let replacement = resolved.kind === "value" ? resolved.value : undefined
      if (replacement === undefined) {
        if (call.fallback === undefined) return unset
        const fallback = this.expand(call.fallback, root, depth + 1)
        if (fallback.kind !== "value") return fallback
        replacement = fallback.value.tokens
      }
      const separator: CssToken = { kind: "space", text: " ", value: " ", line: token.line }
      out.push(separator, ...replacement, separator)
      if (out.length > 8192) return unknown("CSS variable substitution exceeds 8192 tokens")
      i = call.end
    }
    return valueOf({ tokens: trimCss(out), hasVariables })
  }

  read<T>(property: string, shorthands: readonly string[], lower: (tokens: readonly CssToken[], declaration: Declaration) => Reading<T>, root = false): CssValue<T> {
    const visit = (declaration: Declaration): Reading<T> => {
      const specified = this.expand(declaration.value, root, 0)
      if (specified.kind !== "value") return specified
      const { tokens, hasVariables } = specified.value
      const result = declaration.property === "all" && cssWide(tokens) === undefined ? invalid : lower(tokens, declaration)
      return result.kind === "invalid" && hasVariables ? unset : result
    }
    return root ? this.#style.rootValue(property, shorthands, visit) : this.#style.read(property, shorthands, visit)
  }

  specified(tokens: readonly CssToken[]): CssValue<readonly CssToken[]> {
    const result = this.expand(tokens, false, 0)
    return result.kind === "value" ? valueOf(result.value.tokens) : result
  }
}

export const cssValueText = (tokens: readonly CssToken[]): string => {
  // Whitespace can be introduced at a substitution boundary. A space between tokens
  // is significant, including when a number must be immediately followed by a unit.
  return cssText(tokens)
}

export const nonnegativePx = (tokens: readonly CssToken[]): Reading<number> => {
  const [number, unit] = tokens
  const raw = cssValueText(tokens)
  if (number?.kind !== "number" || tokens.length > 2 || (unit !== undefined && (unit.gap === true || !isIdent(unit, "px"))))
    return unknown(`length '${raw}' does not reduce to CSS pixels`)
  const amount = Number(number.value)
  if (!Number.isFinite(amount) || Math.abs(amount) > 1e9 || (unit === undefined && amount !== 0)) return unknown(`unsupported length '${raw}'`)
  return valueOf(amount)
}

export const sameWord = (tokens: readonly CssToken[], name: string): boolean => tokens.length === 1 && isIdent(tokens[0], name)

export { invalid }
