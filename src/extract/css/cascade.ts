import type { DocumentElement } from "./document"
import { andTruth, describeConditions, type MediaEnvironment, type MediaModel, type Truth } from "./media"
import {
  assignFact,
  compareSpecificity,
  directBodyChild,
  mayMatchType,
  matchDocumentSelector,
  matchSelector,
  compileSelector,
  ROOT_SELECTOR,
  selectorHasKnownAncestry,
  selectorHasKnownSyntax,
  selectorAncestryFeasible,
  type ElementFacts,
  type DocumentInteraction,
  type Match,
  type Selector,
  type StateMarkers,
} from "./selectors"
import { cssText, isIdent, type CssContext, type CssToken, type Declaration, type KeyframesRule, type StyleRule, type Stylesheets } from "./syntax"

export interface StyledRule extends StyleRule {
  readonly selectors: readonly Selector[]
}

export const indexStyleRules = (sheet: Stylesheets, markers?: StateMarkers): readonly StyledRule[] => {
  const generated = sheet.rules.some((rule) => rule.declarations.some(({ property }) => property === "content" || property === "all"))
  return sheet.rules.map((rule) => ({ ...rule, selectors: rule.selector.map((selector) => compileSelector(selector, markers, generated)) }))
}

export interface StyleAnchor {
  readonly selector: Selector
  readonly rule: StyledRule
}

export const styleAnchors = (rules: readonly StyledRule[], relevant: (property: string) => boolean): readonly StyleAnchor[] => {
  const anchors = new Map<string, StyleAnchor>()
  for (const rule of rules) {
    if (!rule.declarations.some((decl) => relevant(decl.property))) continue
    for (const selector of rule.selectors) {
      const key = JSON.stringify([selector.text, rule.file, rule.line, rule.layer, rule.opaque.map(({ text }) => text), rule.media.map(({ text }) => text)])
      if (!anchors.has(key)) anchors.set(key, { selector, rule })
    }
  }
  return [...anchors.values()]
}

export interface CssCell {
  readonly facts: ElementFacts
  readonly rootFacts: ElementFacts
}
export const emptyCell = (): CssCell => ({ facts: new Map(), rootFacts: new Map() })

export type CssValue<T> =
  | { readonly kind: "value"; readonly value: T; readonly declaration?: Declaration }
  | { readonly kind: "missing" }
  | { readonly kind: "unset"; readonly declaration?: Declaration }
  | { readonly kind: "unknown"; readonly reason: string }

export type Reading<T> = CssValue<T> | { readonly kind: "invalid" }
export const missing: CssValue<never> = { kind: "missing" }
export const unset: CssValue<never> = { kind: "unset" }
export const invalid = { kind: "invalid" } as const
export const unknown = (reason: string): CssValue<never> => ({ kind: "unknown", reason })
export const valueOf = <T>(value: T): CssValue<T> => ({ kind: "value", value })

type Scope = keyof CssCell
type Need = { readonly scope: Scope; readonly atom: NonNullable<Match["atom"]> }
interface Candidate {
  readonly selector: Selector
  readonly rule: StyledRule
  readonly declaration: Declaration
  readonly inline?: true
}

const layerComparison = (a: readonly number[], b: readonly number[]): number => {
  for (let i = 0; i < Math.max(a.length, b.length); i += 1) {
    const first = a[i] ?? Number.MAX_SAFE_INTEGER
    const second = b[i] ?? Number.MAX_SAFE_INTEGER
    if (first !== second) return first - second
  }
  return 0
}

export const compareLayer = (a: Pick<CssContext, "layer">, b: Pick<CssContext, "layer">, important: boolean): number => layerComparison(a.layer, b.layer) * (important ? -1 : 1)

const bucketPriority = (a: Candidate, b: Candidate): number =>
  Number(a.declaration.important) - Number(b.declaration.important) ||
  Number(a.inline === true) - Number(b.inline === true) ||
  compareLayer(a.rule, b.rule, a.declaration.important)
const compareCandidates = (a: Candidate, b: Candidate): number =>
  bucketPriority(a, b) || compareSpecificity(a.selector.specificity, b.selector.specificity) || a.declaration.order - b.declaration.order

export interface DocumentStyleSubject {
  readonly subject: DocumentElement
  readonly root: DocumentElement
  readonly focused?: DocumentElement
  readonly interaction?: DocumentInteraction
}

interface CascadeInput {
  readonly rules: readonly StyledRule[]
  readonly sheet: Stylesheets
  readonly media: MediaModel
  readonly environment: MediaEnvironment
  readonly anchor: Selector
  readonly cell: CssCell
  readonly knownFileOrder: boolean
  readonly document?: DocumentStyleSubject
  readonly inlineDeclarations?: ReadonlyMap<DocumentElement, readonly Declaration[]>
}

const queryMatch = (rule: CssContext, media: MediaModel, env: MediaEnvironment): Match => {
  const active = andTruth([media.applies(rule.media, env), rule.opaque.length === 0 ? true : undefined])
  return active === undefined ? { value: active, reason: `condition needs runtime evidence: ${describeConditions(rule)}` } : { value: active }
}

const mayApplyAwayFromRoot = (selector: Selector): boolean => {
  const root = new Map()
  const other = assignFact(root, { kind: "tag", name: "html" }, false)!
  return matchSelector(selector, selector, other).value !== false
}

export class Cascade {
  readonly input: CascadeInput
  pending: Need | undefined
  readonly #reads = new Map<string, readonly Candidate[]>()
  readonly #matchSelf = new Map<Selector, Match>()
  readonly #matchRoot = new Map<Selector, Match>()
  readonly #conditions = new Map<CssContext, Match>()

  constructor(input: CascadeInput) {
    this.input = input
  }

  private query(context: CssContext): Match {
    const found = this.#conditions.get(context)
    if (found !== undefined) return found
    const match = queryMatch(context, this.input.media, this.input.environment)
    this.#conditions.set(context, match)
    return match
  }

  private matches(selector: Selector, scope: Scope): Match {
    const cache = scope === "facts" ? this.#matchSelf : this.#matchRoot
    const found = cache.get(selector)
    if (found !== undefined) return found
    const { anchor, cell, document } = this.input
    // The rule styles the box of a pseudo-element, which is a different box than the one of the anchor.
    if (document === undefined && selector.pseudo !== undefined && selector !== anchor) return { value: false }
    if (document !== undefined) {
      const result = matchDocumentSelector(selector, scope === "facts" ? document.subject : document.root, document.focused, document.interaction)
      cache.set(selector, result)
      return result
    }
    if (selectorAncestryFeasible(selector) === false) {
      const result = { value: false } as const
      cache.set(selector, result)
      return result
    }
    const facts = scope === "facts" ? cell.facts : assignFact(cell.rootFacts, { kind: "tag", name: "html" }, true)
    const out = facts === undefined ? { value: false } : matchSelector(selector, scope === "facts" ? anchor : ROOT_SELECTOR, facts)
    cache.set(selector, out)
    return out
  }

  anchorMatched(anchor: StyleAnchor): Match {
    const { selector, rule } = anchor
    const media = this.query(rule)
    if (media.value === false) return media
    const matched = this.matches(selector, "facts")
    if (matched.value === false) return matched
    if (matched.value === true && this.input.document === undefined && selectorAncestryFeasible(selector) === false) return { value: false }
    return matched.value === true && this.input.document === undefined && (!selectorHasKnownAncestry(selector) || selectorAncestryFeasible(selector) === undefined)
      ? { value: undefined, reason: `unsupported ancestry in '${selector.text}'` }
      : matched.value !== true
        ? matched
        : media
  }

  request(match: Match, scope: Scope = "facts"): void {
    if (match.atom !== undefined) this.pending ??= { scope, atom: match.atom }
  }

  forParent(): Cascade | undefined {
    const { document } = this.input
    return document?.subject.parent === undefined ? undefined : new Cascade({ ...this.input, document: { ...document, subject: document.subject.parent } })
  }

  hasAncestorDeclaration(property: string, shorthands: readonly string[] = []): boolean {
    const candidates = this.candidates(property, shorthands)
    if (candidates.length === 0) return false
    const document = this.input.document
    if (document !== undefined) {
      for (let ancestor = document.subject.parent; ancestor !== undefined; ancestor = ancestor.parent) {
        if (
          candidates.some(
            ({ selector, rule }) => this.query(rule).value !== false && matchDocumentSelector(selector, ancestor!, document.focused, document.interaction).value !== false
          )
        )
          return true
      }
      return false
    }
    if (directBodyChild(this.input.anchor)) {
      return candidates.some(({ selector, rule }) => this.query(rule).value !== false && mayMatchType(selector, "body"))
    }
    if (this.isRoot() === true) return false
    return candidates.some(({ selector, rule }) => this.query(rule).value !== false && mayApplyAwayFromRoot(selector))
  }

  private isRoot(): Truth {
    const match = this.matches(ROOT_SELECTOR, "facts")
    if (match.value === undefined) this.request(match)
    return match.value
  }

  /** Root declarations are a separate cascade, including root-only theme classes and media. */
  rootValue<T>(property: string, shorthands: readonly string[], lower: (declaration: Declaration) => Reading<T>): CssValue<T> {
    if (this.input.inlineDeclarations === undefined && this.candidates(property, shorthands).length === 0) return missing
    return this.read(property, shorthands, lower, this.isRoot() === true ? "facts" : "rootFacts")
  }

  declarationsFor(property: string, shorthands: readonly string[] = []): readonly Declaration[] {
    return this.candidates(property, shorthands).map(({ declaration }) => declaration)
  }

  private candidates(property: string, shorthands: readonly string[], scope: Scope = "facts"): readonly Candidate[] {
    const key = JSON.stringify([property, shorthands, scope])
    const cached = this.#reads.get(key)
    if (cached !== undefined) return cached
    const names = new Set([property, ...shorthands])
    if (!property.startsWith("--") && property !== "direction" && property !== "unicode-bidi") names.add("all")
    const candidates: Candidate[] = []
    for (const rule of this.input.rules)
      for (const declaration of rule.declarations) {
        if (!names.has(declaration.property)) continue
        for (const selector of rule.selectors) candidates.push({ selector, rule, declaration })
      }
    const { document, inlineDeclarations, anchor } = this.input
    const element = scope === "facts" ? document?.subject : document?.root
    if (element !== undefined) {
      const declarations = inlineDeclarations?.get(element)
      if (declarations !== undefined) {
        const rule: StyledRule = { file: element.file, line: element.line, selector: [], selectors: [anchor], declarations, media: [], opaque: [], layer: [] }
        for (const declaration of declarations) if (names.has(declaration.property)) candidates.push({ rule, selector: anchor, declaration, inline: true })
      }
    }
    candidates.sort((a, b) => compareCandidates(b, a))
    this.#reads.set(key, candidates)
    return candidates
  }

  /** Resolve one cascaded slot. A shorthand reader supplies that slot's value or reset. */
  read<T>(property: string, shorthands: readonly string[], lower: (declaration: Declaration) => Reading<T>, scope: Scope = "facts"): CssValue<T> {
    let winner: { candidate: Candidate; result: CssValue<T> } | undefined
    const undecided: { candidate: Candidate; match: Match }[] = []
    const rolledBack = new Set<string>()
    for (const candidate of this.candidates(property, shorthands, scope)) {
      if (winner !== undefined && bucketPriority(candidate, winner.candidate) < 0) break
      const { declaration, selector, rule } = candidate
      if (!candidate.inline && !declaration.important && rolledBack.has(rule.layer.join("."))) continue
      const media = this.query(rule)
      if (media.value === false) continue
      const matched = candidate.inline ? { value: true } : this.matches(selector, scope)
      if (matched.value === false) continue
      if (media.value === undefined || matched.value === undefined) {
        undecided.push({ candidate, match: media.value === undefined ? media : matched })
        continue
      }
      if (winner !== undefined) {
        if (
          !this.input.knownFileOrder &&
          (rule.entry ?? rule.file) !== (winner.candidate.rule.entry ?? winner.candidate.rule.file) &&
          compareSpecificity(selector.specificity, winner.candidate.selector.specificity) === 0 &&
          (declaration.property !== winner.candidate.declaration.property || cssText(declaration.value) !== cssText(winner.candidate.declaration.value))
        ) {
          const lowerResult = lower(declaration)
          if (lowerResult.kind !== "invalid") return unknown(`cascade order of '${property}' across '${rule.file}' and '${winner.candidate.rule.file}' is unspecified`)
        }
        continue
      }
      if (rule.layer.length > 0 && !this.input.knownFileOrder && this.input.rules.some((item) => item.layer.length > 0 && (item.entry ?? item.file) !== (rule.entry ?? rule.file)))
        return unknown(`cascade layer order for '${property}' across stylesheets is unspecified`)
      if (!candidate.inline && !declaration.important && cssWide(declaration.value) === "revert-layer") {
        rolledBack.add(rule.layer.join("."))
        continue
      }
      const result = lower(declaration)
      if (result.kind !== "invalid") winner = { candidate, result }
    }
    for (const { candidate, match } of undecided) {
      if (winner !== undefined) {
        const win = winner.candidate
        const sameLayer = bucketPriority(candidate, win) === 0
        const sourceAmbiguous =
          !this.input.knownFileOrder &&
          sameLayer &&
          (candidate.rule.entry ?? candidate.rule.file) !== (win.rule.entry ?? win.rule.file) &&
          compareSpecificity(candidate.selector.specificity, win.selector.specificity) === 0
        // Unsupported selector syntax can change specificity. Compare known buckets only in that case.
        if (!sourceAmbiguous && selectorHasKnownSyntax(candidate.selector) && compareCandidates(candidate, win) < 0) continue
        if (candidate.declaration.property === win.declaration.property && cssText(candidate.declaration.value) === cssText(win.declaration.value)) continue
      }
      this.request(match, scope)
      return unknown(match.reason ?? `selector match for '${candidate.selector.text}' can change '${property}'`)
    }
    if (winner === undefined) return missing
    const { result, candidate } = winner
    return result.kind === "value" || result.kind === "unset" ? { ...result, declaration: candidate.declaration } : result
  }

  keyframes(name: string): CssValue<KeyframesRule> {
    const candidates = this.input.sheet.keyframes.filter((frame) => frame.name === name && this.query(frame).value !== false)
    candidates.sort((a, b) => compareLayer(b, a, false) || b.order - a.order)
    const first = candidates[0]
    if (first === undefined) return missing
    if (!this.input.knownFileOrder && candidates.some((item) => (item.entry ?? item.file) !== (first.entry ?? first.file) && compareLayer(item, first, false) === 0))
      return unknown(`order of @keyframes '${name}' across stylesheets is unspecified`)
    if (this.query(first).value !== true) return unknown(`@keyframes '${name}' is conditional on ${describeConditions(first)}`)
    return valueOf(first)
  }
}

interface CaseResult<T> {
  readonly values: readonly T[]
  readonly exceeded: boolean
  readonly explored: number
}

export const visitCascade = <T>(input: Omit<CascadeInput, "cell">, evaluate: (cascade: Cascade) => T | undefined, cap: number): CaseResult<T> => {
  const values: T[] = []
  const awaiting = [emptyCell()]
  let explored = 0
  while (awaiting.length > 0 && explored < cap) {
    const cell = awaiting.pop()!
    explored += 1
    const cascade = new Cascade({ ...input, cell })
    const result = evaluate(cascade)
    const request = cascade.pending
    if (request === undefined) {
      if (result !== undefined) values.push(result)
      continue
    }
    for (const truth of [false, true]) {
      const facts = assignFact(cell[request.scope], request.atom, truth)
      if (facts !== undefined && facts !== cell[request.scope]) awaiting.push({ ...cell, [request.scope]: facts })
    }
  }
  return { values, exceeded: awaiting.length > 0, explored }
}

export const cssWide = (tokens: readonly CssToken[]): string | undefined => {
  if (tokens.length !== 1) return undefined
  for (const keyword of ["inherit", "initial", "unset", "revert", "revert-layer"]) if (isIdent(tokens[0], keyword)) return keyword
  return undefined
}
