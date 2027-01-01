import { isSelector, type MessagePart, type SelectorPart } from "./message"
import { PLURAL_CATEGORIES, type I18nLocaleProfile, type PluralCategory } from "./types"

const MAX_MESSAGE_PATHS = 4096
const signatureKey = (part: SelectorPart): string => JSON.stringify([part.id, part.kind, part.offset])

interface Violation {
  readonly detail: unknown
  readonly message: string
}

interface ConstraintResult {
  readonly checked: number
  readonly violations: readonly Violation[]
  readonly incomplete?: string
}

const selectorsIn = (parts: readonly MessagePart[]): SelectorPart[] => {
  const result: SelectorPart[] = []
  for (const part of parts) {
    if (!isSelector(part)) continue
    result.push(part)
    for (const body of part.cases.values()) result.push(...selectorsIn(body))
  }
  return result
}

export const checkMessagePlurals = (parts: readonly MessagePart[], locale: I18nLocaleProfile): ConstraintResult => {
  let checked = 0
  const violations: Violation[] = []
  for (const part of selectorsIn(parts)) {
    if (part.kind === "select") continue
    const required = part.kind === "plural" ? locale.cardinal : locale.ordinal
    for (const category of required) {
      checked++
      if (!part.cases.has(category)) {
        violations.push({ message: `Argument "${part.id}" has no "${category}" ${part.kind} branch.`, detail: { argument: part.id, category, type: part.kind } })
      }
    }
    for (const label of part.cases.keys()) {
      checked++
      if (!label.startsWith("=") && !PLURAL_CATEGORIES.includes(label as PluralCategory)) {
        violations.push({ message: `Argument "${part.id}" has an invalid plural category "${label}".`, detail: { argument: part.id, category: label, type: part.kind } })
      }
    }
  }
  return { checked, violations }
}

const resolveParts = (message: readonly MessagePart[], choices: ReadonlyMap<string, string>): MessagePart[] => {
  const resolved: MessagePart[] = []
  for (const part of message) {
    resolved.push(part)
    if (isSelector(part)) {
      const branch = choices.get(signatureKey(part)) ?? "other"
      resolved.push(...resolveParts(part.cases.get(branch) ?? part.cases.get("other") ?? [], choices))
    }
  }
  return resolved
}

const signatures = (parts: readonly MessagePart[], choices: ReadonlyMap<string, string>): Set<string> => {
  const required = new Set<string>()
  let nextPrintf = 1
  for (const part of resolveParts(parts, choices)) {
    if (isSelector(part)) {
      required.add(`{${part.id}, ${part.kind}${part.offset === 0 ? "" : `, offset:${part.offset}`}}`)
    } else if (part.kind === "argument") {
      required.add(`{${part.id}${part.format === "value" ? "" : `, ${part.format}`}}`)
    } else if (part.kind === "printf") {
      required.add(`%${part.index ?? nextPrintf++}$${part.format}`)
    }
  }
  return required
}

const messageChoices = (parts: readonly MessagePart[]): Map<string, Set<string>> => {
  const domains = new Map<string, Set<string>>()
  for (const part of selectorsIn(parts)) {
    const key = signatureKey(part)
    const domain = domains.get(key) ?? new Set<string>()
    for (const label of part.cases.keys()) domain.add(label)
    domains.set(key, domain)
  }
  return domains
}

/** Compare required arguments for all selector-label combinations, using each message's "other" fallback. */
export const comparePlaceholders = (source: readonly MessagePart[], target: readonly MessagePart[]): ConstraintResult => {
  const obligations = [...messageChoices([...source, ...target])]
  const cases: Map<string, string>[] = [new Map()]
  for (const [selectorKey, labels] of obligations) {
    if (cases.length * labels.size > MAX_MESSAGE_PATHS) {
      return { checked: 0, violations: [], incomplete: `Message selector product exceeds ${MAX_MESSAGE_PATHS} paths.` }
    }
    const prior = cases.splice(0)
    for (const choice of prior) {
      for (const label of labels) cases.push(new Map([...choice, [selectorKey, label]]))
    }
  }
  const violations: Violation[] = []
  let checked = 0
  for (const choices of cases) {
    checked++
    const sourceArgs = signatures(source, choices)
    const targetArgs = signatures(target, choices)
    const missing = [...sourceArgs].filter((arg) => !targetArgs.has(arg)).sort()
    const extra = [...targetArgs].filter((arg) => !sourceArgs.has(arg)).sort()
    if (missing.length || extra.length) {
      const branches = [...choices].map(([key, label]) => ({ selector: JSON.parse(key) as readonly [string, string, number], label }))
      violations.push({
        message: `Placeholder mismatch (missing: [${missing.join(", ")}], extra: [${extra.join(", ")}]).`,
        detail: { missing, extra, branches },
      })
      break
    }
  }
  return { checked, violations }
}

const isAsciiLetter = (code: number): boolean => (code >= 65 && code <= 90) || (code >= 97 && code <= 122)
const isHtmlSpace = (char: string | undefined): boolean => char === " " || char === "\t" || char === "\n" || char === "\r" || char === "\f"

const htmlTagEnd = (text: string, begin: number): number => {
  let quote = ""
  let state: "tagName" | "attributeName" | "afterName" | "beforeValue" | "unquoted" = "tagName"
  for (let i = begin; i < text.length; i++) {
    const char = text[i]!
    if (quote) {
      if (char === quote) {
        quote = ""
        state = "afterName"
      }
      continue
    }
    if (char === ">") return i + 1
    if (state === "tagName" || state === "unquoted") {
      if (isHtmlSpace(char) || (state === "tagName" && char === "/")) state = "afterName"
    } else if (state === "beforeValue") {
      if (isHtmlSpace(char)) continue
      if (char === '"' || char === "'") quote = char
      else state = "unquoted"
    } else if (char === "=") state = "beforeValue"
    else if (isHtmlSpace(char) || char === "/") state = "afterName"
    else state = "attributeName"
  }
  return -1
}

/** Inspect the HTML data-state transitions that can emit a tag, declaration or comment token. */
const htmlViolation = (text: string): Violation | undefined => {
  for (let i = text.indexOf("<"); i >= 0; i = text.indexOf("<", i + 1)) {
    const next = text[i + 1]
    const endTag = next === "/" ? text[i + 2] : undefined
    const bogusEndTag = endTag !== undefined && endTag !== ">" && !isAsciiLetter(endTag.charCodeAt(0))
    if (next === "!" || next === "?" || bogusEndTag) {
      return { message: "Contains raw HTML markup.", detail: { offset: i, token: text.slice(i, i + 10) } }
    }
    const name = next === "/" ? i + 2 : i + 1
    if (!isAsciiLetter(text.charCodeAt(name))) continue
    const end = htmlTagEnd(text, name)
    if (end >= 0) return { message: "Contains a raw HTML tag.", detail: { offset: i, token: text.slice(i, end) } }
  }
  return undefined
}

const PARAGRAPH_BREAKS = new Set([0x000a, 0x000d, 0x001c, 0x001d, 0x001e, 0x0085, 0x2029])

/** Require balanced directional isolates within a paragraph and reject embeddings and overrides. */
const bidiViolation = (text: string): Violation | undefined => {
  const isolates: number[] = []
  const violation = (offset: number, message: string): Violation => ({
    message,
    detail: { offset, codePoint: `U+${text.charCodeAt(offset).toString(16).toUpperCase().padStart(4, "0")}` },
  })
  for (let i = 0; i < text.length; i++) {
    const cp = text.charCodeAt(i)
    if (cp >= 0x202a && cp <= 0x202e) return violation(i, "Contains an unsafe BiDi embedding, override, or terminator.")
    if (cp >= 0x2066 && cp <= 0x2068) {
      if (isolates.length >= 125) return violation(i, "Exceeds the BiDi directional isolate depth limit.")
      isolates.push(i)
    } else if (cp === 0x2069) {
      if (isolates.pop() === undefined) return violation(i, "Contains an unmatched BiDi isolate terminator.")
    } else if (PARAGRAPH_BREAKS.has(cp) && isolates.length) {
      return violation(isolates[0]!, "Contains a BiDi directional isolate that crosses a paragraph boundary.")
    }
  }
  return isolates.length ? violation(isolates[0]!, "Contains an unclosed BiDi directional isolate.") : undefined
}

export const checkMessageSafety = (
  parts: readonly MessagePart[],
  allowHtml: boolean
): { readonly checked: number; readonly html?: Violation; readonly bidi?: Violation; readonly incomplete?: string } => {
  const choices = [...messageChoices(parts)]
  const paths: Map<string, string>[] = [new Map()]
  for (const [key, labels] of choices) {
    if (paths.length * labels.size > MAX_MESSAGE_PATHS) {
      return { checked: 0, incomplete: `Message safety selector product exceeds ${MAX_MESSAGE_PATHS} paths.` }
    }
    const prior = paths.splice(0)
    for (const path of prior) {
      for (const label of labels) paths.push(new Map([...path, [key, label]]))
    }
  }
  let html: Violation | undefined
  let bidi: Violation | undefined
  let checked = 0
  for (const path of paths) {
    const text = resolveParts(parts, path)
      .filter((part) => !isSelector(part))
      .map((part) => (part.kind === "text" ? part.text : "\ufffc"))
      .join("")
    if (!allowHtml && !html) {
      checked++
      html = htmlViolation(text)
    }
    if (!bidi) {
      checked++
      bidi = bidiViolation(text)
    }
  }
  return { checked, ...(html ? { html } : {}), ...(bidi ? { bidi } : {}) }
}
