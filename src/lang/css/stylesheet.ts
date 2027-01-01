// Lower one lightningcss syntax tree into the stylesheet model.
import type { DeclarationBlock, MediaQuery, Rule } from "lightningcss"
import { resolveCssPath } from "../../extract/css/paths"
import { declarationName, printDeclaration } from "./declaration"
import { cssEngine, encodeCss, missingCssParser, type TypedDeclaration, type TypedStyleSheet } from "./engine"
import { percentAmount, singlePrecisionSafe } from "./exact"
import type {
  AnimationFrame,
  CssContext,
  CssSelector,
  CssSite,
  CssSource,
  Declaration,
  FontFaceRule,
  KeyframesRule,
  MediaCondition,
  OpaqueCondition,
  StyleRule,
  Stylesheets,
} from "./model"
import { sourcePositions, type SourceDeclaration, type SourcePositions } from "./positions"
import { readSelectors } from "./selector"
import { componentValueLists, isSymbol, splitCss, tokenizeCss, cssText, type CssToken } from "./tokens"

interface ParsedFile {
  readonly rules: readonly Rule[]
  readonly positions?: SourcePositions
  /** A value printed by lightningcss can differ from the authored value. */
  readonly lossy: boolean
  readonly failure?: { readonly line: number; readonly message: string }
}

const parsedFiles = new Map<string, ParsedFile>()

const parseFile = (source: string): ParsedFile => {
  const cached = parsedFiles.get(source)
  if (cached !== undefined) return cached
  const engine = cssEngine()
  if (engine === undefined) return { rules: [], lossy: true, failure: { line: 1, message: `Cannot read CSS: ${missingCssParser}.` } }
  const read = (errorRecovery: boolean): readonly Rule[] => {
    let sheet: TypedStyleSheet | undefined
    engine.transform({ filename: "input.css", code: encodeCss(source), errorRecovery, visitor: { StyleSheet: (tree) => void (sheet = tree) } })
    return sheet?.rules ?? []
  }
  let rules: readonly Rule[] = []
  let failure: ParsedFile["failure"]
  try {
    rules = read(false)
  } catch (error) {
    const line = (error as { readonly loc?: { readonly line?: number } }).loc?.line ?? 1
    failure = { line, message: `The stylesheet has a syntax error and was read with error recovery: ${error instanceof Error ? error.message : String(error)}.` }
    try {
      rules = read(true)
    } catch {
      rules = []
    }
  }
  const positions = sourcePositions(source)
  const result: ParsedFile = {
    rules,
    lossy: !singlePrecisionSafe(source) || /(?:rgba?|hsla?|hwb|lab|lch|color|color-mix|light-dark|calc|min|max|clamp)\(/i.test(source),
    ...(positions === undefined ? {} : { positions }),
    ...(failure === undefined ? {} : { failure }),
  }
  if (parsedFiles.size >= 64) parsedFiles.delete(parsedFiles.keys().next().value!)
  parsedFiles.set(source, result)
  return result
}

const mediaCondition = (queries: readonly MediaQuery[], text: string): MediaCondition => ({ text, queries, valid: queries.length > 0 || text === "" })

/** Parse a media query list from a `media` attribute or option. */
export const parseMediaCondition = (text: string): MediaCondition => {
  const trimmed = text.trim()
  const { rules, failure } = parseFile(`@media ${trimmed}{}`)
  const rule = rules[0]
  return failure === undefined && rules.length === 1 && rule?.type === "media"
    ? mediaCondition(rule.value.query.mediaQueries, trimmed)
    : { text: trimmed, queries: [], valid: false }
}

/** Rules that never style an element of the page through the author cascade. */
const inertRules = new Set<Rule["type"]>(["page", "counter-style", "viewport", "font-palette-values", "font-feature-values", "view-transition", "ignored"])

/** Declarations of one authored block. Nested declaration groups take the next items in turn. */
interface Queue {
  readonly items: readonly SourceDeclaration[] | undefined
  next: number
}

interface Frame {
  readonly context: CssContext
  readonly depth: number
  readonly parents?: readonly CssSelector[]
  readonly queue?: Queue
}

type Draft = { -readonly [Key in keyof Declaration]: Declaration[Key] }

export class StylesheetBuilder {
  readonly #available: ReadonlyMap<string, CssSource>
  readonly #active = new Set<string>()
  readonly #rules: StyleRule[] = []
  readonly #keyframes: KeyframesRule[] = []
  readonly #fonts: FontFaceRule[] = []
  readonly #issues: (CssSite & { readonly message: string })[] = []
  readonly #registered = new Set<string>()
  readonly #layers = new Map<string, Map<string, number>>()
  readonly #values: { readonly draft: Draft; readonly text: string; readonly line: number }[] = []
  #order = 0

  constructor(available: readonly CssSource[]) {
    this.#available = new Map(available.map((source) => [source.filePath.replace(/^\.\//, ""), source]))
  }

  finish(): Stylesheets {
    const values = componentValueLists(this.#values.map(({ text, line }) => ({ text, line })))
    for (const [index, { draft, text, line }] of this.#values.entries()) draft.value = values[index] ?? tokenizeCss(text, line)
    return {
      rules: this.#rules,
      keyframes: this.#keyframes,
      issues: this.#issues,
      registeredProperties: this.#registered,
      ...(this.#fonts.length === 0 ? {} : { fonts: this.#fonts }),
    }
  }

  #issue(file: string, line: number, message: string): void {
    this.#issues.push({ file, line, message })
  }

  source(source: CssSource, context: CssContext, depth: number): void {
    const file = source.filePath
    if (source.source.length > 4_000_000) return this.#issue(file, 1, "Stylesheet exceeds the four-million-character parsing limit.")
    if (depth > 30) return this.#issue(file, 1, "@import depth exceeds 30 stylesheets.")
    const parsed = parseFile(source.source)
    if (parsed.failure !== undefined) this.#issue(file, parsed.failure.line, parsed.failure.message)
    this.#active.add(file)
    const media = source.media === undefined ? context.media : [...context.media, parseMediaCondition(source.media)]
    new FileReader(this, parsed, file).read(parsed.rules, { context: { ...context, media }, depth: 0 })
    this.#active.delete(file)
  }

  imported(file: string, line: number, reference: string, context: CssContext): void {
    const path = resolveCssPath(file, reference)
    const source = path === undefined ? undefined : this.#available.get(path)
    if (source === undefined || this.#active.has(source.filePath)) this.#issue(file, line, `@import '${reference}' is unresolved or circular in the supplied stylesheet snapshot.`)
    else this.source(source, context, this.#active.size)
  }

  layer(parent: readonly number[], names: readonly string[] | null | undefined): readonly number[] {
    let path = parent
    for (const part of names ?? [`anonymous-${this.#order++}`]) {
      const key = path.join(".")
      const siblings = this.#layers.get(key) ?? new Map<string, number>()
      this.#layers.set(key, siblings)
      const id = siblings.get(part) ?? siblings.size
      siblings.set(part, id)
      path = [...path, id]
    }
    return path
  }

  declare(file: string, line: number, property: string, important: boolean, text: string, valueLine: number): Declaration {
    const draft: Draft = { property, value: [], important, order: this.#order++, file, line }
    this.#values.push({ draft, text, line: valueLine })
    return draft
  }

  nextOrder = (): number => this.#order++
  rule = (rule: StyleRule): void => void this.#rules.push(rule)
  keyframes = (rule: KeyframesRule): void => void this.#keyframes.push(rule)
  font = (rule: FontFaceRule): void => void this.#fonts.push(rule)
  register = (name: string): void => void this.#registered.add(name)
  problem = (file: string, line: number, message: string): void => this.#issue(file, line, message)
}

class FileReader {
  readonly #namespaces = new Map<string, string>()

  constructor(
    private readonly out: StylesheetBuilder,
    private readonly parsed: ParsedFile,
    private readonly file: string
  ) {}

  private declarations(block: DeclarationBlock | undefined, queue: Queue | undefined, line: number): readonly Declaration[] {
    const normal = block?.declarations ?? []
    const important = block?.importantDeclarations ?? []
    const count = normal.length + important.length
    if (count === 0) return []
    const authored = queue?.items?.slice(queue.next, queue.next + count)
    const pending = { normal: [...normal], important: [...important] }
    const paired = authored?.map((item) => ({ item, typed: (item.important ? pending.important : pending.normal).shift() }))
    if (paired?.length === count && paired.every(({ item, typed }) => typed !== undefined && declarationName(typed).toLowerCase() === item.name.toLowerCase())) {
      queue!.next += count
      return paired.flatMap(({ item, typed }) => this.declare(typed!, item.important, item.value, item.line, item.valueLine))
    }
    if (queue !== undefined) queue.next = Number.MAX_SAFE_INTEGER
    if (this.parsed.lossy) this.out.problem(this.file, line, "Declarations have no source position, and the parser can change their numbers or colors.")
    // Importance separates the two lists in the cascade, so their relative order has no effect.
    return [...normal.map((typed) => ({ typed, flag: false })), ...important.map((typed) => ({ typed, flag: true }))].flatMap(({ typed, flag }) => {
      const text = printDeclaration(typed)
      if (text !== undefined) return this.declare(typed, flag, text, line, line)
      this.out.problem(this.file, line, `Cannot read the value of '${declarationName(typed)}'.`)
      return []
    })
  }

  private declare(typed: TypedDeclaration, important: boolean, text: string, line: number, valueLine: number): readonly Declaration[] {
    const name = declarationName(typed)
    const custom = name.startsWith("--")
    return text === "" && !custom ? [] : [this.out.declare(this.file, line, custom ? name : name.toLowerCase(), important, text, valueLine)]
  }

  private prelude(loc: { readonly line: number; readonly column: number }): string | undefined {
    return this.parsed.positions?.prelude(loc.line, loc.column)
  }

  private queue(loc: { readonly line: number; readonly column: number }): Queue {
    return { items: this.parsed.positions?.block(loc.line, loc.column), next: 0 }
  }

  private opaque(frame: Frame, loc: { readonly line: number; readonly column: number }, label: string, extra: Partial<OpaqueCondition> = {}): Frame {
    const condition: OpaqueCondition = { text: this.prelude(loc) ?? label, ...extra }
    return this.inside(frame, loc, { ...frame.context, opaque: [...frame.context.opaque, condition] })
  }

  /** Enter a grouping rule. Its direct declarations belong to the enclosing style rule. */
  private inside(frame: Frame, loc: { readonly line: number; readonly column: number }, context: CssContext): Frame {
    return { ...frame, context, depth: frame.depth + 1, queue: this.queue(loc) }
  }

  read(rules: readonly Rule[], frame: Frame): void {
    const { context, depth } = frame
    if (depth > 40) {
      const loc = rules
        .map((rule) => ("value" in rule && typeof rule.value === "object" && rule.value !== null && "loc" in rule.value ? rule.value.loc : undefined))
        .find((item) => item !== undefined)
      return this.out.problem(this.file, (loc?.line ?? 0) + 1, "CSS nesting exceeds 40 levels.")
    }
    for (const rule of rules) {
      if (inertRules.has(rule.type) || rule.type === "ignored") continue
      if (rule.type === "custom" || !("value" in rule) || rule.value === null) {
        this.out.problem(this.file, 1, "A custom at-rule can change the cascade.")
        continue
      }
      const { loc } = rule.value
      const line = loc.line + 1
      const site = { file: this.file, line }
      switch (rule.type) {
        case "nesting":
          this.read([{ type: "style", value: rule.value.style }], frame)
          break
        case "style": {
          const queue = this.queue(loc)
          const selector = readSelectors(rule.value.selectors, this.prelude(loc), {
            ...(frame.parents === undefined ? {} : { parents: frame.parents }),
            namespaces: this.#namespaces,
            missing: (prefix) => this.out.problem(this.file, line, `Selector uses the undeclared namespace prefix '${prefix}'.`),
          })
          const declarations = this.declarations(rule.value.declarations, queue, line)
          if (declarations.length > 0 || !rule.value.rules?.length) this.out.rule({ ...context, ...site, selector, declarations })
          this.read(rule.value.rules ?? [], { context, depth: depth + 1, parents: selector, queue })
          break
        }
        case "nested-declarations": {
          const declarations = this.declarations(rule.value.declarations, frame.queue, line)
          if (frame.parents === undefined) this.out.problem(this.file, line, "Declarations outside a style rule need a scoping root.")
          else if (declarations.length > 0) this.out.rule({ ...context, ...site, selector: frame.parents, declarations })
          break
        }
        case "media": {
          const text = this.prelude(loc)?.replace(/^@media\s*/i, "")
          const condition = mediaCondition(rule.value.query.mediaQueries, text ?? (rule.value.query.mediaQueries.length === 0 ? "unreadable media query" : "media query"))
          this.read(rule.value.rules, this.inside(frame, loc, { ...context, media: [...context.media, condition] }))
          break
        }
        case "layer-statement":
          for (const name of rule.value.names) this.out.layer(context.layer, name)
          break
        case "layer-block":
          this.read(rule.value.rules, this.inside(frame, loc, { ...context, layer: this.out.layer(context.layer, rule.value.name) }))
          break
        case "supports":
          this.read(rule.value.rules, this.opaque(frame, loc, "@supports", { supports: rule.value.condition }))
          break
        case "container":
        case "starting-style":
        case "moz-document":
          this.read(rule.value.rules, this.opaque(frame, loc, `@${rule.type}`))
          break
        case "scope": {
          const { parents: _outer, ...scoped } = this.opaque(frame, loc, "@scope")
          this.read(rule.value.rules, scoped)
          break
        }
        case "keyframes":
          this.keyframes(rule.value, context, site)
          break
        case "property":
          this.out.register(rule.value.name)
          break
        case "font-face": {
          const authored = this.parsed.positions?.block(loc.line, loc.column) ?? []
          const complete = authored.length === rule.value.properties.length
          const declarations = complete ? authored.map((item) => this.out.declare(this.file, item.line, item.name.toLowerCase(), item.important, item.value, item.valueLine)) : []
          this.out.font({ ...context, ...site, declarations })
          break
        }
        case "import":
          this.import(rule.value, context, line)
          break
        case "namespace":
          this.#namespaces.set(rule.value.prefix ?? "", rule.value.url)
          break
        case "unknown":
          this.out.problem(this.file, line, `The unknown at-rule '@${rule.value.name}' can change the cascade.`)
          break
        default:
          this.out.problem(this.file, line, `The at-rule '@${rule.type}' needs additional cascade semantics.`)
      }
    }
  }

  private import(rule: Extract<Rule, { readonly type: "import" }>["value"], context: CssContext, line: number): void {
    const layered = rule.layer === undefined || rule.layer === null ? context : { ...context, layer: this.out.layer(context.layer, rule.layer.length === 0 ? null : rule.layer) }
    const supports = rule.supports === undefined || rule.supports === null ? [] : [{ text: "supports condition of @import", supports: rule.supports }]
    const queries = rule.media?.mediaQueries ?? []
    this.out.imported(this.file, line, rule.url, {
      ...layered,
      opaque: [...layered.opaque, ...supports],
      media: queries.length === 0 ? layered.media : [...layered.media, { ...mediaCondition(queries, `media condition of @import '${rule.url}'`), precise: !this.parsed.lossy }],
    })
  }

  private keyframes(rule: Extract<Rule, { readonly type: "keyframes" }>["value"], context: CssContext, site: CssSite): void {
    const authored = this.parsed.positions?.frames(rule.loc.line, rule.loc.column)
    const aligned = authored?.length === rule.keyframes.length
    const frames = rule.keyframes.map((frame, index): AnimationFrame => {
      const source = aligned ? authored![index]! : undefined
      const parts = source === undefined ? [] : splitCss(tokenizeCss(source.prelude), (token: CssToken) => isSymbol(token, ","))
      const offsets = frame.selectors.map((selector, at): string => {
        if (selector.type === "from" || selector.type === "to") return selector.type
        if (parts.length === frame.selectors.length) return cssText(parts[at]!)
        if (selector.type === "timeline-range-percentage") return `${selector.value.name} ${percentAmount(selector.value.percentage)}%`
        if (this.parsed.lossy) this.out.problem(this.file, site.line, "A keyframe offset has no source position, and the parser can change its number.")
        return `${percentAmount(selector.value)}%`
      })
      return { offsets, declarations: this.declarations(frame.declarations, source === undefined ? undefined : { items: source.declarations, next: 0 }, site.line) }
    })
    this.out.keyframes({ ...context, ...site, name: rule.name.value, frames, order: this.out.nextOrder() })
  }
}

/** Read stylesheets in cascade order and follow their imports in the available snapshot. */
export const parseStylesheets = (sources: readonly CssSource[], available: readonly CssSource[] = sources): Stylesheets => {
  const builder = new StylesheetBuilder(available)
  for (const file of sources) builder.source(file, { media: [], opaque: [], layer: [], entry: file.filePath }, 0)
  return builder.finish()
}
