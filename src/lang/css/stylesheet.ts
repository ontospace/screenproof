// Lower one lightningcss syntax tree into the stylesheet model.
import type { DeclarationBlock, MediaQuery, Rule } from "lightningcss"
import { resolveCssPath } from "../../extract/css/paths"
import { declarationName, typedDeclaration } from "./declaration"
import { cssEngine, encodeCss, missingCssParser, type TypedStyleSheet } from "./engine"
import { singlePrecisionSafe } from "./exact"
import type {
  AnimationFrame,
  CssContext,
  CssSelector,
  CssSite,
  CssSource,
  Declaration,
  FontFaceRule,
  RegisteredProperty,
  KeyframesRule,
  MediaCondition,
  OpaqueCondition,
  StyleRule,
  Stylesheets,
} from "./model"
import { readableSelector, sourceStructure, type SourceDeclaration, type SourceRule, type SourceStructure } from "./positions"
import { readSelectors } from "./selector"
import { componentValues, cssText, isSymbol, splitCss, type CssToken } from "./tokens"

interface ParsedFile {
  readonly rules: readonly Rule[]
  readonly source: SourceStructure
  /** The parser accepted the text without error recovery. */
  readonly clean: boolean
  readonly failure?: string
}

const parsedFiles = new Map<string, ParsedFile>()

/** Read the rules with error recovery. As in a browser, one malformed declaration or rule does not end the stylesheet. */
const parseFile = (text: string): ParsedFile => {
  const cached = parsedFiles.get(text)
  if (cached !== undefined) return cached
  const engine = cssEngine()
  const empty = { rules: [], source: { rules: [], find: () => undefined }, clean: false }
  if (engine === undefined) return { ...empty, failure: `Cannot read CSS: ${missingCssParser}.` }
  const source = text.replace(/^\uFEFF/, "")
  let sheet: TypedStyleSheet | undefined
  let result: ParsedFile
  try {
    const { warnings } = engine.transform({ filename: "input.css", code: encodeCss(source), errorRecovery: true, visitor: { StyleSheet: (tree) => void (sheet = tree) } })
    result = { rules: sheet?.rules ?? [], source: sourceStructure(source), clean: warnings.length === 0 }
  } catch (error) {
    result = { ...empty, failure: `The CSS parser cannot read the stylesheet: ${error instanceof Error ? error.message : String(error)}.` }
  }
  if (parsedFiles.size >= 64) parsedFiles.delete(parsedFiles.keys().next().value!)
  parsedFiles.set(text, result)
  return result
}

const mediaCondition = (queries: readonly MediaQuery[], text: string): MediaCondition => ({ text, queries, valid: queries.length > 0 || text === "" })

/** Parse a media query list from a `media` attribute or option. */
export const parseMediaCondition = (text: string): MediaCondition => {
  const trimmed = text.trim()
  const { rules, clean } = parseFile(`@media ${trimmed}{}`)
  const rule = rules[0]
  return clean && rules.length === 1 && rule?.type === "media" ? mediaCondition(rule.value.query.mediaQueries, trimmed) : { text: trimmed, queries: [], valid: false }
}

/** Rules that never style an element of the page through the author cascade. */
const inertRules = new Set<Rule["type"]>(["page", "counter-style", "viewport", "font-palette-values", "font-feature-values", "view-transition", "ignored"])

/** At-rules that CSS ignores after other rules, or that have no effect on an element. */
const ignoredStatements = new Set(["charset", "import", "namespace"])

const highest = [Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER, Number.MAX_SAFE_INTEGER] as const

/** A selector list that no typed reader accepts can match every element with any specificity. */
const anySelector = (text: string): CssSelector => ({
  text,
  components: [{ type: "universal" }],
  specificity: highest,
})

/** Declarations of one authored block. Nested declaration groups take the next items in turn. */
interface Queue {
  readonly items: readonly SourceDeclaration[]
  next: number
}

interface Frame {
  readonly context: CssContext
  readonly depth: number
  /** The authored rules of this block. */
  readonly authored: readonly SourceRule[]
  readonly parents?: readonly CssSelector[]
  readonly queue?: Queue
}

interface Location {
  readonly line: number
  readonly column: number
}

const ruleLocation = (rule: Rule): Location | undefined => {
  if (rule.type === "nesting") return rule.value.style.loc
  return "value" in rule && typeof rule.value === "object" && rule.value !== null && "loc" in rule.value ? rule.value.loc : undefined
}

/** The declaration groups of a block in source order. */
const declarationGroups = (own: DeclarationBlock | undefined, rules: readonly Rule[]): readonly (readonly TypedGroupItem[])[] =>
  [own, ...rules.map((rule) => (rule.type === "nested-declarations" ? rule.value.declarations : undefined))].map(groupItems)

interface TypedGroupItem {
  readonly name: string
  readonly important: boolean
}

const groupItems = (block: DeclarationBlock | undefined): readonly TypedGroupItem[] => [
  ...(block?.declarations ?? []).map((item) => ({ name: declarationName(item).toLowerCase(), important: false })),
  ...(block?.importantDeclarations ?? []).map((item) => ({ name: declarationName(item).toLowerCase(), important: true })),
]

const singleDeclaration = ({ name, value }: SourceDeclaration): boolean => {
  const typed = typedDeclaration(name, cssText(value))
  return typed !== undefined && declarationName(typed).toLowerCase() === name.toLowerCase()
}

/** Both parsers found the same declarations. Importance separates a typed group into two lists. */
const sameDeclarations = (items: readonly SourceDeclaration[], groups: readonly (readonly TypedGroupItem[])[]): boolean => {
  let next = 0
  for (const group of groups) {
    const part = items.slice(next, next + group.length)
    next += group.length
    const ordered = [...part.filter((item) => !item.important), ...part.filter((item) => item.important)]
    if (ordered.length !== group.length || ordered.some((item, index) => item.name.toLowerCase() !== group[index]!.name || item.important !== group[index]!.important)) return false
  }
  return next === items.length
}

export class StylesheetBuilder {
  readonly #available: ReadonlyMap<string, CssSource>
  readonly #active = new Set<string>()
  readonly #rules: StyleRule[] = []
  readonly #keyframes: KeyframesRule[] = []
  readonly #fonts: FontFaceRule[] = []
  readonly #issues: (CssSite & { readonly message: string })[] = []
  readonly #registered = new Map<string, RegisteredProperty>()
  readonly #layers = new Map<string, Map<string, number>>()
  #order = 0

  constructor(available: readonly CssSource[]) {
    this.#available = new Map(available.map((source) => [source.filePath.replace(/^\.\//, ""), source]))
  }

  finish(): Stylesheets {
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
    if (parsed.failure !== undefined) this.#issue(file, 1, parsed.failure)
    this.#active.add(file)
    const media = source.media === undefined ? context.media : [...context.media, parseMediaCondition(source.media)]
    new FileReader(this, parsed, file).read(parsed.rules, { context: { ...context, media }, depth: 0, authored: parsed.source.rules })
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

  declare(file: string, { name, value, important, line }: SourceDeclaration): Declaration {
    return { property: name.startsWith("--") ? name : name.toLowerCase(), value, important, order: this.#order++, file, line }
  }

  nextOrder = (): number => this.#order++
  rule = (rule: StyleRule): void => void this.#rules.push(rule)
  keyframes = (rule: KeyframesRule): void => void this.#keyframes.push(rule)
  font = (rule: FontFaceRule): void => void this.#fonts.push(rule)
  register = (name: string, property: RegisteredProperty): void => void this.#registered.set(name, property)
  problem = (file: string, line: number, message: string): void => this.#issue(file, line, message)
}

class FileReader {
  readonly #namespaces = new Map<string, string>()

  constructor(
    private readonly out: StylesheetBuilder,
    private readonly parsed: ParsedFile,
    private readonly file: string
  ) {}

  private declare(items: readonly SourceDeclaration[]): readonly Declaration[] {
    return items.filter((item) => item.value.length > 0 || item.name.startsWith("--")).map((item) => this.out.declare(this.file, item))
  }

  /** The authored declarations of one typed group. */
  private declarations(block: DeclarationBlock | undefined, queue: Queue | undefined): readonly Declaration[] {
    if (queue === undefined) return []
    const start = queue.next
    queue.next += groupItems(block).length
    return this.declare(queue.items.slice(start, queue.next))
  }

  /** The declarations of a block, when both parsers agree. Otherwise the rule applies under an unproved condition. */
  private queue(loc: Location, own: DeclarationBlock | undefined, rules: readonly Rule[], context: CssContext, selector: readonly CssSelector[] | undefined): Queue | undefined {
    const source = this.parsed.source.find(loc)
    const groups = declarationGroups(own, rules)
    if (source !== undefined && sameDeclarations(source.declarations, groups)) return { items: source.declarations, next: 0 }
    const names = new Set(source?.declarations.map((item) => item.name.toLowerCase()))
    const line = loc.line + 1
    if (source === undefined || selector === undefined || groups.flat().some((item) => !names.has(item.name)))
      this.out.problem(this.file, line, "The CSS parsers disagree about the declarations of this rule.")
    else if (rules.every((rule) => rule.type === "nested-declarations") && source.declarations.every(singleDeclaration))
      // lightningcss loses the declarations before a discarded nested rule, and it accepts each of them alone.
      this.out.rule({ ...context, file: this.file, line, selector, declarations: this.declare(source.declarations) })
    else this.unproved(source, context, selector, `the declarations of '${source.prelude}', which the CSS parsers read differently`)
    return undefined
  }

  /** The highest specificity keeps every other rule from hiding the unproved one. */
  private unproved(source: SourceRule, context: CssContext, selector: readonly CssSelector[], text: string): void {
    const declarations = this.declare(source.declarations)
    if (declarations.length > 0)
      this.out.rule({
        ...context,
        file: this.file,
        line: source.line,
        opaque: [...context.opaque, { text }],
        selector: selector.map((item) => ({ ...item, specificity: highest })),
        declarations,
      })
  }

  private opaque(context: CssContext, loc: Location, name: string, extra: Partial<OpaqueCondition> = {}): CssContext {
    const text = this.parsed.source.find(loc)?.prelude
    return { ...context, opaque: [...context.opaque, { text: text ? `@${name} ${text}` : `@${name}`, ...extra }] }
  }

  /** Enter a grouping rule. Its direct declarations belong to the enclosing style rule. */
  private inside(frame: Frame, loc: Location, rules: readonly Rule[], context: CssContext): Frame {
    const { queue: _outer, ...rest } = frame
    const queue = frame.parents === undefined ? undefined : this.queue(loc, undefined, rules, context, frame.parents)
    return { ...rest, context, depth: frame.depth + 1, authored: this.parsed.source.find(loc)?.rules ?? [], ...(queue === undefined ? {} : { queue }) }
  }

  /** Account for an authored rule that lightningcss discarded. */
  private discarded(rule: SourceRule, context: CssContext): void {
    if (rule.kind === "rule") {
      // Two independent grammars reject this selector, so CSS discards the rule.
      if (!readableSelector(rule.prelude)) return
      this.unproved(rule, context, [anySelector(rule.prelude)], `the unsupported selector '${rule.prelude}'`)
      for (const child of rule.rules) this.discarded(child, context)
    } else if (rule.name === "keyframes" || rule.name === "-webkit-keyframes") {
      const name = componentValues(rule.prelude)?.[0]?.value ?? rule.prelude
      this.unprovedKeyframes(name, context, { file: this.file, line: rule.line })
    } else if (!ignoredStatements.has(rule.name)) this.out.problem(this.file, rule.line, `The CSS parser cannot read '@${rule.name} ${rule.prelude}'.`)
  }

  read(rules: readonly Rule[], frame: Frame): void {
    const { context, depth } = frame
    if (depth > 40) {
      const loc = rules.map(ruleLocation).find((item) => item !== undefined)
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
          const source = this.parsed.source.find(loc)
          const selector = readSelectors(rule.value.selectors, source?.prelude, {
            ...(frame.parents === undefined ? {} : { parents: frame.parents }),
            namespaces: this.#namespaces,
            missing: (prefix) => this.out.problem(this.file, line, `Selector uses the undeclared namespace prefix '${prefix}'.`),
          })
          const nested = rule.value.rules ?? []
          const queue = this.queue(loc, rule.value.declarations, nested, context, selector)
          const declarations = this.declarations(rule.value.declarations, queue)
          if (declarations.length > 0 || nested.length === 0) this.out.rule({ ...context, ...site, selector, declarations })
          this.read(nested, { context, depth: depth + 1, parents: selector, authored: source?.rules ?? [], ...(queue === undefined ? {} : { queue }) })
          break
        }
        case "nested-declarations": {
          const declarations = this.declarations(rule.value.declarations, frame.queue)
          if (frame.parents === undefined) this.out.problem(this.file, line, "Declarations outside a style rule need a scoping root.")
          else if (declarations.length > 0) this.out.rule({ ...context, ...site, line: declarations[0]!.line, selector: frame.parents, declarations })
          break
        }
        case "media": {
          const text = this.parsed.source.find(loc)?.prelude ?? "unreadable media query"
          const condition = mediaCondition(rule.value.query.mediaQueries, text)
          this.read(rule.value.rules, this.inside(frame, loc, rule.value.rules, { ...context, media: [...context.media, condition] }))
          break
        }
        case "layer-statement":
          for (const name of rule.value.names) this.out.layer(context.layer, name)
          break
        case "layer-block":
          this.read(rule.value.rules, this.inside(frame, loc, rule.value.rules, { ...context, layer: this.out.layer(context.layer, rule.value.name) }))
          break
        case "supports":
          this.read(rule.value.rules, this.inside(frame, loc, rule.value.rules, this.opaque(context, loc, "supports", { supports: rule.value.condition })))
          break
        case "container":
        case "starting-style":
        case "moz-document":
          this.read(rule.value.rules, this.inside(frame, loc, rule.value.rules, this.opaque(context, loc, rule.type === "moz-document" ? "-moz-document" : rule.type)))
          break
        case "scope": {
          const { parents: _outer, ...scoped } = this.inside(frame, loc, rule.value.rules, this.opaque(context, loc, "scope"))
          this.read(rule.value.rules, scoped)
          break
        }
        case "keyframes":
          this.keyframes(rule.value, context, site)
          break
        case "property": {
          const initial = this.parsed.source.find(loc)?.declarations.findLast(({ name }) => name.toLowerCase() === "initial-value")?.value
          this.out.register(rule.value.name, { inherits: rule.value.inherits, ...(initial === undefined ? {} : { initial }) })
          break
        }
        case "font-face": {
          const authored = this.parsed.source.find(loc)?.declarations ?? []
          const face = authored.length === rule.value.properties.length ? context : this.opaque(context, loc, "font-face with a descriptor that the parser cannot read")
          this.out.font({ ...face, ...site, declarations: this.declare(authored) })
          break
        }
        case "import":
          this.import(rule.value, context)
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
    const known = new Set(rules.map(ruleLocation).map((loc) => (loc === undefined ? "" : `${loc.line}:${loc.column}`)))
    for (const rule of frame.authored) if (!known.has(rule.key)) this.discarded(rule, context)
  }

  private import(rule: Extract<Rule, { readonly type: "import" }>["value"], context: CssContext): void {
    const line = rule.loc.line + 1
    const text = this.parsed.source.find(rule.loc)?.prelude ?? ""
    const layered = rule.layer === undefined || rule.layer === null ? context : { ...context, layer: this.out.layer(context.layer, rule.layer.length === 0 ? null : rule.layer) }
    const supports = rule.supports === undefined || rule.supports === null ? [] : [{ text: "supports condition of @import", supports: rule.supports }]
    const queries = rule.media?.mediaQueries ?? []
    this.out.imported(this.file, line, rule.url, {
      ...layered,
      opaque: [...layered.opaque, ...supports],
      media:
        queries.length === 0 ? layered.media : [...layered.media, { ...mediaCondition(queries, `media condition of @import '${rule.url}'`), precise: singlePrecisionSafe(text) }],
    })
  }

  private keyframes(rule: Extract<Rule, { readonly type: "keyframes" }>["value"], context: CssContext, site: CssSite): void {
    // CSS discards a keyframe block when its offset list is malformed.
    const authored = this.parsed.source.find(rule.loc)?.rules.filter((frame) => frame.kind === "rule" && readableSelector(frame.prelude)) ?? []
    // lightningcss discards a complete block for one malformed declaration, so each declaration is checked alone.
    if (!authored.every((frame) => frame.declarations.every(singleDeclaration))) this.unprovedKeyframes(rule.name.value, context, site)
    else {
      const frames = authored.map((frame): AnimationFrame => ({
        offsets: splitCss(componentValues(frame.prelude) ?? [], (token: CssToken) => isSymbol(token, ",")).map(cssText),
        declarations: this.declare(frame.declarations),
      }))
      this.out.keyframes({ ...context, ...site, name: rule.name.value, frames, order: this.out.nextOrder() })
    }
  }

  private unprovedKeyframes(name: string, context: CssContext, site: CssSite): void {
    const condition = { text: `@keyframes ${name}, which the CSS parsers read differently` }
    this.out.keyframes({ ...context, ...site, opaque: [...context.opaque, condition], name, frames: [], order: this.out.nextOrder() })
  }
}

/** Read stylesheets in cascade order and follow their imports in the available snapshot. */
export const parseStylesheets = (sources: readonly CssSource[], available: readonly CssSource[] = sources): Stylesheets => {
  const builder = new StylesheetBuilder(available)
  for (const file of sources) builder.source(file, { media: [], opaque: [], layer: [], entry: file.filePath }, 0)
  return builder.finish()
}
