// css/impossible-selector: the constraints of a selector on one element, over attribute strings, sibling positions and states.
import type { SelectorComponent } from "lightningcss"
import type { CssProject } from "../../extract/css-rules/model"
import type { CssSelector } from "../../lang/css/model"
import { printSelector } from "../../lang/css/selector"
import { both, either, negate, type Truth } from "./environment"
import { compounds } from "./selectors"
import { Verdicts, type CssSolver, type CssVerdicts } from "./solver"

const literal = (text: string): string =>
  `"${[...text].map((char) => (char === '"' ? '""' : char === "\\" || char < " " || char > "~" ? `\\u{${char.codePointAt(0)!.toString(16)}}` : char)).join("")}"`

/** A regular expression for one text. Without case, each ASCII letter has two forms. */
const pattern = (text: string, insensitive: boolean): string => {
  if (!insensitive) return `(str.to_re ${literal(text)})`
  const parts = [...text].map((char) => {
    const [lower, upper] = [char.toLowerCase(), char.toUpperCase()]
    return lower !== upper && char <= "z" ? `(re.union (str.to_re ${literal(lower)}) (str.to_re ${literal(upper)}))` : `(str.to_re ${literal(char)})`
  })
  return parts.length === 0 ? '(str.to_re "")' : parts.length === 1 ? parts[0]! : `(re.++ ${parts.join(" ")})`
}
const space = `(re.union ${[" ", "\t", "\n", "\r", "\f"].map((char) => `(str.to_re ${literal(char)})`).join(" ")})`
const word = (part: string): string => `(re.++ (re.opt (re.++ re.all ${space})) ${part} (re.opt (re.++ ${space} re.all)))`
const whitespace = new Set([" ", "\t", "\n", "\r", "\f"])

/** Pairs of states that one element never has together. */
const exclusive: readonly (readonly [string, string])[] = [
  ["link", "visited"],
  ["enabled", "disabled"],
  ["read-only", "read-write"],
  ["valid", "invalid"],
  ["user-valid", "user-invalid"],
  ["in-range", "out-of-range"],
  ["required", "optional"],
  ["playing", "paused"],
]
const implied: readonly (readonly [string, string])[] = [
  ["focus-visible", "focus"],
  ["focus", "focus-within"],
]
const positions: Readonly<Record<string, readonly { readonly last: boolean; readonly typed: boolean }[]>> = {
  "first-child": [{ last: false, typed: false }],
  "last-child": [{ last: true, typed: false }],
  "only-child": [
    { last: false, typed: false },
    { last: true, typed: false },
  ],
  "first-of-type": [{ last: false, typed: true }],
  "last-of-type": [{ last: true, typed: true }],
  "only-of-type": [
    { last: false, typed: true },
    { last: true, typed: true },
  ],
}
const counted: Readonly<Record<string, { readonly last: boolean; readonly typed: boolean }>> = {
  "nth-child": { last: false, typed: false },
  "nth-last-child": { last: true, typed: false },
  "nth-of-type": { last: false, typed: true },
  "nth-last-of-type": { last: true, typed: true },
}

/** Attributes of a selector that need string constraints. Other attributes only need the identity of their values. */
const stringAttributes = (components: readonly SelectorComponent[], out = new Set<string>()): ReadonlySet<string> => {
  for (const component of components) {
    if (component.type === "attribute" && component.operation) {
      const { operator, caseSensitivity = "case-sensitive" } = component.operation
      if (component.name.toLowerCase() === "class" || operator !== "equal" || caseSensitivity.startsWith("ascii")) out.add(component.name.toLowerCase())
    }
    if ("selectors" in component && Array.isArray(component.selectors) && component.kind !== "host")
      for (const selector of component.selectors as SelectorComponent[][]) stringAttributes(selector, out)
  }
  return out
}

/** All selectors of one query. Each element of each selector has its own variables. */
class Elements {
  readonly #sorts = new Map<string, string>()
  readonly #axioms: string[] = []
  readonly #names = new Map<string, number>()
  readonly unsupported = new Set<string>()
  #free = 0
  #strings: ReadonlySet<string> = new Set()
  readonly #values = new Map<string, number>()
  readonly #relations = new Map<string, string>()

  private variable(element: string, name: string, sort: string, axiom?: (term: string) => string): string {
    const term = `|${element} ${name.replaceAll("|", "!").replaceAll("\\", "/")}|`
    if (!this.#sorts.has(term)) {
      this.#sorts.set(term, sort)
      if (axiom !== undefined) this.#axioms.push(axiom(term))
    }
    return term
  }

  private exact(yes: string): Truth {
    return { yes, no: negate(yes) }
  }

  private open(element: string, note: string): Truth {
    this.unsupported.add(note)
    this.#free += 1
    return { yes: this.variable(element, `open ${this.#free} yes`, "Bool"), no: this.variable(element, `open ${this.#free} no`, "Bool") }
  }

  private state(element: string, name: string): string {
    const fresh = !this.#sorts.has(`|${element} :${name}|`)
    const term = this.variable(element, `:${name}`, "Bool")
    if (fresh) {
      for (const [a, b] of exclusive) if (name === a || name === b) this.#axioms.push(negate(both([this.state(element, a), this.state(element, b)])))
      for (const [a, b] of implied) if (name === a || name === b) this.#axioms.push(`(=> ${this.state(element, a)} ${this.state(element, b)})`)
    }
    return term
  }

  private text(element: string, attribute: string, sort: "String" | "Int" = "String"): { readonly present: string; readonly value: string } {
    return { present: this.variable(element, `has [${attribute}]`, "Bool"), value: this.variable(element, `[${attribute}]`, sort) }
  }

  /** A value without string operators is one member of a finite set. */
  private identity(element: string, attribute: string, value: string): Truth {
    const id = this.#values.get(value) ?? this.#values.size + 1
    this.#values.set(value, id)
    return this.exact(both([this.text(element, attribute, "Int").present, `(= ${this.text(element, attribute, "Int").value} ${id})`]))
  }

  private matches(element: string, attribute: string, strict: string, loose = strict): Truth {
    const { present, value } = this.text(element, attribute)
    return { yes: both([present, `(str.in_re ${value} ${loose})`]), no: negate(both([present, `(str.in_re ${value} ${strict})`])) }
  }

  private attribute(element: string, component: Extract<SelectorComponent, { readonly type: "attribute" }>): Truth {
    const { operation, namespace } = component
    const name = `${namespace === null || namespace === undefined ? "" : JSON.stringify(namespace)}${component.name.toLowerCase()}`
    const textual = this.#strings.has(component.name.toLowerCase())
    if (operation === null || operation === undefined) return this.exact(this.text(element, name, textual ? "String" : "Int").present)
    const { value, operator, caseSensitivity = "case-sensitive" } = operation
    if (!textual) return this.identity(element, name, value)
    const split = [...value].some((char) => whitespace.has(char))
    if (value === "" && operator !== "equal" && operator !== "dash-match") return this.exact("never")
    if (operator === "includes" && split) return this.exact("never")
    const shape = (insensitive: boolean): string => {
      const part = pattern(value, insensitive)
      if (operator === "includes") return word(part)
      if (operator === "dash-match") return `(re.++ ${part} (re.opt (re.++ (str.to_re "-") re.all)))`
      if (operator === "prefix") return `(re.++ ${part} re.all)`
      if (operator === "suffix") return `(re.++ re.all ${part})`
      return operator === "substring" ? `(re.++ re.all ${part} re.all)` : part
    }
    // HTML ignores the case of some attribute values, and only in HTML documents.
    const strict = shape(caseSensitivity === "ascii-case-insensitive")
    return this.matches(element, name, strict, shape(caseSensitivity !== "case-sensitive" && caseSensitivity !== "explicit-case-sensitive"))
  }

  /** The one-based index of the element among its siblings, from the start or the end. */
  private position(element: string, { last, typed }: { readonly last: boolean; readonly typed: boolean }): string {
    const positive = (term: string): string => `(>= ${term} 1)`
    const index = (end: boolean, type: boolean): string => this.variable(element, `index${end ? " from the end" : ""}${type ? " of its type" : ""}`, "Int", positive)
    for (const end of [false, true]) {
      const axiom = `(<= ${index(end, true)} ${index(end, false)})`
      if (!this.#axioms.includes(axiom)) this.#axioms.push(axiom)
    }
    return index(last, typed)
  }

  private step(index: string, a: number, b: number): string {
    const offset = b < 0 ? `(+ ${index} ${-b})` : `(- ${index} ${b})`
    if (a === 0) return `(= ${offset} 0)`
    return both([`(= (mod ${offset} ${Math.abs(a)}) 0)`, `(${a > 0 ? ">=" : "<="} ${offset} 0)`])
  }

  private list(element: string, selectors: readonly (readonly SelectorComponent[])[]): Truth {
    const items = selectors.map((selector) => {
      const parts = compounds(selector)
      const own = this.compound(element, parts.at(-1)!.components)
      if (parts.length === 1) return own
      const outer = this.related(element, parts.slice(0, -1), selector)
      return { yes: both([own.yes, outer]), no: either([own.no, negate(outer)]) }
    })
    return { yes: either(items.map(({ yes }) => yes)), no: both(items.map(({ no }) => no)) }
  }

  /** Other elements exist that match these compounds. The relation itself stays free. */
  private related(element: string, parts: ReturnType<typeof compounds>, selector: readonly SelectorComponent[]): string {
    const key = JSON.stringify(selector)
    const known = this.#relations.get(`${element} ${key}`)
    if (known !== undefined) return known
    // Each relation has its own elements. Two relations that share an element would contradict each other.
    const id = this.#relations.size + 1
    const term = this.variable(element, `related ${id} to '${printSelector(selector)}'`, "Bool")
    this.#relations.set(`${element} ${key}`, term)
    for (const [index, { components }] of parts.entries())
      if (!components.some(({ type, ...rest }) => type === "pseudo-class" && "kind" in rest && rest.kind === "scope"))
        this.#axioms.push(`(=> ${term} ${this.compound(`${element}(${id}.${index})`, components).yes})`)
    return term
  }

  private pseudo(element: string, component: Extract<SelectorComponent, { readonly type: "pseudo-class" }>): Truth {
    const { kind } = component
    if (kind === "not") {
      const { yes, no } = this.list(element, component.selectors)
      return { yes: no, no: yes }
    }
    if (kind === "is" || kind === "where" || kind === "any") return this.list(element, component.selectors)
    const fixed = positions[kind]
    if (fixed !== undefined) return this.exact(both(fixed.map((item) => `(= ${this.position(element, item)} 1)`)))
    const sequence = counted[kind]
    if (sequence !== undefined && "a" in component && "b" in component) {
      if ("of" in component && component.of) return this.open(element, `'${printSelector([component])}' with a selector list`)
      return this.exact(this.step(this.position(element, sequence), component.a, component.b))
    }
    if (kind === "root") {
      const root = this.state(element, "root")
      for (const last of [false, true]) this.#axioms.push(`(=> ${root} (= ${this.position(element, { last, typed: false })} 1))`)
      return this.exact(root)
    }
    if (kind === "any-link") return this.exact(either([this.state(element, "link"), this.state(element, "visited")]))
    if (kind === "has") return this.exact(either(component.selectors.map((selector) => this.related(element, compounds(selector), selector))))
    if (kind === "host" || kind === "custom" || kind === "custom-function") return this.open(element, `'${printSelector([component])}'`)
    const detail = Object.entries(component).filter(([key]) => key !== "type" && key !== "kind" && key !== "vendorPrefix")
    return this.exact(this.state(element, detail.length === 0 ? kind : `${kind} ${JSON.stringify(detail)}`))
  }

  private component(element: string, component: SelectorComponent): Truth {
    switch (component.type) {
      case "universal":
        return this.exact(negate("never"))
      case "type": {
        const name = component.name.toLowerCase()
        const index = this.#names.get(name) ?? this.#names.size + 1
        this.#names.set(name, index)
        return this.exact(`(= ${this.variable(element, "element name", "Int")} ${index})`)
      }
      case "id":
        return this.#strings.has("id") ? this.matches(element, "id", pattern(component.name, false)) : this.identity(element, "id", component.name)
      case "class":
        return this.#strings.has("class")
          ? this.matches(element, "class", word(pattern(component.name, false)))
          : this.exact(both([this.text(element, "class", "Int").present, this.variable(element, `.${component.name}`, "Bool")]))
      case "attribute":
        return this.attribute(element, component)
      case "pseudo-class":
        return this.pseudo(element, component)
      default:
        return this.open(element, `'${printSelector([component])}'`)
    }
  }

  private compound(element: string, components: readonly SelectorComponent[]): Truth {
    const end = components.findIndex(({ type }) => type === "pseudo-element")
    const own = (end < 0 ? components : components.slice(0, end)).map((item) => this.component(element, item))
    return { yes: both(own.map(({ yes }) => yes)), no: either(own.map(({ no }) => no)) }
  }

  /** The complete selector matches. A parent or an earlier sibling excludes the root element. */
  selector(prefix: string, components: readonly SelectorComponent[]): string {
    this.#strings = stringAttributes(components)
    return both(
      compounds(components).flatMap(({ combinator, components: own }, index) => {
        const element = `${prefix}${index}`
        const matched = this.compound(element, own).yes
        if (combinator === undefined) return [matched]
        const related = [matched, negate(this.state(element, "root"))]
        if (combinator !== "next-sibling" && combinator !== "later-sibling") return related
        this.#axioms.push(negate(this.state(`${prefix}${index - 1}`, "root")))
        return [...related, `(> ${this.position(element, { last: false, typed: false })} ${this.position(`${prefix}${index - 1}`, { last: false, typed: false })})`]
      })
    )
  }

  script(goal: string): string {
    return [
      "(set-logic ALL)",
      "(declare-const never Bool)",
      ...[...this.#sorts].map(([term, sort]) => `(declare-const ${term} ${sort})`),
      "(assert (not never))",
      ...this.#axioms.map((axiom) => `(assert ${axiom})`),
      `(assert ${goal})`,
      "(check-sat)",
      "",
    ].join("\n")
  }
}

interface Site {
  readonly selector: CssSelector
  readonly file: string
  readonly line: number
}

type Status = { readonly status: "sat" | "unsat" } | { readonly status: "unknown"; readonly reason: string }

const check = async (selectors: readonly (readonly SelectorComponent[])[], solve: CssSolver | undefined): Promise<Status> => {
  if (solve === undefined) return { status: "unknown", reason: "Z3 is not available in this host" }
  const elements = new Elements()
  const goal = both(selectors.map((components, index) => elements.selector(`${index}.`, components)))
  const { status, reason } = await solve(elements.script(goal))
  return status === "sat" || status === "unsat" ? { status } : { status: "unknown", reason: reason ?? `Z3 returned ${status}` }
}

/** Selectors have separate elements, so one satisfiable query covers a complete group. */
const settle = async (sites: readonly Site[], solve: CssSolver | undefined, out: Map<Site, Status>): Promise<void> => {
  const result = await check(
    sites.map(({ selector }) => selector.components),
    solve
  )
  if (result.status === "sat" || sites.length === 1 || solve === undefined) for (const site of sites) out.set(site, result)
  else {
    const middle = Math.ceil(sites.length / 2)
    await settle(sites.slice(0, middle), solve, out)
    await settle(sites.slice(middle), solve, out)
  }
}

/** A smallest set of components that still conflict. */
const conflict = async (components: readonly SelectorComponent[], solve: CssSolver | undefined): Promise<readonly SelectorComponent[]> => {
  for (const { components: own } of compounds(components)) {
    if ((await check([own], solve)).status !== "unsat") continue
    let core = own
    for (const component of own) {
      const rest = core.filter((item) => item !== component)
      if (rest.length > 0 && (await check([rest], solve)).status === "unsat") core = rest
    }
    return core
  }
  return components
}

const batch = 64

export const checkImpossibleSelectors = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const sites = new Map<string, Site>()
  for (const { rule } of project.sheets.flatMap((sheet) => sheet.rules)) {
    // The parsers give an unreadable selector a placeholder that matches everything.
    if (rule.opaque.some(({ text }) => text.startsWith("the "))) continue
    for (const selector of rule.selector) {
      const key = `${rule.file}:${JSON.stringify(selector.components)}`
      if (!sites.has(key)) sites.set(key, { selector, file: rule.file, line: rule.line })
    }
  }
  const all = [...sites.values()]
  const results = new Map<Site, Status>()
  // String constraints are slow in a large conjunction.
  const [textual, finite] = [true, false].map((wanted) => all.filter(({ selector }) => stringAttributes(selector.components).size > 0 === wanted)) as [Site[], Site[]]
  for (let i = 0; i < finite.length; i += batch) await settle(finite.slice(i, i + batch), solve, results)
  for (const site of textual) await settle([site], solve, results)
  for (const [{ selector, file, line }, result] of results) {
    const site = { file, line, subject: selector.text }
    if (result.status === "unsat") {
      const core = await conflict(selector.components, solve)
      out.report({
        ...site,
        severity: "error",
        message: `No element matches '${selector.text}'. ${core.length > 1 ? `'${core.map((item) => printSelector([item])).join("' and '")}' exclude each other.` : `'${printSelector(core)}' matches nothing.`}`,
        witness: JSON.stringify({ selector: selector.text, conflict: core.map((item) => printSelector([item])) }),
      })
      continue
    }
    const elements = new Elements()
    elements.selector("0.", selector.components)
    if (result.status === "unknown") out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether '${selector.text}' matches an element: ${result.reason}.` })
    else if (elements.unsupported.size > 0)
      out.report({ ...site, severity: "inconclusive", message: `Cannot decide whether '${selector.text}' matches an element: it uses ${[...elements.unsupported].join(", ")}.` })
    else out.pass(file)
  }
  return out
}
