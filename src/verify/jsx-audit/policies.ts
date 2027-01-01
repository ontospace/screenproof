import { and, collectTerms, equal, evaluate, FALSE, literal, not, op, or, TRUE, type Term } from "../hydration/terms"
import { DecisionEngine, formatWitness, type Decision } from "./decision"
import { AuditResults, sourceLocation } from "./findings"
import { asciiLower } from "./languages"
import { constant, nullish, ownField, type Element, type Field, type Model, type Path, type State, type Value } from "./model"
import { knownInState } from "./operators"
import { ELEMENT_RULES, type AuditLevel, type ElementRule } from "./types"

const URL_ATTRS = ["href", "src", "action", "formAction"]
const CLICK_ATTRS = ["onClick", "onDoubleClick", "onPress"]
const KEY_ATTRS = ["onKeyDown", "onKeyUp", "onKeyPress"]
const TAGS = ["button", "a", "input", "select", "textarea", "summary", "option", "label", "dialog", "ion-button"]
const ROLES = ["button", "link", "menuitem", "tab", "option", "checkbox", "radio", "switch", "gridcell", "treeitem", "combobox", "listbox", "textbox", "slider"]

const PROPERTIES: Record<ElementRule, string> = {
  "non-control-click": "An emitted click handler has an allowed host tag, interactive role, or callable keyboard handler",
  "dangerous-html": "Emitted raw-HTML props satisfy the explicit script and style data policy",
  "javascript-url": "No emitted URL prop enters the javascript: scheme",
}

interface Check {
  readonly field: Field
  readonly violation?: Term
  readonly scheme?: Term
  readonly unknown?: string
  readonly name: string
  readonly message: string
}

const valueIn = (state: State, value: Value | undefined, allowed: readonly string[], foldAscii = false): Term | undefined => {
  if (!value) return FALSE
  if (value.kind === "opaque" || value.kind === "throw") return undefined
  if (value.kind !== "scalar" || value.term.sort !== "String") return FALSE
  const known = knownInState(state, value)
  if (typeof known === "string")
    return literal(allowed.includes(foldAscii ? Array.from(known, (ch) => (ch.length === 1 ? String.fromCharCode(asciiLower(ch.charCodeAt(0))) : ch)).join("") : known))
  if (!foldAscii) return or(...allowed.map((item) => equal(value.term, literal(item))))
  const length = op("Int", "str.len", (text) => BigInt(String(text).length), value.term)
  return or(
    ...allowed.map((item) =>
      and(
        equal(length, literal(BigInt(item.length))),
        ...Array.from(item, (ch, i) => {
          const at = op("String", "str.at", (text, index) => String(text).charAt(Number(index)), value.term, literal(BigInt(i)))
          return or(equal(at, literal(ch)), equal(at, literal(ch.toUpperCase())))
        })
      )
    )
  )
}

const callable = (field: Field | undefined): boolean | undefined => {
  if (field?.value.kind === "opaque" || field?.value.kind === "throw") return undefined
  return field?.value.kind === "function" || field?.value.kind === "builtin"
}

const click = (state: State, element: Element): readonly Check[] => {
  const { props, target } = element
  const host = target.kind === "opaque" ? undefined : target.kind === "scalar" && target.term.sort === "String"
  const names = CLICK_ATTRS.filter((name) => ownField(props, name) !== undefined)
  if (names.length === 0 || host === false) return []
  const known = knownInState(state, target)
  const native = valueIn(state, target, TAGS, true)
  const role = valueIn(state, ownField(props, "role")?.value, ROLES)
  const keyboard = KEY_ATTRS.map((name) => callable(ownField(props, name)))
  const allowed = or(...(keyboard.includes(true) ? [TRUE] : []), ...(native ? [native] : []), ...(role ? [role] : []))
  return names.map((name) => {
    const field = ownField(props, name)!
    const attached = callable(field)
    const end = typeof known === "string" ? ` <${known}>` : ""
    const message = `Click handler attached to non-interactive element${end}. Use <button> or <a>.`
    if (attached === false) return { field, name, message, violation: FALSE }
    if (attached === undefined || host === undefined || native === undefined || role === undefined || (keyboard.includes(undefined) && !keyboard.includes(true))) {
      return { field, name, message, violation: not(allowed), unknown: "The emitted click handler, host tag, role, or keyboard behavior is unresolved." }
    }
    return { field, name, message, violation: not(allowed) }
  })
}

const html = (state: State, element: Element): readonly Check[] => {
  const { target, props } = element
  const field = ownField(props, "dangerouslySetInnerHTML")
  if (!field) return []
  const name = "dangerouslySetInnerHTML"
  const message = "dangerouslySetInnerHTML is forbidden in audited UI components."
  if (nullish(field.value)) return [{ field, name, message, violation: FALSE }]
  const htmlValue = field.value.kind === "record" ? state.heap.get(field.value.id) : undefined
  const content = htmlValue && ownField(htmlValue, "__html")?.value
  const fixed = constant(content)
  const specialTag = valueIn(state, target, ["script", "style"], true)
  if (field.value.kind === "opaque" || field.value.kind === "throw")
    return [{ field, name, message, unknown: "The final raw-HTML prop value can be changed by an unresolved expression or spread." }]
  if (typeof fixed === "string") {
    if (!specialTag) return [{ field, name, message, unknown: "A raw-HTML prop has an unresolved element type." }]
    return [{ field, name, message, violation: not(specialTag) }]
  }
  const type = valueIn(state, ownField(props, "type")?.value, ["application/ld+json"])
  const script = valueIn(state, target, ["script"], true)
  const style = valueIn(state, target, ["style"], true)
  if (script && style && type) {
    const unresolvedAllowed = or(and(script, type), content?.kind === "opaque" ? or(script, style) : FALSE)
    return [
      { field, name, message, violation: not(unresolvedAllowed) },
      { field, name, message, violation: unresolvedAllowed, unknown: "The script or style data is unresolved. The raw-HTML exemption requires an established static string." },
    ]
  }
  if (target.kind === "opaque" || content?.kind === "opaque") return [{ field, name, message, unknown: "The raw-HTML sink's tag or script/style data is unresolved." }]
  return [{ field, name, message, violation: TRUE }]
}

const urls = (element: Element): readonly Check[] =>
  URL_ATTRS.flatMap<Check>((name) => {
    const field = ownField(element.props, name)
    if (!field) return []
    const message = "javascript: URLs are forbidden."
    const value = field.value
    if (value.kind === "scalar" && value.term.sort === "String") return [{ field, name, message, scheme: value.term }]
    if (nullish(value) || value.kind === "scalar") return [{ field, name, message, violation: FALSE }]
    return [{ field, name, message, unknown: `The emitted ${name} value or its URL string coercion is unresolved.` }]
  })

const checksFor = (rule: ElementRule, entry: Path<Element>): readonly Check[] => {
  switch (rule) {
    case "non-control-click":
      return click(entry.state, entry.value)
    case "dangerous-html":
      return html(entry.state, entry.value)
    case "javascript-url":
      return urls(entry.value)
  }
}

type CheckedLevel = Exclude<AuditLevel, "unverified">

const strongest = (a: CheckedLevel, b: CheckedLevel): CheckedLevel =>
  a === "smt-proved" || b === "smt-proved" ? "smt-proved" : a === "model-checked" || b === "model-checked" ? "model-checked" : "static-ir-proved"

type Sat = Extract<Decision, { status: "sat" }>

const counterexample = (code: ElementRule, check: Check, entry: Path<Element>, result: Sat): string => {
  const inputs = formatWitness([...entry.state.conditions, ...(check.violation ? [check.violation] : []), ...(check.scheme ? [check.scheme] : [])], result.assignment)
  const target = entry.value.target
  const tag = target.kind === "scalar" ? (evaluate(target.term, result.assignment) ?? constant(target)) : undefined
  const sink = tag === undefined ? "Emitted element" : `<${String(tag)}>`
  const description =
    code === "javascript-url"
      ? `${sink} ${check.name} enters the javascript: scheme.`
      : code === "non-control-click"
        ? `${sink} has callable ${check.name} without a listed control tag, interactive role, or callable keyboard handler.`
        : `${sink} emits non-null ${check.name} outside the established static script/style exemption.`
  const calls = entry.state.entryTrace.length > 1 ? ` Calls: ${entry.state.entryTrace.join(" -> ")}.` : ""
  return `${description}${calls}${inputs ? ` Inputs: ${inputs}.` : ""}`
}

export const checkElements = async (model: Model, engine: DecisionEngine, results: AuditResults): Promise<void> => {
  for (const [node, emitted] of model.observed.elements) {
    const site = sourceLocation(node)
    const { ts } = model.program
    const uncertainProps =
      ts.isCallExpression(node) || ((ts.isJsxSelfClosingElement(node) || ts.isJsxOpeningElement(node)) && node.attributes.properties.some((attr) => ts.isJsxSpreadAttribute(attr)))
    for (const rule of ELEMENT_RULES) {
      if (!results.has(rule)) continue
      if (emitted.length > model.maxPaths) {
        results.inconclusive(rule, site, `Element state count exceeded the ${model.maxPaths}-path bound.`)
        continue
      }
      let examined = 0
      let blocked = false
      let hasConcreteReach = false
      let level: CheckedLevel = "static-ir-proved"
      for (const entry of emitted) {
        const checks = checksFor(rule, entry)
        if (checks.length === 0 && !(entry.state.effectsUnknown && uncertainProps)) continue
        const reached = await engine.decide(entry.state.conditions)
        if (reached.status === "unsat") continue
        if (reached.status === "unknown") {
          blocked = true
          results.inconclusive(rule, site, reached.reason)
          continue
        }
        level = strongest(level, reached.level)
        const speculativePath = collectTerms(entry.state.conditions)
          .variables.map(({ id }) => model.approximateInputs.get(id))
          .find((reason) => reason !== undefined)
        if (!entry.state.uncertain && !speculativePath) hasConcreteReach = true
        if (entry.state.effectsUnknown) {
          blocked = true
          results.inconclusive(rule, checks[0] === undefined ? site : sourceLocation(checks[0].field.node), entry.state.effectsUnknown)
          continue
        }
        for (const check of checks) {
          examined++
          const at = sourceLocation(check.field.node)
          const decision = await engine.decide(entry.state.conditions, check.violation, check.scheme)
          if (decision.status === "unsat") {
            level = strongest(level, decision.level)
            continue
          }
          blocked = true
          if (decision.status === "unknown") results.inconclusive(rule, at, decision.reason)
          else if (check.unknown || entry.state.uncertain) results.inconclusive(rule, at, check.unknown ?? entry.state.uncertain!)
          else {
            const terms = [...entry.state.conditions, ...(check.violation ? [check.violation] : []), ...(check.scheme ? [check.scheme] : [])]
            const modeled = collectTerms(terms)
              .variables.map(({ id }) => model.approximateInputs.get(id))
              .find((reason) => reason !== undefined)
            if (modeled) results.inconclusive(rule, at, modeled)
            else
              results.issue({ ...at, code: rule, severity: "error", message: check.message, level: decision.level, counterexample: counterexample(rule, check, entry, decision) })
          }
        }
      }
      if (examined > 0 && !blocked) {
        if (hasConcreteReach)
          results.proved(rule, site, PROPERTIES[rule], level, `Checked ${examined} effective prop obligation(s) across reachable configurations with last-write spread semantics.`)
        else results.inconclusive(rule, site, "Only speculative paths reach this element. There is no concrete modeled reachability witness.")
      }
    }
  }
}
