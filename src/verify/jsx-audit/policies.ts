import { and, collectTerms, equal, evaluate, FALSE, literal, not, op, or, TRUE, type Term } from "../hydration/terms"
import { DecisionEngine, formatWitness, type Decision } from "./decision"
import { AuditResults, sourceLocation } from "./findings"
import { asciiLower } from "./languages"
import { constant, nullish, ownField, type Element, type Field, type Model, type Path, type State, type Value } from "./model"
import { knownInState } from "./operators"
import { ELEMENT_RULES, type AuditLevel, type ElementRule } from "./types"

const URL_ATTRS = ["href", "src", "action", "formAction"]
const CLICK_ATTRS = ["onClick"]
const KEY_ATTRS = ["onKeyDown", "onKeyUp", "onKeyPress"]
const TAGS = ["button", "a", "input", "select", "textarea", "summary", "option", "label", "dialog", "ion-button"]
const ROLES = [
  "button",
  "link",
  "menuitem",
  "tab",
  "option",
  "checkbox",
  "radio",
  "switch",
  "gridcell",
  "treeitem",
  "combobox",
  "listbox",
  "textbox",
  "slider",
  "presentation",
  "none",
]
const BUBBLE_STOP_METHODS = new Set(["stopPropagation", "preventDefault", "stopImmediatePropagation"])
const NATIVE_WRAPPER_TAGS = new Set(["a", "button"])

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

const isBubbleStopCall = (ts: typeof import("../../lang/ts"), expr: import("../../lang/ts").Expression, eventParam: string | undefined): boolean => {
  const inner = ts.isParenthesizedExpression(expr) ? expr.expression : expr
  if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.CommaToken) {
    return isBubbleStopCall(ts, inner.left, eventParam) && isBubbleStopCall(ts, inner.right, eventParam)
  }
  if (!ts.isCallExpression(inner) || inner.arguments.length !== 0) return false
  const callee = inner.expression
  if (!ts.isPropertyAccessExpression(callee) || !BUBBLE_STOP_METHODS.has(callee.name.text)) return false
  if (eventParam === undefined) return false
  const recv = callee.expression
  if (ts.isIdentifier(recv)) return recv.text === eventParam
  return ts.isPropertyAccessExpression(recv) && recv.name.text === "nativeEvent" && ts.isIdentifier(recv.expression) && recv.expression.text === eventParam
}

const isPureCond = (ts: typeof import("../../lang/ts"), expr: import("../../lang/ts").Expression): boolean => {
  const k = ts.SyntaxKind
  if (ts.isParenthesizedExpression(expr)) return isPureCond(ts, expr.expression)
  if (
    ts.isIdentifier(expr) ||
    ts.isStringLiteral(expr) ||
    ts.isNumericLiteral(expr) ||
    ts.isBigIntLiteral(expr) ||
    ts.isNoSubstitutionTemplateLiteral(expr) ||
    expr.kind === k.TrueKeyword ||
    expr.kind === k.FalseKeyword ||
    expr.kind === k.NullKeyword
  ) {
    return true
  }
  if (ts.isPropertyAccessExpression(expr)) return isPureCond(ts, expr.expression)
  if (ts.isPrefixUnaryExpression(expr)) {
    return (
      (expr.operator === k.ExclamationToken || expr.operator === k.PlusToken || expr.operator === k.MinusToken || expr.operator === k.TildeToken) && isPureCond(ts, expr.operand)
    )
  }
  if (ts.isTypeOfExpression(expr)) return isPureCond(ts, expr.expression)
  if (ts.isBinaryExpression(expr)) {
    const pureOps = new Set([
      k.EqualsEqualsEqualsToken,
      k.ExclamationEqualsEqualsToken,
      k.EqualsEqualsToken,
      k.ExclamationEqualsToken,
      k.LessThanToken,
      k.LessThanEqualsToken,
      k.GreaterThanToken,
      k.GreaterThanEqualsToken,
      k.AmpersandAmpersandToken,
      k.BarBarToken,
      k.QuestionQuestionToken,
    ])
    return pureOps.has(expr.operatorToken.kind) && isPureCond(ts, expr.left) && isPureCond(ts, expr.right)
  }
  return false
}

const isBubbleStopStmt = (ts: typeof import("../../lang/ts"), stmt: import("../../lang/ts").Statement, eventParam: string | undefined): boolean => {
  if (ts.isExpressionStatement(stmt)) return isBubbleStopCall(ts, stmt.expression, eventParam)
  if (ts.isBlock(stmt)) return stmt.statements.every((s) => isBubbleStopStmt(ts, s, eventParam))
  if (ts.isReturnStatement(stmt)) return stmt.expression === undefined || isBubbleStopCall(ts, stmt.expression, eventParam)
  if (ts.isIfStatement(stmt)) {
    return isPureCond(ts, stmt.expression) && isBubbleStopStmt(ts, stmt.thenStatement, eventParam) && (!stmt.elseStatement || isBubbleStopStmt(ts, stmt.elseStatement, eventParam))
  }
  return false
}

const isPureBubbleStopper = (ts: typeof import("../../lang/ts"), field: Field | undefined): boolean => {
  if (!field || field.value.kind !== "function") return false
  const fn = field.value.fn
  if (!fn.body) return false
  const firstParam = fn.parameters[0]
  const eventParam = firstParam && ts.isIdentifier(firstParam.name) ? firstParam.name.text : undefined
  if (eventParam === undefined) return false
  if (ts.isBlock(fn.body)) return fn.body.statements.length > 0 && fn.body.statements.every((s) => isBubbleStopStmt(ts, s, eventParam))
  return isBubbleStopCall(ts, fn.body, eventParam)
}

const sameHandlerValue = (a: Value | undefined, b: Value | undefined): boolean => {
  if (!a || !b || a.kind !== b.kind) return false
  if (a.kind === "function" && b.kind === "function") return a.id === b.id
  if (a.kind === "builtin" && b.kind === "builtin") return a.name === b.name && a.receiver === b.receiver
  return false
}

const wrapsSameNativeHandler = (state: State, element: Element, wrapperClick: Field | undefined): boolean => {
  if (!wrapperClick) return false
  const meaningful: Value[] = []
  const collect = (items: readonly Value[]): void => {
    for (const child of items) {
      if (child.kind === "null" || child.kind === "undefined") continue
      if (child.kind === "scalar" && typeof constant(child) === "string" && String(constant(child)).trim() === "") continue
      if (child.kind === "element" && child.target.kind === "builtin" && child.target.name === "fragment") {
        collect(child.children)
        continue
      }
      meaningful.push(child)
    }
  }
  collect(element.children)
  if (meaningful.length !== 1) return false
  const only = meaningful[0]!
  if (only.kind !== "element") return false
  const tag = knownInState(state, only.target)
  if (typeof tag !== "string" || !NATIVE_WRAPPER_TAGS.has(tag.toLowerCase())) return false
  const childClick = ownField(only.props, "onClick")
  return sameHandlerValue(wrapperClick.value, childClick?.value)
}

const click = (ts: typeof import("../../lang/ts"), state: State, element: Element): readonly Check[] => {
  const { props, target } = element
  const host = target.kind === "opaque" ? undefined : target.kind === "scalar" && target.term.sort === "String"
  const names = CLICK_ATTRS.filter((name) => ownField(props, name) !== undefined)
  if (names.length === 0 || host === false) return []
  const known = knownInState(state, target)
  const native = valueIn(state, target, TAGS, true)
  const role = valueIn(state, ownField(props, "role")?.value, ROLES)
  const keyboard = KEY_ATTRS.map((name) => callable(ownField(props, name)))
  const baseAllowed = or(...(keyboard.includes(true) ? [TRUE] : []), ...(native ? [native] : []), ...(role ? [role] : []))
  return names.map((name) => {
    const field = ownField(props, name)!
    const attached = callable(field)
    const end = typeof known === "string" ? ` <${known}>` : ""
    const message = `Click handler attached to non-interactive element${end}. Use <button> or <a>.`
    if (attached === false || isPureBubbleStopper(ts, field) || wrapsSameNativeHandler(state, element, field)) {
      return { field, name, message, violation: FALSE }
    }
    if (attached === undefined || host === undefined || native === undefined || role === undefined || (keyboard.includes(undefined) && !keyboard.includes(true))) {
      return { field, name, message, violation: not(baseAllowed), unknown: "The emitted click handler, host tag, role, or keyboard behavior is unresolved." }
    }
    return { field, name, message, violation: not(baseAllowed) }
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

const checksFor = (ts: typeof import("../../lang/ts"), rule: ElementRule, entry: Path<Element>): readonly Check[] => {
  switch (rule) {
    case "non-control-click":
      return click(ts, entry.state, entry.value)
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
        const checks = checksFor(ts, rule, entry)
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
