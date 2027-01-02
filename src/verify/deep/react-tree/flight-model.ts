import { knownArray } from "../../react/bindings"
import { propertyEntries } from "../../react/expressions"
import { describeValue, type Element, type RunState, type Value } from "../../react/model"
import { concrete, valueKey } from "../../react/values"
import { decide, withInputs, type DeepEvidence } from "./evidence"
import { trackedSetEntries } from "./host"
import type { ReactTreeDeepOptions } from "./index"
import { mapEntries } from "./map-host"
import { composeReconcile, type ReconcileQueries } from "./reconcile-composition"
import type { Fiber, TreePath } from "./runtime"

const FLIGHT = "react-flight-non-serializable-prop"

const directive = (rt: Fiber["rt"], statements: readonly import("../../../lang/ts").Statement[], name: string): boolean => {
  const { ts } = rt.program
  for (const first of statements) {
    if (!ts.isExpressionStatement(first) || !ts.isStringLiteral(first.expression)) return false
    if (first.expression.text === name) return true
  }
  return false
}

const serverAction = (rt: Fiber["rt"], fn: Extract<Value, { kind: "function" }>["node"]) => {
  const { ts } = rt.program
  const has = (kind: import("../../../lang/ts").SyntaxKind) => ts.canHaveModifiers(fn) && ts.getModifiers(fn)?.some((m) => m.kind === kind)
  if (!has(ts.SyntaxKind.AsyncKeyword)) return false
  if (fn.body !== undefined && ts.isBlock(fn.body) && directive(rt, fn.body.statements, "use server")) return true
  if (!directive(rt, fn.getSourceFile().statements, "use server")) return false
  if (has(ts.SyntaxKind.ExportKeyword)) return true
  const parent = fn.parent
  return (
    ts.isVariableDeclaration(parent) &&
    ts.isVariableDeclarationList(parent.parent) &&
    ts.isVariableStatement(parent.parent.parent) &&
    parent.parent.parent.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) === true
  )
}

// Lower the actual heap graph at the boundary. A token preserves primitive or
// reference equality. The predicate depends on the tag and all nested values.
const flightWire = (rt: Fiber["rt"], s: RunState, input: Value) => {
  const ids = new Map<string, number>()
  const stack = new Set<string>()
  const expansions = new Set<string>()
  let remaining = 1536
  const token = (key: string): number => {
    const previous = ids.get(key)
    if (previous !== undefined) return previous
    ids.set(key, ids.size)
    return ids.size - 1
  }
  const list = (values: readonly Value[], depth: number) => {
    const parts: string[] = []
    for (const value of values) {
      const term = visit(value, depth + 1)
      if (term === undefined) return undefined
      parts.push(term)
    }
    // Expose the recursive equations to the prover without assuming a verdict.
    for (let i = parts.length - 1; i >= 0; i--) {
      const rest = parts.slice(i + 1).join(",")
      const text = `assert AllSerializable([${parts.slice(i).join(",")}]) == (IsSerializable(${parts[i]}) && AllSerializable([${rest}]));`
      if (text.length > 12000 || expansions.size > 160) return undefined
      expansions.add(text)
    }
    return "[" + parts.join(",") + "]"
  }
  const visit = (raw: Value, depth: number): string | undefined => {
    if (depth > 80 || --remaining < 0) return undefined
    const v = concrete(raw)
    const id = () => token(valueKey(v))
    if (v.kind === "literal") {
      if (v.value === null) return "WNull"
      if (v.value === undefined) return "WToken(UndefinedToken,0)"
      if (typeof v.value === "boolean") return `WBool(${v.value})`
      if (typeof v.value === "string") return `WString(${id()})`
      if (typeof v.value === "bigint") return `WToken(BigIntToken,${id()})`
      return `WToken(NumberToken,${id()})`
    }
    if (v.kind === "atom") {
      if (v.origin === "opaque") return undefined
      if (v.type === "string") return `WString(${id()})`
      if (v.type === "number") return `WToken(NumberToken,${id()})`
      // Bool is a two-case partition with identical serializability.
      if (v.type === "boolean") return "WBool(false)"
      return undefined
    }
    if (v.kind === "function") return serverAction(rt, v.node) ? `WToken(ActionToken,${id()})` : `WFunction(${id()})`
    if (v.kind === "api" && v.name.startsWith("symbol:")) return v.name.startsWith("symbol:registered:") ? `WToken(RegistryToken,${id()})` : `WSymbol(${id()})`
    if (v.kind === "jsx") {
      if (v.type?.kind !== "literal" && v.tag !== "Fragment") return undefined
      const payload = list([...v.props.values(), ...v.children], depth)
      return payload === undefined ? undefined : `WArray(${payload})`
    }
    if (v.kind === "list" && v.materialized) {
      const payload = list(v.materialized, depth)
      return payload === undefined ? undefined : `WArray(${payload})`
    }
    if (v.kind === "promise" && !v.pending && !v.rejected) return visit(v.result, depth + 1)
    if (v.kind !== "heap") return undefined
    if (stack.has(v.id)) return `WToken(BackReference,${id()})`
    stack.add(v.id)
    try {
      if (v.intrinsic === "WeakMap" || v.intrinsic === "WeakSet" || v.intrinsic === "RegExp") return `WClassInst(${id()})`
      if (v.intrinsic === "Binary") return `WToken(BinaryToken,${id()})`
      if (v.intrinsic === "Date") return `WToken(DateToken,${id()})`
      if (v.intrinsic === "Map") {
        const pairs = mapEntries(s, v)
        if (!pairs) return undefined
        const keys = list(
          pairs.map((row) => row[0]),
          depth
        )
        const values = list(
          pairs.map((row) => row[1]),
          depth
        )
        return keys === undefined || values === undefined ? undefined : `WMap(${keys},${values})`
      }
      if (v.intrinsic === "Set" || v.type === "array") {
        const arr = v.intrinsic === "Set" ? trackedSetEntries(s, v) : knownArray(s, v)
        const parts = arr && list(arr, depth)
        return parts === undefined ? undefined : `${v.intrinsic === "Set" ? "WSet" : "WArray"}(${parts})`
      }
      if (v.type !== "object") return undefined
      const fields = propertyEntries(s, v)
      if (!fields || fields.some(([key]) => key.startsWith("@@screenproof/") || key === "__proto__" || key === "toJSON")) return undefined
      const values = list(
        fields.map(([, value]) => value),
        depth
      )
      return values === undefined ? undefined : `WObject([${fields.map(([key]) => token("key:" + key)).join(",")}],${values})`
    } finally {
      stack.delete(v.id)
    }
  }
  const term = visit(input, 0)
  return term && { term, proof: [...expansions, `FlightBoundarySound(${term});`].join("\n") }
}

const propSite = (rt: Fiber["rt"], element: Element, key: string) => {
  const { ts } = rt.program
  const node = element.node
  if (ts.isJsxSelfClosingElement(node) || ts.isJsxOpeningElement(node)) {
    for (const attr of [...node.attributes.properties].reverse()) {
      if (ts.isJsxAttribute(attr) && attr.name.getText() === key) return attr
    }
  }
  return node
}

export const checkFlight = async (path: TreePath, evidence: DeepEvidence, opts: ReactTreeDeepOptions, queries: ReconcileQueries): Promise<void> => {
  for (const fiber of path.fibers) {
    const parent = fiber.parent
    const element = fiber.element
    if (parent === undefined || element === undefined) continue
    const client = fiber.closure.node.getSourceFile()
    const server = parent.closure.node.getSourceFile()
    if (client === server || !directive(fiber.rt, client.statements, "use client") || directive(parent.rt, server.statements, "use client")) continue
    const insideClient = (f: Fiber | undefined): boolean =>
      f === undefined ? false : directive(f.rt, f.closure.node.getSourceFile().statements, "use client") || insideClient(f.parent)
    if (insideClient(parent)) continue
    const props = new Map(element.props)
    if (element.children.length > 0)
      props.set("children", element.children.length === 1 ? element.children[0]! : { kind: "list", id: element.id, site: element.id, trials: [], materialized: element.children })
    for (const [name, value] of props) {
      if (name === "key") continue
      const node = propSite(parent.rt, element, name)
      const owner = parent.rt.component.name
      const lowered = flightWire(fiber.rt, path.state, value)
      if (!lowered) {
        evidence.incomplete(FLIGHT, node, owner, `Prop ${name} has no complete Flight value model.`)
        continue
      }
      const prove = async (goal: string) => {
        const result = await composeReconcile(FLIGHT, node, goal, opts, queries, lowered.proof)
        if (result.receipt !== undefined && !evidence.receipts.includes(result.receipt)) evidence.receipts.push(result.receipt)
        return result
      }
      const test = `SerializeFlight(${lowered.term})`
      const accepted = await prove(test + ".FlightOk?")
      if (accepted.status === "proved") {
        evidence.safe(FLIGHT, node, owner, "smt-proved", `Flight recursively accepts the actual modeled value passed as ${name}.`)
        continue
      }
      // A failed positive proof alone is insufficient. Prove rejection separately.
      const rejected = accepted.status === "refuted" ? await prove(test + " == FlightRejected") : accepted
      if (rejected.status !== "proved") {
        evidence.incomplete(FLIGHT, node, owner, rejected.reason ?? `Flight could not decide ${name} (${rejected.status}).`)
        continue
      }
      const reached = await decide(parent.rt, opts, FLIGHT, path.state, { kind: "literal", value: true }, evidence.receipts)
      if (reached.status === "violation")
        evidence.violation(FLIGHT, node, owner, "smt-proved", {
          message: `The Server Component passes a non-serializable Flight value as ${name} to ${fiber.rt.component.name}.`,
          counterexample: withInputs(`Compose <${fiber.rt.component.name}> with ${name}=${describeValue(value)} -> Flight rejects ${lowered.term}.`, reached.witness),
        })
      else if (reached.status === "inconclusive") evidence.incomplete(FLIGHT, node, owner, reached.reason)
    }
  }
}
