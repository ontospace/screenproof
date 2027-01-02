// Forward may-analysis for indirect dispatch. Values keep their last load
// site, NOT an inequality to any particular function identity. A property
// read can resolve to the caller itself, even through a default object.
import type { CallExpression } from "../../lang/ts"
import type { ReceiptClaim } from "../../receipt"
import { unwrapExpr, type TsExpression } from "../ast-utils"
import { buildCfg, type CfgOp } from "../ts-dataflow"
import { recurrentCalls, replayableEdge } from "./float-cycles"
import { symbolCell, type FloatModel, type Fn } from "./float-model"
import type { TerminationResult } from "./float-termination"

type Origins = ReadonlySet<string>
const other = "unknown",
  fallback = "empty object",
  inherited = "fallback property",
  self = "caller"
const unknown: Origins = new Set([other])
const recordPrefix = "parameter:",
  fieldPrefix = "field:"
const values = (...xs: Origins[]): Origins => new Set(xs.flatMap((x) => [...x]))

// Finite-height product: sets of reaching sources and the upper bound
// 0 < 1 < many on visits to each dispatch within ONE invocation. A call
// may throw or diverge. Its normal successor includes every returning call.
type State = { cells: Map<string, Origins>; visits: Map<CallExpression, number> }
const copy = (s: State): State => ({ cells: new Map(s.cells), visits: new Map(s.visits) })
const merge = (left: State, right: State): boolean => {
  let changed = false
  for (const key of new Set([...left.cells.keys(), ...right.cells.keys()])) {
    const previous = left.cells.get(key)
    const joined = values(previous ?? unknown, right.cells.get(key) ?? unknown)
    if (joined.size !== previous?.size) {
      left.cells.set(key, joined)
      changed = true
    }
  }
  for (const [site, visits] of right.visits)
    if ((left.visits.get(site) ?? 0) < visits) {
      left.visits.set(site, visits)
      changed = true
    }
  return changed
}

const project = (source: Origins, property: string): Origins =>
  new Set([...source].map((x) => (x.startsWith(recordPrefix) ? fieldPrefix + x.slice(recordPrefix.length) + "." + property : x === fallback ? inherited : other)))

const transfer = (m: FloatModel, fn: Fn, writes: ReadonlySet<string>) => {
  const { ts: t } = m
  const read = async (s: State, x: TsExpression): Promise<Origins> => {
    const e = unwrapExpr(t, x)
    if (t.isObjectLiteralExpression(e) && !e.properties.length) return new Set([fallback])
    if (t.isBinaryExpression(e) && (e.operatorToken.kind === t.SyntaxKind.BarBarToken || e.operatorToken.kind === t.SyntaxKind.QuestionQuestionToken))
      return values(await read(s, e.left), await read(s, e.right))
    if (t.isConditionalExpression(e)) return values(await read(s, e.whenTrue), await read(s, e.whenFalse))
    if (t.isPropertyAccessExpression(e)) return project(await read(s, e.expression), e.name.text)
    if (!t.isIdentifier(e)) return unknown
    const id = await symbolCell(m, e)
    if (!id) return unknown
    let origin = s.cells.get(id)
    if (!origin) {
      const symbol = await m.prog.symbolOf(e)
      const d = symbol?.valueDeclaration
      if (!d || symbol.declarations?.length !== 1) return unknown
      if (d === fn) origin = new Set([self])
      else if (
        (t.isParameter(d) && t.isIdentifier(d.name) && !d.initializer && !d.dotDotDotToken) ||
        (t.isBindingElement(d) && !d.initializer && !d.dotDotDotToken && t.isObjectBindingPattern(d.parent) && t.isParameter(d.parent.parent) && !d.parent.parent.initializer)
      )
        origin = new Set([recordPrefix + e.text])
      else return unknown
    }
    // Kills include aliases written from callbacks and assignments hidden
    // inside argument expressions. No strong update can recover precision
    // if a captured binding might change before its next read.
    return writes.has(id) ? values(origin, unknown) : origin
  }

  return async (s: State, op: CfgOp): Promise<Origins | undefined> => {
    if (op.kind === "def") {
      let origin = op.expr && !op.awaited ? await read(s, op.expr) : unknown
      const n = op.node
      if (t.isBindingElement(n)) {
        const key = n.propertyName ?? n.name
        if (!key || !t.isIdentifier(key) || n.dotDotDotToken || !t.isObjectBindingPattern(n.parent) || !t.isVariableDeclaration(n.parent.parent)) origin = unknown
        else {
          origin = project(origin, key.text)
          if (n.initializer) origin = values(origin, await read(s, n.initializer))
        }
      }
      const decl = t.isBindingElement(n) ? n.parent.parent : n
      if (
        !t.isVariableDeclaration(decl) ||
        !t.isVariableDeclarationList(decl.parent) ||
        !(decl.parent.flags & t.NodeFlags.Const) ||
        t.isForOfStatement(decl.parent.parent) ||
        t.isForInStatement(decl.parent.parent)
      )
        origin = values(origin, unknown)
      s.cells.set(op.symbolId, origin)
    }
    if (op.kind === "assign") {
      const prev = s.cells.get(op.symbolId) ?? unknown
      // A destructuring assignment, compound write or property update
      // cannot be interpreted as a plain copy of its right-hand side.
      const rhs = !op.isCompound && !op.propPath && t.isBinaryExpression(op.node) && t.isIdentifier(op.node.left) ? await read(s, op.expr) : unknown
      s.cells.set(op.symbolId, values(prev, rhs))
    }
    if (op.kind === "call" && t.isCallExpression(op.node)) {
      s.visits.set(op.node, Math.min(2, (s.visits.get(op.node) ?? 0) + 1))
      return await read(s, op.calleeExpr)
    }
  }
}

type ActivationBound = { node: CallExpression; description: string }
export type Dispatches = { bounds: ActivationBound[]; edges: TerminationResult[] }

// Keep the fixed-point result distinct from a termination result. Even a
// single local dispatch might re-enter the caller or invoke a diverging body.
export const dispatchClaims = (bounds: readonly ActivationBound[], locate: (node: CallExpression) => string | undefined): ReceiptClaim[] =>
  bounds.flatMap(({ node, description }): ReceiptClaim[] => {
    const subject = locate(node)
    if (subject === undefined) return []
    return [
      {
        ruleId: "ts/non-termination",
        subject,
        property: description,
        level: "static-ir-proved",
        detail:
          "The control-flow fixed point joins possible callback origins and counts up to a second visit. The bound applies within one invocation and leaves external callback termination and re-entry open.",
      },
    ]
  })
export const callbackFlow = async (m: FloatModel, fn: Fn, sites: readonly CallExpression[], writes: ReadonlySet<string>, result: Dispatches) => {
  if (!sites.length) return
  const cfg = await buildCfg(m.prog, fn)
  // Reject exceptional joins, dynamic scopes and unsupported CFG nodes.
  if (cfg.blocks.some((b) => b.inTry || b.ops.some((o) => o.kind === "unmodeled" || o.kind === "concurrent"))) return
  const pending = new Set([cfg.entryId])
  const incoming = new Map<number, State>([[cfg.entryId, { cells: new Map(), visits: new Map() }]])
  const calls = new Map<CallExpression, { origins: Origins; visits: number }>()
  const step = transfer(m, fn, writes)
  for (const id of pending) {
    if (m.opts.signal?.aborted) return
    pending.delete(id)
    const block = cfg.blocks[id]!,
      state = copy(incoming.get(id)!)
    for (const op of block.ops) {
      const origins = await step(state, op)
      if (!origins || op.kind !== "call" || !m.ts.isCallExpression(op.node)) continue
      const prior = calls.get(op.node)
      calls.set(op.node, { origins: prior ? values(prior.origins, origins) : origins, visits: Math.max(prior?.visits ?? 0, state.visits.get(op.node)!) })
    }
    for (const edge of block.succs) {
      const before = incoming.get(edge.to)
      if (!before) incoming.set(edge.to, copy(state))
      if (!before || merge(before, state)) pending.add(edge.to)
    }
  }
  for (const node of sites) {
    const call = calls.get(node)
    if (!call) continue
    const fields = [...call.origins].filter((x) => x.startsWith(fieldPrefix)).map((x) => x.slice(fieldPrefix.length))
    const edges = m.recursion.filter((e) => e.call === node && e.from === fn && e.to === fn)
    if (!fields.length && !edges.length) continue
    // The same function syntax can instantiate different closures. To
    // replay an indirect cycle without a closure token we need a unique
    // declaration and a bare call with no change of receiver.
    const stable = m.ts.isFunctionDeclaration(fn) && m.ts.isSourceFile(fn.parent)
    const cycle = stable
      ? (
          await recurrentCalls(
            m,
            edges.filter((e) => !e.receiver && !e.sourceReceiver && replayableEdge(e))
          )
        )[0]
      : undefined
    if (cycle) {
      result.edges.push({ node, verdict: "refuted", description: "the supplied callback repeats the same recursive frame", evidence: cycle.decision, witness: cycle.trace })
      continue
    }
    const onlyField = fields.length > 0 && [...call.origins].every((x) => x.startsWith(fieldPrefix) || x === inherited)
    if (onlyField && call.visits === 1)
      result.bounds.push({
        node,
        description:
          "At most one dispatch per activation at this site. Its target is loaded through " +
          fields.join(" or ") +
          (call.origins.has(inherited) ? " or a fallback property (including inherited values)" : ""),
      })
    const why = !onlyField
      ? "the callee has another possible definition"
      : call.visits > 1
        ? "a dispatch can repeat in the same activation"
        : "a supplied callback may be the caller"
    result.edges.push({ node, verdict: "inconclusive", description: "Callback termination and re-entry are unresolved because " + why })
  }
}
