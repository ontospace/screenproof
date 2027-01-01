import { forEachChildAsync } from "../../lang/ts/async"
import type { Expression, FunctionLikeDeclaration, Identifier, Node, Symbol } from "../../lang/ts"
import { unwrapExpr } from "../ast-utils"
import { isHostEventName } from "../react/host-events"
import { buildCfg, type DataflowProgram } from "../ts-dataflow"
import { clockValue, importedMember } from "./output-flow"
import { sourceSite } from "./render-ir"
import type { RenderEntry, RenderProof } from "./render-source"
import { functionNode } from "./scope"

type Phase = "effect" | "event" | "render"
type Access = { readonly kind: "alias"; readonly symbol: Symbol } | { readonly kind: "store" | "read" | "escape"; readonly phase: Phase; readonly node: Node }

const deferredEffects = new Set(["react.useEffect", "react.useLayoutEffect", "react.useInsertionEffect"])
const executionPhase = async (p: DataflowProgram, owner: FunctionLikeDeclaration, read: Node): Promise<Phase> => {
  const { ts } = p
  for (let node = read; node !== owner && node.parent; node = node.parent) {
    if (!ts.isArrowFunction(node) && !ts.isFunctionExpression(node)) continue
    const parent = node.parent
    if (ts.isCallExpression(parent) && parent.arguments[0] === node && deferredEffects.has((await importedMember(p, parent.expression)) ?? "")) return "effect"
    // A handler on the returned native element is registered by React DOM.
    // A callback passed through user code or another component may run now.
    if (!ts.isJsxExpression(parent) || !ts.isJsxAttribute(parent.parent)) continue
    const attr = parent.parent
    if (!ts.isIdentifier(attr.name) || !isHostEventName(attr.name.text)) continue
    const opening = attr.parent.parent
    if (!ts.isIdentifier(opening.tagName) || !/^[a-z][a-z0-9]*$/.test(opening.tagName.text)) continue
    let root: Node = ts.isJsxOpeningElement(opening) ? opening.parent : opening
    while (ts.isParenthesizedExpression(root.parent)) root = root.parent
    if (!ts.isReturnStatement(root.parent) && owner.body !== root) continue
    let enclosing = root.parent
    while (enclosing !== owner && !ts.isFunctionLike(enclosing) && enclosing.parent) enclosing = enclosing.parent
    if (enclosing === owner) return "event"
  }
  return "render"
}

const localUse = async (p: DataflowProgram, owner: FunctionLikeDeclaration, ref: Identifier): Promise<Access> => {
  const { ts } = p
  let node: Expression = ref
  while (ts.isParenthesizedExpression(node.parent) || ts.isNonNullExpression(node.parent) || ts.isAsExpression(node.parent)) node = node.parent
  const parent = node.parent
  if (
    ts.isVariableDeclaration(parent) &&
    parent.initializer === node &&
    ts.isVariableDeclarationList(parent.parent) &&
    parent.parent.flags & ts.NodeFlags.Const &&
    ts.isIdentifier(parent.name)
  ) {
    const symbol = await p.symbolOf(parent.name)
    if (symbol) return { kind: "alias", symbol }
  }
  const phase = await executionPhase(p, owner, ref)
  if (ts.isPropertyAccessExpression(parent) && parent.expression === node && parent.name.text === "current") {
    const update = parent.parent
    if (ts.isBinaryExpression(update) && update.left === parent && update.operatorToken.kind === ts.SyntaxKind.EqualsToken) return { kind: "store", phase, node }
    return { kind: "read", phase, node }
  }
  return { kind: "escape", phase, node }
}

const refGraph = async (p: DataflowProgram, fn: FunctionLikeDeclaration) => {
  const { ts, checker } = p
  const edges = new Map<Symbol, Access[]>()
  let dynamic = false
  const visit = async (node: Node) => {
    if (ts.isTypeNode(node)) return
    const target = ts.isCallExpression(node) ? unwrapExpr(ts, node.expression) : undefined
    if (ts.isWithStatement(node) || (target && ts.isIdentifier(target) && target.text === "eval")) dynamic = true
    if (ts.isIdentifier(node)) {
      const parent = node.parent
      const declaration = ts.isVariableDeclaration(parent) && parent.name === node
      const symbol = ts.isShorthandPropertyAssignment(parent) && parent.name === node ? await checker.getShorthandAssignmentValueSymbol(parent) : await p.symbolOf(node)
      if (!declaration && symbol) {
        const uses = edges.get(symbol) ?? []
        uses.push(await localUse(p, fn, node))
        edges.set(symbol, uses)
      }
    }
    await forEachChildAsync(node, visit)
  }
  if (fn.body) await visit(fn.body)
  if (!dynamic) return edges
}

// A may-reachability fixed point over aliases and use phases. A write to
// ordinary current storage does not read the previous payload. Passing the
// cell to unresolved code can read it immediately, as can invoking a closure.
const accessSummary = (edges: ReadonlyMap<Symbol, readonly Access[]>, start: Symbol) => {
  const reachable = new Set([start])
  const sinks = new Set<string>()
  for (const symbol of reachable) {
    for (const edge of edges.get(symbol) ?? []) {
      if (edge.kind === "alias") reachable.add(edge.symbol)
      else if (edge.kind !== "store" && edge.phase === "render") return
      else sinks.add((edge.kind === "store" ? "payload overwrite" : edge.kind + " in " + edge.phase) + " at line " + sourceSite(edge.node).line)
    }
  }
  if (sinks.size) return { sinks, aliases: reachable.size - 1 }
}

const references = async (p: DataflowProgram, entry: RenderEntry) => {
  const { ts } = p
  const node = ts.isVariableDeclaration(entry.node) && entry.node.initializer ? unwrapExpr(ts, entry.node.initializer) : entry.node
  if (!functionNode({ program: p }, node) || !node.body) return []
  const graph = await buildCfg(p, node)
  const live = new Set([graph.entryId])
  const cells: { symbol: Symbol; origin: Expression }[] = []
  for (const id of live) {
    const block = graph.blocks[id]!
    for (const op of block.ops) {
      if (op.kind === "unmodeled") return []
      if (
        op.kind !== "def" ||
        !op.expr ||
        !ts.isVariableDeclaration(op.node) ||
        !ts.isIdentifier(op.node.name) ||
        !ts.isVariableDeclarationList(op.node.parent) ||
        !(op.node.parent.flags & ts.NodeFlags.Const)
      )
        continue
      const call = unwrapExpr(ts, op.expr)
      if (!ts.isCallExpression(call) || call.arguments.length !== 1 || (await importedMember(p, call.expression)) !== "react.useRef") continue
      const origin = unwrapExpr(ts, call.arguments[0]!)
      const symbol = await p.symbolOf(op.node.name)
      if (symbol && (await clockValue(p, origin))) cells.push({ symbol, origin })
    }
    for (const edge of block.succs) live.add(edge.to)
  }
  if (!cells.length || !graph.exitIds.some((id) => live.has(id))) return []
  const edges = await refGraph(p, node)
  if (!edges) return []
  return cells.flatMap(({ symbol, origin }) => {
    const use = accessSummary(edges, symbol)
    return use ? [{ ...use, line: sourceSite(origin).line }] : []
  })
}

/** Independent component summary, including local children reached from a
 * selected entry. It concerns one input to the initial render, never the
 * success of an unresolved parent or equality of the whole component. */
export const deferredClockClaims = async (p: DataflowProgram, entries: readonly RenderEntry[], ruleId: string, file: string, digest: string) => {
  const { ts } = p
  const nodes = new Map(entries.map((entry) => [entry.node, entry]))
  const claims: RenderProof[] = []
  for (const entry of nodes.values()) {
    const visit = async (node: Node) => {
      if ((ts.isJsxOpeningElement(node) || ts.isJsxSelfClosingElement(node)) && ts.isIdentifier(node.tagName)) {
        const def = (await p.symbolOf(node.tagName))?.valueDeclaration
        if (def && def.getSourceFile() === entry.module && !nodes.has(def) && (ts.isFunctionDeclaration(def) || ts.isVariableDeclaration(def)))
          nodes.set(def, { ...entry, node: def, site: sourceSite(def), name: node.tagName.text })
      }
      await forEachChildAsync(node, visit)
    }
    await visit(entry.node)
    for (const source of await references(p, entry))
      claims.push({
        ruleId,
        level: "static-ir-proved",
        subject: file + ":" + source.line + " (" + entry.name + ")",
        property: "The initial render cannot observe this clock value through its local React ref.",
        detail:
          "Under a standard mounted React invocation, tracked " +
          source.aliases +
          " aliases. Uses include " +
          [...source.sinks].join(", ") +
          ". This checks only the initial ref payload (" +
          digest +
          ").",
      })
  }
  return claims
}
