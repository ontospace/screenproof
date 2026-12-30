// lemmascript-exempt(io-adapter): P29 SignalProof TypeScript extractor delegating to src/check/signals/index.ts.
import {
  verifySignalGraph,
  type SchedulerMode,
  type SignalGraph,
  type SignalInvariant,
  type SignalNode,
  type SignalReport,
  type SignalUpdateBatch,
} from "../../check/signals/index"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export interface SignalExtractOptions {
  readonly fileName?: string
  readonly scheduler?: SchedulerMode
  readonly invariants?: readonly SignalInvariant[]
  readonly updates?: readonly SignalUpdateBatch[]
}

export interface SignalExtractResult {
  readonly graph: SignalGraph
  readonly framework: "solid" | "preact" | "svelte" | "effect" | "unknown"
  readonly setterToSignal: Readonly<Record<string, string>>
  readonly extractedUpdates: readonly SignalUpdateBatch[]
}

const loadTs = async (): Promise<TsModule | undefined> => {
  try {
    const mod = await import("typescript")
    return (mod as { readonly default?: TsModule }).default ?? mod
  } catch {
    return undefined
  }
}

const isConditional = (ts: TsModule, node: TsNode, boundary: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && cur !== boundary) {
    if (ts.isIfStatement(cur) || ts.isConditionalExpression(cur) || ts.isSwitchStatement(cur)) return true
    if (ts.isBinaryExpression(cur) && (cur.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || cur.operatorToken.kind === ts.SyntaxKind.BarBarToken)) return true
    cur = cur.parent
  }
  return false
}

const parseLiteralValue = (ts: TsModule, node: TsNode | undefined): unknown => {
  if (node === undefined) return undefined
  if (ts.isNumericLiteral(node)) return Number(node.text)
  if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(node.operand)) return -Number(node.operand.text)
  if (node.kind === ts.SyntaxKind.TrueKeyword) return true
  if (node.kind === ts.SyntaxKind.FalseKeyword) return false
  if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return node.text
  return undefined
}

const compileSimpleCompute = (exprText: string, signalIds: readonly string[]): ((values: Readonly<Record<string, unknown>>) => unknown) | undefined => {
  const trimmed = exprText.trim()
  // Normalize getter calls `a()` and `.value` reads `a.value`
  const norm = (s: string): string => {
    let out = s.trim()
    for (const id of signalIds) {
      out = out.replaceAll(new RegExp(`\\b${id}\\s*\\(\\s*\\)`, "g"), `__v["${id}"]`)
      out = out.replaceAll(new RegExp(`\\b${id}\\.value\\b`, "g"), `__v["${id}"]`)
      out = out.replaceAll(new RegExp(`\\b${id}\\b`, "g"), `__v["${id}"]`)
    }
    return out
  }
  const addMatch = /^(.+?)\s*\+\s*(.+)$/.exec(trimmed)
  if (addMatch?.[1] !== undefined && addMatch[2] !== undefined) {
    const leftExpr = addMatch[1]
    const rightExpr = addMatch[2]
    const evalSide = (side: string, values: Readonly<Record<string, unknown>>): number | undefined => {
      const s = side.trim()
      const mul = /^([A-Za-z_]\w*)(?:\(\)|\.value)?\s*\*\s*(\d+)$/.exec(s)
      if (mul?.[1] !== undefined && mul[2] !== undefined) {
        const base = values[mul[1]]
        return typeof base === "number" ? base * Number(mul[2]) : undefined
      }
      const id = /^([A-Za-z_]\w*)(?:\(\)|\.value)?$/.exec(s)?.[1]
      if (id !== undefined && typeof values[id] === "number") return values[id] as number
      const num = Number(s)
      return Number.isFinite(num) && s.length > 0 ? num : undefined
    }
    const lhsRaw = norm(leftExpr)
    if (lhsRaw.includes("__v[")) {
      return (values: Readonly<Record<string, unknown>>): unknown => {
        const l = evalSide(leftExpr, values)
        const r = evalSide(rightExpr, values)
        return l !== undefined && r !== undefined ? l + r : undefined
      }
    }
  }
  const mulMatch = /^([A-Za-z_]\w*)(?:\(\)|\.value)?\s*\*\s*(\d+)$/.exec(trimmed)
  if (mulMatch?.[1] !== undefined && mulMatch[2] !== undefined) {
    const id = mulMatch[1]
    const k = Number(mulMatch[2])
    return (values: Readonly<Record<string, unknown>>): unknown => (typeof values[id] === "number" ? (values[id] as number) * k : undefined)
  }
  return undefined
}

const collectDepsInBody = (ts: TsModule, sf: TsSourceFile, body: TsNode, signalIds: ReadonlySet<string>): { readonly staticDeps: string[]; readonly dynamicDeps: string[] } => {
  const staticDeps = new Set<string>()
  const dynamicDeps = new Set<string>()
  const visit = (n: TsNode): void => {
    let hit: string | undefined
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.arguments.length === 0 && signalIds.has(n.expression.text)) {
      hit = n.expression.text
    } else if (ts.isPropertyAccessExpression(n) && n.name.text === "value" && ts.isIdentifier(n.expression) && signalIds.has(n.expression.text)) {
      hit = n.expression.text
    } else if (ts.isIdentifier(n) && signalIds.has(n.text)) {
      const p = n.parent
      if (!(p && ts.isVariableDeclaration(p) && p.name === n) && !(p && ts.isCallExpression(p) && p.expression === n)) {
        hit = n.text
      }
    }
    if (hit !== undefined) {
      if (isConditional(ts, n, body)) dynamicDeps.add(hit)
      else staticDeps.add(hit)
    }
    ts.forEachChild(n, visit)
  }
  visit(body)
  return {
    staticDeps: [...staticDeps],
    dynamicDeps: [...dynamicDeps].filter((d) => !staticDeps.has(d)),
  }
}

/**
 * Extract a P29 `SignalGraph` from Solid, Preact, Svelte 5 runes, or Effect-style reactive TS code.
 */
export const extractSignalGraph = async (source: string, opts: SignalExtractOptions = {}): Promise<SignalExtractResult> => {
  const ts = await loadTs()
  if (ts === undefined) {
    return { graph: { scheduler: opts.scheduler ?? "push-naive", nodes: [] }, framework: "unknown", setterToSignal: {}, extractedUpdates: [] }
  }
  const sf = ts.createSourceFile(opts.fileName ?? "signals.ts", source, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TSX)
  const nodes: SignalNode[] = []
  const signalIds = new Set<string>()
  const setterToSignal: Record<string, string> = {}
  const pendingDerived: { readonly id: string; readonly kind: "computed" | "effect"; readonly body: TsNode }[] = []
  const state: { framework: SignalExtractResult["framework"] } = { framework: "unknown" }
  const setFramework = (fw: SignalExtractResult["framework"], force = false): void => {
    if (force || state.framework === "unknown") state.framework = fw
  }

  // Pass 1: discover sources, computeds, effects, and setters.
  const pass1 = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && n.initializer !== undefined && ts.isCallExpression(n.initializer)) {
      const callee = n.initializer.expression.getText(sf)
      if (callee === "createSignal" && ts.isArrayBindingPattern(n.name)) {
        setFramework("solid", true)
        const id = n.name.elements[0]?.getText(sf)
        const setter = n.name.elements[1]?.getText(sf)
        if (id !== undefined) {
          signalIds.add(id)
          nodes.push({ id, kind: "source", initialValue: parseLiteralValue(ts, n.initializer.arguments[0]) })
          if (setter !== undefined) setterToSignal[setter] = id
        }
      } else if ((callee === "signal" || callee === "makeSignal" || callee === "$state") && ts.isIdentifier(n.name)) {
        setFramework(callee === "signal" ? "preact" : callee === "$state" ? "svelte" : "effect", true)
        const id = n.name.text
        signalIds.add(id)
        nodes.push({ id, kind: "source", initialValue: parseLiteralValue(ts, n.initializer.arguments[0]) })
      } else if ((callee === "createMemo" || callee === "computed" || callee === "makeComputed" || callee === "$derived") && ts.isIdentifier(n.name)) {
        setFramework(callee === "createMemo" ? "solid" : callee === "computed" ? "preact" : callee === "$derived" ? "svelte" : "effect")
        const id = n.name.text
        const arg0 = n.initializer.arguments[0]
        signalIds.add(id)
        if (arg0 !== undefined) {
          const body = ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0) ? arg0.body : arg0
          pendingDerived.push({ id, kind: "computed", body })
        }
      }
    }
    if (ts.isCallExpression(n)) {
      const callee = n.expression.getText(sf)
      if (callee === "createEffect" || callee === "effect" || callee === "makeEffect" || callee === "$effect") {
        setFramework(callee === "createEffect" ? "solid" : callee === "effect" ? "preact" : callee === "$effect" ? "svelte" : "effect")
        const arg0 = n.arguments[0]
        if (arg0 !== undefined && (ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0))) {
          pendingDerived.push({ id: `effect_${pendingDerived.length}`, kind: "effect", body: arg0.body })
        }
      }
    }
    ts.forEachChild(n, pass1)
  }
  pass1(sf)
  const framework = state.framework

  // Pass 2: collect static and dynamic dependencies + compile simple compute bodies.
  const allIds = [...signalIds]
  for (const item of pendingDerived) {
    const deps = collectDepsInBody(ts, sf, item.body, signalIds)
    if (item.kind === "computed") {
      const compute = compileSimpleCompute(item.body.getText(sf), allIds)
      nodes.push({
        id: item.id,
        kind: "computed",
        deps: deps.staticDeps,
        ...(deps.dynamicDeps.length > 0 ? { dynamicDeps: deps.dynamicDeps } : {}),
        ...(compute !== undefined ? { compute } : {}),
      })
    } else {
      nodes.push({
        id: item.id,
        kind: "effect",
        deps: deps.staticDeps,
        ...(deps.dynamicDeps.length > 0 ? { dynamicDeps: deps.dynamicDeps } : {}),
      })
    }
  }

  // Pass 3: extract write sequences (batched vs unbatched)
  const extractedUpdates: SignalUpdateBatch[] = []
  const collectWrites = (block: TsNode, name: string, batched: boolean): void => {
    const writes: { signalId: string; value: unknown }[] = []
    const walk = (n: TsNode): void => {
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
        const sigId = setterToSignal[n.expression.text]
        if (sigId !== undefined) writes.push({ signalId: sigId, value: parseLiteralValue(ts, n.arguments[0]) })
      } else if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        if (ts.isPropertyAccessExpression(n.left) && n.left.name.text === "value" && ts.isIdentifier(n.left.expression) && signalIds.has(n.left.expression.text)) {
          writes.push({ signalId: n.left.expression.text, value: parseLiteralValue(ts, n.right) })
        }
      }
      ts.forEachChild(n, walk)
    }
    walk(block)
    if (writes.length > 0) extractedUpdates.push({ name, batched, writes })
  }

  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
      const text = stmt.body.getText(sf)
      const batched = /\bbatch\s*\(/.test(text)
      collectWrites(stmt.body, stmt.name.text, batched)
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
          const text = decl.initializer.body.getText(sf)
          collectWrites(decl.initializer.body, decl.name.text, /\bbatch\s*\(/.test(text))
        }
      }
    }
  }

  const scheduler: SchedulerMode =
    opts.scheduler ?? (source.includes("push-naive") ? "push-naive" : framework === "preact" || framework === "solid" ? "push-pull-epoch" : "push-naive")

  const graph: SignalGraph = {
    scheduler,
    nodes,
    ...(opts.invariants !== undefined ? { invariants: opts.invariants } : {}),
    updates: opts.updates ?? extractedUpdates,
  }
  return { graph, framework, setterToSignal, extractedUpdates }
}

/**
 * Extract and verify a P29 fine-grained reactive signal graph from TypeScript source,
 * delegating diamond glitches, dynamic cycles, and unbatched invariant checks to `verifySignalGraph`.
 */
export const verifySignalSource = async (source: string, opts: SignalExtractOptions = {}): Promise<{ readonly extracted: SignalExtractResult; readonly report: SignalReport }> => {
  const extracted = await extractSignalGraph(source, opts)
  const report = verifySignalGraph(extracted.graph)
  return { extracted, report }
}
