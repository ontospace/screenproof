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
import { loadTypeScript, parseSourceFile, type TsModule } from "../ast-utils"

type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export interface SignalExtractOptions {
  readonly fileName?: string
  readonly sourceFile?: TsSourceFile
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

const PROP_NAME_PARENTS = new Set<number>()
const DECL_NAME_PARENTS = new Set<number>()
const getNamedParentSets = (ts: TsModule): readonly [ReadonlySet<number>, ReadonlySet<number>] => {
  if (PROP_NAME_PARENTS.size === 0) {
    for (const k of [ts.SyntaxKind.PropertyAccessExpression, ts.SyntaxKind.PropertyAssignment, ts.SyntaxKind.MethodDeclaration]) PROP_NAME_PARENTS.add(k)
    for (const k of [ts.SyntaxKind.VariableDeclaration, ts.SyntaxKind.PropertyDeclaration, ts.SyntaxKind.PropertySignature, ts.SyntaxKind.Parameter]) DECL_NAME_PARENTS.add(k)
  }
  return [PROP_NAME_PARENTS, DECL_NAME_PARENTS]
}
const isBindingNameMatch = (p: TsNode, n: TsNode): boolean => {
  const b = p as import("typescript").BindingElement
  return b.name === n ? true : b.propertyName === n
}
const isNamedParent = (ts: TsModule, k: number): boolean => {
  const [propSet, declSet] = getNamedParentSets(ts)
  return propSet.has(k) || declSet.has(k)
}
const isNonReadIdentParent = (ts: TsModule, p: TsNode, n: TsNode): boolean => {
  const k = p.kind
  if (isNamedParent(ts, k)) return (p as import("typescript").NamedDeclaration).name === n
  if (k === ts.SyntaxKind.CallExpression) return (p as import("typescript").CallExpression).expression === n
  return k === ts.SyntaxKind.BindingElement ? isBindingNameMatch(p, n) : isSyntaxKindSkip(ts, k, p, n)
}
const NON_READ_PARENT_KINDS = new Set<number>()
const getNonReadKinds = (ts: TsModule): ReadonlySet<number> => {
  if (NON_READ_PARENT_KINDS.size === 0) {
    NON_READ_PARENT_KINDS.add(ts.SyntaxKind.TypeReference)
    NON_READ_PARENT_KINDS.add(ts.SyntaxKind.ImportSpecifier)
    NON_READ_PARENT_KINDS.add(ts.SyntaxKind.ExportSpecifier)
  }
  return NON_READ_PARENT_KINDS
}
const isSyntaxKindSkip = (ts: TsModule, k: number, p: TsNode, n: TsNode): boolean =>
  getNonReadKinds(ts).has(k) ? true : k === ts.SyntaxKind.LabeledStatement && (p as import("typescript").LabeledStatement).label === n

const isBareSignalIdent = (ts: TsModule, n: TsNode, signalIds: ReadonlySet<string>): boolean => {
  if (!ts.isIdentifier(n)) return false
  if (!signalIds.has(n.text)) return false
  return n.parent !== undefined ? !isNonReadIdentParent(ts, n.parent, n) : false
}

const isInsideTypeNode = (ts: TsModule, n: TsNode, boundary: TsNode): boolean => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined && cur !== boundary) {
    if (ts.isTypeNode(cur)) return true
    cur = cur.parent
  }
  return false
}

const FN_OWNER_KINDS = new Set<number>()
const isFnOwnerNode = (ts: TsModule, n: TsNode): boolean => {
  if (FN_OWNER_KINDS.size === 0) {
    FN_OWNER_KINDS.add(ts.SyntaxKind.FunctionDeclaration)
    FN_OWNER_KINDS.add(ts.SyntaxKind.FunctionExpression)
    FN_OWNER_KINDS.add(ts.SyntaxKind.ArrowFunction)
    FN_OWNER_KINDS.add(ts.SyntaxKind.MethodDeclaration)
  }
  return FN_OWNER_KINDS.has(n.kind)
}

const findEnclosingFn = (ts: TsModule, n: TsNode, sf: TsSourceFile): TsNode => {
  let cur: TsNode | undefined = n.parent
  while (cur !== undefined && cur !== sf) {
    if (isFnOwnerNode(ts, cur)) return cur
    cur = cur.parent
  }
  return sf
}

const isScopeVisible = (owner: TsNode, consumer: TsNode, sf: TsSourceFile): boolean => {
  if (owner === sf) return true
  let cur: TsNode | undefined = consumer
  while (cur !== undefined) {
    if (cur === owner) return true
    cur = cur.parent
  }
  return false
}

const isShadowDecl = (ts: TsModule, n: TsNode, signalIds: ReadonlySet<string>): boolean => {
  const isVarOrParam = n.kind === ts.SyntaxKind.VariableDeclaration ? true : n.kind === ts.SyntaxKind.Parameter
  if (!isVarOrParam) return false
  const name = (n as import("typescript").VariableDeclaration).name
  return ts.isIdentifier(name) && signalIds.has(name.text)
}

const collectLocalShadows = (ts: TsModule, body: TsNode, signalIds: ReadonlySet<string>): Set<string> => {
  const shadowed = new Set<string>()
  const walk = (n: TsNode): void => {
    if (isShadowDecl(ts, n, signalIds)) shadowed.add((n as import("typescript").VariableDeclaration | import("typescript").ParameterDeclaration).name.getText())
    ts.forEachChild(n, walk)
  }
  walk(body)
  return shadowed
}

const collectDepsInBody = (ts: TsModule, body: TsNode, signalIds: ReadonlySet<string>): { readonly staticDeps: string[]; readonly dynamicDeps: string[] } => {
  const shadowed = collectLocalShadows(ts, body, signalIds)
  const effectiveIds = shadowed.size > 0 ? new Set([...signalIds].filter((id) => !shadowed.has(id))) : signalIds
  const staticDeps = new Set<string>()
  const dynamicDeps = new Set<string>()
  const visit = (n: TsNode): void => {
    if (ts.isTypeNode(n)) return
    let hit: string | undefined
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.arguments.length === 0 && effectiveIds.has(n.expression.text)) {
      hit = n.expression.text
    } else if (ts.isPropertyAccessExpression(n) && n.name.text === "value" && ts.isIdentifier(n.expression) && effectiveIds.has(n.expression.text)) {
      hit = n.expression.text
    } else if (isBareSignalIdent(ts, n, effectiveIds) && !isInsideTypeNode(ts, n, body)) {
      hit = (n as import("typescript").Identifier).text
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
  const ts = await loadTypeScript()
  if (ts === undefined) {
    return { graph: { scheduler: opts.scheduler ?? "push-naive", nodes: [] }, framework: "unknown", setterToSignal: {}, extractedUpdates: [] }
  }
  const sf = opts.sourceFile ?? parseSourceFile(ts, opts.fileName ?? "signals.ts", source)
  const nodes: SignalNode[] = []
  const signalIds = new Set<string>()
  const setterToSignal: Record<string, string> = {}
  const signalOwners = new Map<string, TsNode>()
  const pendingDerived: { readonly id: string; readonly kind: "computed" | "effect"; readonly body: TsNode; readonly owner: TsNode }[] = []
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
          signalOwners.set(id, findEnclosingFn(ts, n, sf))
          nodes.push({ id, kind: "source", initialValue: parseLiteralValue(ts, n.initializer.arguments[0]) })
          if (setter !== undefined) setterToSignal[setter] = id
        }
      } else if ((callee === "signal" || callee === "makeSignal" || callee === "$state") && ts.isIdentifier(n.name)) {
        setFramework(callee === "signal" ? "preact" : callee === "$state" ? "svelte" : "effect", true)
        const id = n.name.text
        signalIds.add(id)
        signalOwners.set(id, findEnclosingFn(ts, n, sf))
        nodes.push({ id, kind: "source", initialValue: parseLiteralValue(ts, n.initializer.arguments[0]) })
      } else if ((callee === "createMemo" || callee === "computed" || callee === "makeComputed" || callee === "$derived") && ts.isIdentifier(n.name)) {
        setFramework(callee === "createMemo" ? "solid" : callee === "computed" ? "preact" : callee === "$derived" ? "svelte" : "effect")
        const id = n.name.text
        const arg0 = n.initializer.arguments[0]
        const owner = findEnclosingFn(ts, n, sf)
        signalIds.add(id)
        signalOwners.set(id, owner)
        if (arg0 !== undefined) {
          const body = ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0) ? arg0.body : arg0
          pendingDerived.push({ id, kind: "computed", body, owner })
        }
      }
    }
    if (ts.isCallExpression(n)) {
      const callee = n.expression.getText(sf)
      if (callee === "createEffect" || callee === "effect" || callee === "makeEffect" || callee === "$effect") {
        setFramework(callee === "createEffect" ? "solid" : callee === "effect" ? "preact" : callee === "$effect" ? "svelte" : "effect")
        const arg0 = n.arguments[0]
        if (arg0 !== undefined && (ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0))) {
          pendingDerived.push({ id: `effect_${pendingDerived.length}`, kind: "effect", body: arg0.body, owner: findEnclosingFn(ts, n, sf) })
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
    const visibleIds = new Set(allIds.filter((id) => isScopeVisible(signalOwners.get(id) ?? sf, item.owner, sf)))
    const deps = collectDepsInBody(ts, item.body, visibleIds)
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
