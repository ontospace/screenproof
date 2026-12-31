// lemmascript-exempt(io-adapter): Auto-extracts Statechart models from useReducer, XState createMachine, and init/update TS/TSX ASTs.
import type { StateNode, Statechart, Transition } from "../check/statechart/types"

type TsModule = typeof import("typescript")
type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile
type TsExpression = import("typescript").Expression
type TsStatement = import("typescript").Statement
type TsFnLike = import("typescript").FunctionLikeDeclarationBase
type TsObj = import("typescript").ObjectLiteralExpression

/** Metadata and extracted `Statechart` returned by `extractReducers`. */
export interface ExtractedStatechart {
  readonly source: "useReducer" | "xstate" | "update"
  readonly name: string
  readonly file: string
  readonly line: number
  readonly chart: Statechart
}

/** Input options for AST-based reducer and state machine extraction. */
export interface ExtractReducersOptions {
  readonly filePath: string
  readonly source?: string
  readonly sourceFile?: TsSourceFile
  readonly ts?: TsModule
}

const DISCRIMINANT_KEYS = ["status", "state", "kind", "type", "tag", "phase", "mode", "step"] as const
const EVENT_KEYS = ["type", "kind", "tag", "event", "action"] as const
const ERROR_STATE_RE = /(?:^|[_-])(error|err|failed|failure|invalid|fault|rejected)(?:$|[_-])/i
const TERMINAL_STATE_RE = /^(done|complete|completed|finished|submitted|final|closed|destroyed|archived)$/i

let cachedTs: TsModule | null | undefined
const loadTs = async (override?: TsModule): Promise<TsModule | undefined> => {
  if (override !== undefined) return override
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    cachedTs = await import("typescript")
    return cachedTs
  } catch {
    cachedTs = null
    return undefined
  }
}

const lineOf = (sf: TsSourceFile, pos: number): number => sf.getLineAndCharacterOfPosition(pos).line + 1
const isFnLike = (ts: TsModule, node: TsNode): node is TsFnLike => ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node) || ts.isArrowFunction(node)

const unwrapExpr = (ts: TsModule, expr: TsExpression): TsExpression => {
  let cur: TsExpression = expr
  while (ts.isParenthesizedExpression(cur) || ts.isAsExpression(cur) || ts.isSatisfiesExpression(cur) || ts.isNonNullExpression(cur) || ts.isTypeAssertionExpression(cur)) {
    cur = cur.expression
  }
  return cur
}

const propNameText = (ts: TsModule, name: import("typescript").PropertyName): string | undefined =>
  ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name) || ts.isNoSubstitutionTemplateLiteral(name) ? name.text : undefined

const strLit = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  return ts.isStringLiteral(u) || ts.isNoSubstitutionTemplateLiteral(u) ? u.text : undefined
}

const objProp = (ts: TsModule, obj: TsObj, key: string): TsExpression | undefined => {
  for (const prop of obj.properties) {
    if (ts.isPropertyAssignment(prop) && propNameText(ts, prop.name) === key) return prop.initializer
  }
  return undefined
}

const detectDiscriminant = (ts: TsModule, initExpr: TsExpression): { readonly key?: string; readonly initial?: string } => {
  const u = unwrapExpr(ts, initExpr)
  const str = strLit(ts, u)
  if (str !== undefined) return { initial: str }
  if (ts.isObjectLiteralExpression(u)) {
    for (const key of DISCRIMINANT_KEYS) {
      const val = objProp(ts, u, key)
      const lit = val !== undefined ? strLit(ts, val) : undefined
      if (lit !== undefined) return { key, initial: lit }
    }
  }
  return {}
}

const matchMember = (ts: TsModule, expr: TsExpression, paramName: string, allowedKeys: readonly string[]): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u) && u.text === paramName) return ""
  if (ts.isPropertyAccessExpression(u)) {
    const obj = unwrapExpr(ts, u.expression)
    if (ts.isIdentifier(obj) && obj.text === paramName && allowedKeys.includes(u.name.text)) return u.name.text
  }
  return undefined
}

const extractReturnedState = (ts: TsModule, expr: TsExpression, discKey: string | undefined): readonly string[] => {
  const u = unwrapExpr(ts, expr)
  if (ts.isConditionalExpression(u)) return [...extractReturnedState(ts, u.whenTrue, discKey), ...extractReturnedState(ts, u.whenFalse, discKey)]
  if (discKey === undefined) {
    const lit = strLit(ts, u)
    return lit !== undefined ? [lit] : []
  }
  if (ts.isObjectLiteralExpression(u)) {
    const val = objProp(ts, u, discKey)
    const lit = val !== undefined ? strLit(ts, val) : undefined
    return lit !== undefined ? [lit] : []
  }
  return []
}

const extractGuardStates = (ts: TsModule, cond: TsExpression, param: string, discKey: string | undefined): readonly string[] => {
  const u = unwrapExpr(ts, cond)
  if (!ts.isBinaryExpression(u)) return []
  const op = u.operatorToken.kind
  const keys = discKey !== undefined ? [discKey] : DISCRIMINANT_KEYS
  if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken) {
    const lk = matchMember(ts, u.left, param, keys)
    const rl = strLit(ts, u.right)
    if (lk !== undefined && rl !== undefined) return [rl]
    const rk = matchMember(ts, u.right, param, keys)
    const ll = strLit(ts, u.left)
    if (rk !== undefined && ll !== undefined) return [ll]
  }
  if (op === ts.SyntaxKind.BarBarToken) return [...extractGuardStates(ts, u.left, param, discKey), ...extractGuardStates(ts, u.right, param, discKey)]
  if (op === ts.SyntaxKind.AmpersandAmpersandToken) {
    const l = extractGuardStates(ts, u.left, param, discKey)
    return l.length > 0 ? l : extractGuardStates(ts, u.right, param, discKey)
  }
  return []
}

interface RawTransition {
  readonly from: string | undefined
  readonly to: string
  readonly event: string
  readonly guard?: string
}

const collectClauseGroups = (
  ts: TsModule,
  sw: import("typescript").SwitchStatement,
  extractKey: (expr: TsExpression) => string | undefined
): readonly { readonly keys: readonly string[]; readonly stmts: readonly TsStatement[] }[] => {
  const groups: { keys: string[]; stmts: readonly TsStatement[] }[] = []
  let pending: string[] = []
  for (const clause of sw.caseBlock.clauses) {
    if (ts.isCaseClause(clause)) {
      const k = extractKey(clause.expression)
      if (k !== undefined) pending.push(k)
      if (clause.statements.length > 0) {
        groups.push({ keys: pending, stmts: clause.statements })
        pending = []
      }
    } else if (clause.statements.length > 0) {
      groups.push({ keys: [], stmts: clause.statements })
      pending = []
    }
  }
  return groups
}

const collectReturnsFromStmt = (
  ts: TsModule,
  stmt: TsStatement,
  stateParam: string,
  discKey: string | undefined,
  eventName: string,
  activeFrom: readonly string[],
  out: RawTransition[]
): void => {
  if (ts.isReturnStatement(stmt) && stmt.expression !== undefined) {
    for (const to of extractReturnedState(ts, stmt.expression, discKey)) {
      if (activeFrom.length === 0) out.push({ from: undefined, to, event: eventName })
      else for (const from of activeFrom) out.push({ from, to, event: eventName })
    }
    return
  }
  if (ts.isBlock(stmt)) {
    for (const child of stmt.statements) collectReturnsFromStmt(ts, child, stateParam, discKey, eventName, activeFrom, out)
    return
  }
  if (ts.isIfStatement(stmt)) {
    const guarded = extractGuardStates(ts, stmt.expression, stateParam, discKey)
    collectReturnsFromStmt(ts, stmt.thenStatement, stateParam, discKey, eventName, guarded.length > 0 ? guarded : activeFrom, out)
    if (stmt.elseStatement !== undefined) collectReturnsFromStmt(ts, stmt.elseStatement, stateParam, discKey, eventName, activeFrom, out)
    return
  }
  if (ts.isSwitchStatement(stmt)) {
    const matched = matchMember(ts, stmt.expression, stateParam, discKey !== undefined ? [discKey] : DISCRIMINANT_KEYS)
    for (const g of collectClauseGroups(ts, stmt, (e) => (matched !== undefined ? strLit(ts, e) : undefined))) {
      const fromList = g.keys.length > 0 ? g.keys : activeFrom
      for (const cs of g.stmts) collectReturnsFromStmt(ts, cs, stateParam, discKey, eventName, fromList, out)
    }
  }
}

const extractReducerTransitions = (ts: TsModule, fn: TsFnLike, discKey: string | undefined): readonly RawTransition[] => {
  const sp = fn.parameters[0]
  const ap = fn.parameters[1]
  if (sp === undefined || ap === undefined || !ts.isIdentifier(sp.name) || !ts.isIdentifier(ap.name) || fn.body === undefined) return []
  const stateParam = sp.name.text
  const actionParam = ap.name.text
  const out: RawTransition[] = []
  let activeDiscKey = discKey

  if (!ts.isBlock(fn.body)) {
    for (const to of extractReturnedState(ts, fn.body, activeDiscKey)) out.push({ from: undefined, to, event: "UPDATE" })
    return out
  }

  const visitStmt = (stmt: TsStatement): void => {
    if (ts.isSwitchStatement(stmt)) {
      if (matchMember(ts, stmt.expression, actionParam, EVENT_KEYS) !== undefined) {
        for (const g of collectClauseGroups(ts, stmt, (e) => strLit(ts, e))) {
          for (const ev of g.keys) for (const cs of g.stmts) collectReturnsFromStmt(ts, cs, stateParam, activeDiscKey, ev, [], out)
        }
        return
      }
      const stateKey = matchMember(ts, stmt.expression, stateParam, activeDiscKey !== undefined ? [activeDiscKey] : DISCRIMINANT_KEYS)
      if (stateKey !== undefined) {
        if (activeDiscKey === undefined && stateKey.length > 0) activeDiscKey = stateKey
        for (const g of collectClauseGroups(ts, stmt, (e) => strLit(ts, e))) {
          for (const cs of g.stmts) {
            if (ts.isSwitchStatement(cs) && matchMember(ts, cs.expression, actionParam, EVENT_KEYS) !== undefined) {
              for (const ng of collectClauseGroups(ts, cs, (e) => strLit(ts, e))) {
                for (const ev of ng.keys) for (const ncs of ng.stmts) collectReturnsFromStmt(ts, ncs, stateParam, activeDiscKey, ev, g.keys, out)
              }
            }
          }
        }
      }
      return
    }
    if (ts.isIfStatement(stmt)) {
      for (const ev of extractGuardStates(ts, stmt.expression, actionParam, EVENT_KEYS[0])) {
        collectReturnsFromStmt(ts, stmt.thenStatement, stateParam, activeDiscKey, ev, [], out)
      }
      if (stmt.elseStatement !== undefined) visitStmt(stmt.elseStatement)
    }
  }

  for (const stmt of fn.body.statements) visitStmt(stmt)
  return out
}

const buildChartFromRaw = (id: string, initial: string, raw: readonly RawTransition[]): Statechart | undefined => {
  const stateIds = new Set<string>([initial])
  for (const tx of raw) {
    if (tx.from !== undefined) stateIds.add(tx.from)
    stateIds.add(tx.to)
  }
  if (stateIds.size < 2 && raw.length === 0) return undefined
  const errorStates = [...stateIds].filter((s) => ERROR_STATE_RE.test(s))
  const nodes: StateNode[] = [...stateIds].map((nodeId) => ({
    id: nodeId,
    kind: "atomic",
    ...(nodeId === initial && errorStates.length > 0 ? { isRecoveryTarget: true } : {}),
    ...(TERMINAL_STATE_RE.test(nodeId) ? { isTerminal: true } : {}),
  }))
  const transitions: Transition[] = []
  const seen = new Set<string>()
  for (const tx of raw) {
    const sources = tx.from !== undefined ? [tx.from] : [...stateIds].filter((s) => !TERMINAL_STATE_RE.test(s))
    for (const from of sources) {
      const key = `${from}|${tx.event}|${tx.to}`
      if (seen.has(key)) continue
      seen.add(key)
      transitions.push({
        id: `${id}_${transitions.length}`,
        from,
        to: tx.to,
        event: tx.event,
        kind: from !== initial && tx.to === initial && ERROR_STATE_RE.test(from) ? "recovery" : "normal",
        ...(tx.guard !== undefined ? { guard: tx.guard } : {}),
      })
    }
  }
  return { id, initial, nodes, transitions, ...(errorStates.length > 0 ? { errorStates } : {}) }
}

const parseXstateTarget = (ts: TsModule, expr: TsExpression): { readonly target?: string; readonly guard?: string } => {
  const lit = strLit(ts, expr)
  if (lit !== undefined) return { target: lit }
  const u = unwrapExpr(ts, expr)
  if (!ts.isObjectLiteralExpression(u)) return {}
  const tExpr = objProp(ts, u, "target")
  const gExpr = objProp(ts, u, "guard") ?? objProp(ts, u, "cond")
  const target = tExpr !== undefined ? strLit(ts, tExpr) : undefined
  const guard = gExpr !== undefined ? gExpr.getText() : undefined
  return { ...(target !== undefined ? { target } : {}), ...(guard !== undefined ? { guard } : {}) }
}

const extractXstateMachine = (ts: TsModule, obj: TsObj, fallbackId: string): Statechart | undefined => {
  const idExpr = objProp(ts, obj, "id")
  const initialExpr = objProp(ts, obj, "initial")
  const statesExpr = objProp(ts, obj, "states")
  const initial = initialExpr !== undefined ? strLit(ts, initialExpr) : undefined
  const statesObj = statesExpr !== undefined ? unwrapExpr(ts, statesExpr) : undefined
  if (initial === undefined || statesObj === undefined || !ts.isObjectLiteralExpression(statesObj)) return undefined
  const id = (idExpr !== undefined ? strLit(ts, idExpr) : undefined) ?? fallbackId

  const nodes: StateNode[] = []
  const transitions: Transition[] = []
  const errorStates: string[] = []
  const stateIds = new Set<string>()

  const visitStates = (container: TsObj, parentId: string | undefined): void => {
    for (const prop of container.properties) {
      if (!ts.isPropertyAssignment(prop)) continue
      const key = propNameText(ts, prop.name)
      if (key === undefined) continue
      const fullId = parentId !== undefined ? `${parentId}.${key}` : key
      stateIds.add(fullId)
      const cfg = unwrapExpr(ts, prop.initializer)
      if (!ts.isObjectLiteralExpression(cfg)) {
        nodes.push({ id: fullId, kind: "atomic", ...(parentId !== undefined ? { parent: parentId } : {}) })
        continue
      }
      const typeVal = objProp(ts, cfg, "type")
      const typeLit = typeVal !== undefined ? strLit(ts, typeVal) : undefined
      const childInit = objProp(ts, cfg, "initial")
      const childInitLit = childInit !== undefined ? strLit(ts, childInit) : undefined
      const childStates = objProp(ts, cfg, "states")
      const childObj = childStates !== undefined ? unwrapExpr(ts, childStates) : undefined
      const hasChildren = childObj !== undefined && ts.isObjectLiteralExpression(childObj)
      const isError = ERROR_STATE_RE.test(key)
      if (isError) errorStates.push(fullId)
      nodes.push({
        id: fullId,
        kind: typeLit === "parallel" ? "parallel" : hasChildren ? "compound" : "atomic",
        ...(parentId !== undefined ? { parent: parentId } : {}),
        ...(childInitLit !== undefined ? { initialChild: `${fullId}.${childInitLit}` } : {}),
        ...(typeLit === "final" ? { isTerminal: true } : {}),
      })
      const onExpr = objProp(ts, cfg, "on")
      const onObj = onExpr !== undefined ? unwrapExpr(ts, onExpr) : undefined
      if (onObj !== undefined && ts.isObjectLiteralExpression(onObj)) {
        for (const evProp of onObj.properties) {
          if (!ts.isPropertyAssignment(evProp)) continue
          const evName = propNameText(ts, evProp.name)
          const parsed = evName !== undefined ? parseXstateTarget(ts, evProp.initializer) : {}
          if (evName === undefined || parsed.target === undefined) continue
          const to =
            parsed.target.startsWith(".") && parentId !== undefined
              ? `${parentId}${parsed.target}`
              : parentId !== undefined && !parsed.target.includes(".")
                ? `${parentId}.${parsed.target}`
                : parsed.target
          transitions.push({
            id: `${id}_${transitions.length}`,
            from: fullId,
            to,
            event: evName,
            kind: isError ? "recovery" : "normal",
            ...(parsed.guard !== undefined ? { guard: parsed.guard } : {}),
          })
        }
      }
      if (hasChildren && childObj !== undefined && ts.isObjectLiteralExpression(childObj)) visitStates(childObj, fullId)
    }
  }

  visitStates(statesObj, undefined)
  if (nodes.length === 0) return undefined
  const finalNodes: StateNode[] = errorStates.length > 0 ? nodes.map((n) => (n.id === initial ? { ...n, isRecoveryTarget: true } : n)) : nodes
  const validTransitions = transitions.map((tx) => {
    if (stateIds.has(tx.to)) return tx
    const stripped = tx.to.slice(tx.to.lastIndexOf(".") + 1)
    return stateIds.has(stripped) ? { ...tx, to: stripped } : tx
  })
  return { id, initial, nodes: finalNodes, transitions: validTransitions, ...(errorStates.length > 0 ? { errorStates } : {}) }
}

/** Extract `Statechart` models from `useReducer`, XState `createMachine`, and `init`/`update` definitions. */
export const extractReducers = async (options: ExtractReducersOptions): Promise<readonly ExtractedStatechart[]> => {
  const ts = await loadTs(options.ts)
  if (ts === undefined) return []
  const sf =
    options.sourceFile ??
    (options.source !== undefined
      ? ts.createSourceFile(options.filePath, options.source, ts.ScriptTarget.Latest, true, options.filePath.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS)
      : undefined)
  if (sf === undefined) return []

  const fnDefs = new Map<string, TsFnLike>()
  const initDefs = new Map<string, TsExpression>()
  const indexDecls = (node: TsNode): void => {
    if (ts.isFunctionDeclaration(node) && node.name !== undefined) fnDefs.set(node.name.text, node)
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer !== undefined) {
      const init = unwrapExpr(ts, node.initializer)
      if (isFnLike(ts, init)) fnDefs.set(node.name.text, init)
      initDefs.set(node.name.text, init)
    }
    ts.forEachChild(node, indexDecls)
  }
  indexDecls(sf)

  const results: ExtractedStatechart[] = []
  const seen = new Set<string>()
  const tryExtract = (name: string, fn: TsFnLike, initExpr: TsExpression | undefined, source: ExtractedStatechart["source"], line: number): void => {
    const disc = initExpr !== undefined ? detectDiscriminant(ts, initExpr) : {}
    const raw = extractReducerTransitions(ts, fn, disc.key)
    const initial = disc.initial ?? raw[0]?.from ?? raw[0]?.to
    if (initial === undefined || raw.length === 0) return
    const chart = buildChartFromRaw(name, initial, raw)
    const key = `${source}:${name}:${line}`
    if (chart === undefined || seen.has(key)) return
    seen.add(key)
    results.push({ source, name, file: options.filePath, line, chart })
  }

  const visit = (node: TsNode): void => {
    if (ts.isCallExpression(node)) {
      const callee = unwrapExpr(ts, node.expression)
      const name = ts.isIdentifier(callee) ? callee.text : ts.isPropertyAccessExpression(callee) ? callee.name.text : undefined
      if (name === "useReducer" && node.arguments.length >= 2) {
        const reducerArg = unwrapExpr(ts, node.arguments[0]!)
        const initArg = unwrapExpr(ts, node.arguments[1]!)
        const fn = isFnLike(ts, reducerArg) ? reducerArg : ts.isIdentifier(reducerArg) ? fnDefs.get(reducerArg.text) : undefined
        const initExpr = ts.isIdentifier(initArg) ? (initDefs.get(initArg.text) ?? initArg) : initArg
        if (fn !== undefined) tryExtract(ts.isIdentifier(reducerArg) ? reducerArg.text : "useReducer", fn, initExpr, "useReducer", lineOf(sf, node.getStart(sf)))
      } else if ((name === "createMachine" || name === "Machine") && node.arguments.length >= 1) {
        const arg = unwrapExpr(ts, node.arguments[0]!)
        if (ts.isObjectLiteralExpression(arg)) {
          const parentName = ts.isVariableDeclaration(node.parent) && ts.isIdentifier(node.parent.name) ? node.parent.name.text : "machine"
          const chart = extractXstateMachine(ts, arg, parentName)
          if (chart !== undefined) results.push({ source: "xstate", name: chart.id, file: options.filePath, line: lineOf(sf, node.getStart(sf)), chart })
        }
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)

  const updateFn = fnDefs.get("update")
  if (updateFn !== undefined && results.every((r) => r.name !== "update")) {
    let initExpr: TsExpression | undefined = initDefs.get("init")
    const initFn = fnDefs.get("init")
    if (initFn !== undefined && initFn.body !== undefined) {
      if (!ts.isBlock(initFn.body)) initExpr = initFn.body
      else {
        const ret = initFn.body.statements.find((s) => ts.isReturnStatement(s) && s.expression !== undefined)
        if (ret !== undefined && ts.isReturnStatement(ret)) initExpr = ret.expression
      }
    }
    tryExtract("update", updateFn, initExpr, "update", lineOf(sf, updateFn.getStart(sf)))
  }

  return results
}
