// lemmascript-exempt(io-adapter): AST lowerer extracting P11 React component models, hooks, refs, sync stores, and JSX trees.
import {
  collectIdentifiers,
  extractDeltaStep,
  getLine,
  lowerEffectBody,
  parseDepsIntent,
  type TsFnBody,
  type TsModule,
  type TsNode,
  type TsParam,
  type TsSourceFile,
} from "./lower-effects"
import type { EffectHookInfo, HookSummary, JsxElementInfo, LoweredReactComponent, LoweredReactModule, ReactEffectKind, SetterCallInfo, SyncStoreInfo } from "./types"

const KNOWN_BUILTIN_HOOKS = new Set([
  "useState",
  "useReducer",
  "useEffect",
  "useLayoutEffect",
  "useRef",
  "useMemo",
  "useCallback",
  "useContext",
  "useSyncExternalStore",
  "useId",
  "useTransition",
  "useDeferredValue",
  "useImperativeHandle",
  "useDebugValue",
])

let cachedTs: TsModule | null | undefined

const loadTs = async (): Promise<TsModule | undefined> => {
  if (cachedTs !== undefined) return cachedTs ?? undefined
  try {
    const mod = await import("typescript")
    const resolved = (mod as { readonly default?: TsModule }).default ?? mod
    cachedTs = resolved
    return resolved
  } catch {
    cachedTs = null
    return undefined
  }
}

const normalizeHookName = (raw: string): string => (raw.startsWith("React.use") ? raw.slice("React.".length) : raw)

const isConditionalAncestor = (ts: TsModule, node: TsNode, boundary: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  let seenReturn = false
  while (cur !== undefined && cur !== boundary) {
    if (
      ts.isIfStatement(cur) ||
      ts.isConditionalExpression(cur) ||
      ts.isForStatement(cur) ||
      ts.isForOfStatement(cur) ||
      ts.isForInStatement(cur) ||
      ts.isWhileStatement(cur) ||
      ts.isDoStatement(cur) ||
      ts.isSwitchStatement(cur)
    )
      return true
    if (ts.isBinaryExpression(cur) && (cur.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || cur.operatorToken.kind === ts.SyntaxKind.BarBarToken)) return true
    if (ts.isBlock(cur)) {
      const idx = cur.statements.findIndex((s) => s === node || (node.getStart() >= s.getStart() && node.getEnd() <= s.getEnd()))
      for (let i = 0; i < idx; i += 1) {
        const stmt = cur.statements[i]
        if (stmt !== undefined && ts.isIfStatement(stmt) && stmt.thenStatement.getText().includes("return")) seenReturn = true
      }
    }
    if (seenReturn) return true
    cur = cur.parent
  }
  return false
}

interface HelperMeta {
  readonly name: string
  readonly params: readonly string[]
  readonly callsHooks: readonly string[]
  readonly mutatesRefParams: readonly string[]
}

const analyzeHelpers = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, HelperMeta> => {
  const helpers = new Map<string, HelperMeta>()
  const inspect = (name: string, params: readonly TsParam[], body: TsFnBody): void => {
    const paramNames = params.map((p) => p.name.getText(sf))
    const callsHooks: string[] = []
    const mutatesRefParams: string[] = []
    const visit = (n: TsNode): void => {
      if (ts.isCallExpression(n)) {
        const rawCallee = ts.isIdentifier(n.expression) ? n.expression.text : n.expression.getText(sf)
        const callee = normalizeHookName(rawCallee)
        if (/^use[A-Z]/.test(callee)) callsHooks.push(callee)
      }
      if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(n.left) && n.left.name.text === "current") {
        const root = n.left.expression.getText(sf)
        if (paramNames.includes(root)) mutatesRefParams.push(root)
      }
      ts.forEachChild(n, visit)
    }
    visit(body)
    helpers.set(name, { name, params: paramNames, callsHooks, mutatesRefParams })
  }
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) inspect(stmt.name.text, stmt.parameters, stmt.body)
    else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
          inspect(decl.name.text, decl.initializer.parameters, decl.initializer.body)
        }
      }
    }
  }
  return helpers
}

const hasJsxNode = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  return found
}

const pushJsxNode = (
  ts: TsModule,
  sf: TsSourceFile,
  openNode: import("typescript").JsxOpeningElement | import("typescript").JsxSelfClosingElement,
  parentJsxIdx: number,
  insideMap: boolean,
  jsxElements: JsxElementInfo[]
): number => {
  const tag = openNode.tagName.getText(sf)
  const isProvider = tag.endsWith(".Provider")
  const contextName = isProvider ? tag.slice(0, -".Provider".length) : undefined
  let hasKey = false
  let keyIsIndex = false
  let keyExprText: string | undefined
  for (const attr of openNode.attributes.properties) {
    if (ts.isJsxAttribute(attr) && attr.name.getText(sf) === "key") {
      hasKey = true
      keyExprText = attr.initializer?.getText(sf)
      if (keyExprText !== undefined && /\{\s*(index|idx|i)\s*\}/.test(keyExprText)) keyIsIndex = true
    }
  }
  const idx = jsxElements.length
  jsxElements.push({
    tag,
    line: getLine(sf, openNode),
    isProvider,
    ...(contextName !== undefined ? { contextName } : {}),
    hasKey,
    keyIsIndex,
    ...(keyExprText !== undefined ? { keyExprText } : {}),
    insideMap,
    isDynamicChildren: tag === "React.Suspense" || tag === "Suspense",
    isLazy: false,
    parentIndex: parentJsxIdx,
    index: idx,
  })
  return idx
}

const lowerComponent = (
  ts: TsModule,
  sf: TsSourceFile,
  sourceLines: readonly string[],
  name: string,
  line: number,
  params: readonly TsParam[],
  body: TsFnBody,
  helpers: ReadonlyMap<string, HelperMeta>,
  hookSummaries: Readonly<Record<string, HookSummary>>
): LoweredReactComponent => {
  const props: string[] = []
  for (const p of params) {
    if (ts.isObjectBindingPattern(p.name)) {
      for (const el of p.name.elements) props.push(el.name.getText(sf))
    } else props.push(p.name.getText(sf))
  }
  const stateVars = new Map<string, string>()
  const setterToState = new Map<string, string>()
  const refVars = new Set<string>()
  const contextVars: { name: string; contextName: string; line: number }[] = []
  const effectsUsed = new Set<ReactEffectKind>()
  const hookCalls: { name: string; line: number; conditional: boolean; viaHelper?: string }[] = []
  const opaqueHooks: { name: string; line: number }[] = []
  const setterCalls: SetterCallInfo[] = []
  const effects: EffectHookInfo[] = []
  const memoHooks: {
    name: "useMemo" | "useCallback"
    line: number
    hasDeps: boolean
    deps: readonly string[]
    depsIntentIgnore: readonly string[]
    capturedReactiveVars: readonly string[]
  }[] = []
  const refMutationsInRender: { refName: string; line: number; viaHelper?: string }[] = []
  const syncStores: SyncStoreInfo[] = []
  const jsxElements: JsxElementInfo[] = []
  let hasDynamicChildren = false
  let hasLazyChild = false

  const pass1 = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && n.initializer !== undefined && ts.isCallExpression(n.initializer)) {
      const rawCallee = ts.isIdentifier(n.initializer.expression) ? n.initializer.expression.text : n.initializer.expression.getText(sf)
      const callee = normalizeHookName(rawCallee)
      if ((callee === "useState" || callee === "useReducer") && ts.isArrayBindingPattern(n.name)) {
        const st = n.name.elements[0]?.getText(sf)
        const setter = n.name.elements[1]?.getText(sf)
        if (st !== undefined && setter !== undefined) {
          stateVars.set(st, setter)
          setterToState.set(setter, st)
          effectsUsed.add("reactState")
        }
      } else if (callee === "useRef" && ts.isIdentifier(n.name)) {
        refVars.add(n.name.text)
        effectsUsed.add("refSlots")
      } else if (callee === "useContext" && ts.isIdentifier(n.name)) {
        contextVars.push({ name: n.name.text, contextName: n.initializer.arguments[0]?.getText(sf) ?? "UnknownContext", line: getLine(sf, n) })
      }
    }
    ts.forEachChild(n, pass1)
  }
  pass1(body)

  const reactiveVars = new Set<string>([...props, ...stateVars.keys(), ...contextVars.map((c) => c.name)])

  const pass2 = (n: TsNode, parentJsxIdx: number, insideMap: boolean, inNestedFn: boolean): void => {
    if (n !== body && (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n))) {
      ts.forEachChild(n, (c) => pass2(c, parentJsxIdx, insideMap, true))
      return
    }
    if (ts.isJsxElement(n)) {
      const idx = pushJsxNode(ts, sf, n.openingElement, parentJsxIdx, insideMap, jsxElements)
      for (const ch of n.children) {
        if (ts.isJsxExpression(ch) && ch.expression !== undefined && /\bchildren\b/.test(ch.expression.getText(sf))) hasDynamicChildren = true
        pass2(ch, idx, insideMap, inNestedFn)
      }
      return
    }
    if (ts.isJsxSelfClosingElement(n)) {
      pushJsxNode(ts, sf, n, parentJsxIdx, insideMap, jsxElements)
      return
    }
    if (ts.isCallExpression(n)) {
      const rawCallee = ts.isIdentifier(n.expression) ? n.expression.text : n.expression.getText(sf)
      const callee = normalizeHookName(rawCallee)
      const callLine = getLine(sf, n)
      if (/^use[A-Z]/.test(callee)) {
        hookCalls.push({ name: callee, line: callLine, conditional: isConditionalAncestor(ts, n, body) })
        const summary = hookSummaries[callee]
        if (summary !== undefined) {
          for (const ef of summary.effects) effectsUsed.add(ef)
        } else if (!KNOWN_BUILTIN_HOOKS.has(callee) && !helpers.has(callee)) {
          opaqueHooks.push({ name: callee, line: callLine })
        }
        if (callee === "useEffect" || callee === "useLayoutEffect") {
          effects.push(lowerEffectBody(ts, sf, sourceLines, n, effects.length, callee, setterToState, reactiveVars, effectsUsed))
          return
        }
        if ((callee === "useMemo" || callee === "useCallback") && n.arguments[0] !== undefined) {
          const depsArg = n.arguments[1]
          const hasDeps = depsArg !== undefined && ts.isArrayLiteralExpression(depsArg)
          const deps = hasDeps ? depsArg.elements.map((el) => el.getText(sf).trim()) : []
          const intent = parseDepsIntent(sourceLines, callLine)
          const used = new Set<string>()
          collectIdentifiers(ts, n.arguments[0], used)
          memoHooks.push({
            name: callee,
            line: callLine,
            hasDeps,
            deps,
            depsIntentIgnore: intent.ignore,
            capturedReactiveVars: [...used].filter((v) => reactiveVars.has(v) || reactiveVars.has(v.split(".")[0]!)),
          })
        }
        if (callee === "useSyncExternalStore" && n.arguments[1] !== undefined) {
          const selectorText = n.arguments[1].getText(sf)
          const allocatesFresh = /=>\s*\(\s*\{|=>\s*\[|return\s*\{|return\s*\[|new\s+(Map|Set|Array|Object)\b/.test(selectorText)
          const usesOpaqueMemo = /useMemo\s*\(\s*[^,]+,\s*\[[^\]]*\.\.\./.test(selectorText) || /memoize|createSelector/.test(selectorText)
          syncStores.push({ line: callLine, selectorExpr: selectorText, allocatesFresh, usesOpaqueMemo })
        }
      }
      const helper = helpers.get(callee)
      if (helper !== undefined) {
        if (helper.callsHooks.length > 0 && isConditionalAncestor(ts, n, body)) {
          hookCalls.push({ name: helper.callsHooks[0] ?? callee, line: callLine, conditional: true, viaHelper: callee })
        }
        if (!inNestedFn && helper.mutatesRefParams.length > 0) {
          for (let i = 0; i < n.arguments.length; i += 1) {
            const argName = n.arguments[i]?.getText(sf)
            const pName = helper.params[i]
            if (argName !== undefined && pName !== undefined && refVars.has(argName) && helper.mutatesRefParams.includes(pName)) {
              refMutationsInRender.push({ refName: argName, line: callLine, viaHelper: callee })
            }
          }
        }
      }
      const stateName = setterToState.get(callee)
      if (stateName !== undefined) {
        const arg0 = n.arguments[0]
        const argText = arg0 !== undefined ? arg0.getText(sf) : ""
        const isFunctional = arg0 !== undefined && (ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0))
        const blockKey = n.parent && n.parent.parent ? `blk-${getLine(sf, n.parent.parent)}` : "blk-0"
        const deltaStep = extractDeltaStep(argText, stateName)
        setterCalls.push({
          setter: callee,
          stateName,
          line: callLine,
          isFunctional,
          argText,
          readsStateDirectly: !isFunctional && new RegExp(`\\b${stateName}\\b`).test(argText),
          blockKey,
          ...(deltaStep !== undefined ? { deltaStep } : {}),
          guardedByCancel: false,
        })
      }
      if (ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "map") {
        ts.forEachChild(n, (c) => pass2(c, parentJsxIdx, true, inNestedFn))
        return
      }
      if (callee === "React.lazy" || callee === "lazy") hasLazyChild = true
    }
    if (!inNestedFn && ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isPropertyAccessExpression(n.left) && n.left.name.text === "current") {
      const refName = n.left.expression.getText(sf)
      if (refVars.has(refName)) refMutationsInRender.push({ refName, line: getLine(sf, n) })
    }
    ts.forEachChild(n, (c) => pass2(c, parentJsxIdx, insideMap, inNestedFn))
  }
  pass2(body, -1, false, false)

  return {
    name,
    line,
    props,
    stateVars,
    setterToState,
    refVars,
    contextVars,
    effectsUsed,
    hookCalls,
    opaqueHooks,
    setterCalls,
    effects,
    memoHooks,
    refMutationsInRender,
    syncStores,
    jsxElements,
    hasDynamicChildren,
    hasLazyChild,
  }
}

/** Lower a TSX module into P11 React component models using dynamic `typescript` AST parsing. */
export const lowerReactModule = async (
  source: string,
  fileName = "component.tsx",
  hookSummaries: Readonly<Record<string, HookSummary>> = {},
  sourceFile?: TsSourceFile
): Promise<LoweredReactModule> => {
  const ts = await loadTs()
  if (ts === undefined) return { fileName, components: [], unsupported: ["TypeScript compiler package is not installed"] }
  const sf = sourceFile ?? ts.createSourceFile(fileName, source, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TSX)
  const sourceLines = source.split(/\r?\n/)
  const helpers = analyzeHelpers(ts, sf)
  const components: LoweredReactComponent[] = []
  const maybeAdd = (name: string, node: TsNode, params: readonly TsParam[], body: TsFnBody): void => {
    if (!/^[A-Z]/.test(name) && !hasJsxNode(ts, body)) return
    components.push(lowerComponent(ts, sf, sourceLines, name, getLine(sf, node), params, body, helpers, hookSummaries))
  }
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) maybeAdd(stmt.name.text, stmt, stmt.parameters, stmt.body)
    else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer && (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer))) {
          maybeAdd(decl.name.text, decl, decl.initializer.parameters, decl.initializer.body)
        }
      }
    }
  }
  return { fileName, components, unsupported: [] }
}
