// lemmascript-exempt(io-adapter): AST lowerer extracting P11 React component models, hooks, refs, sync stores, and JSX trees.
import {
  collectIdentifiers,
  collectPatternNames,
  extractDeltaStep,
  getLine,
  isRefAccess,
  lowerEffectBody,
  parseDepsIntent,
  type TsFnBody,
  type TsModule,
  type TsNode,
  type TsParam,
  type TsSourceFile,
} from "./lower-effects"
import { getCalleeText, isConditionalAncestor, isIdempotentLatestRefSync, isRefLazyInitWrite, KNOWN_BUILTIN_HOOKS, loadTs, normalizeHookName } from "./lower-helpers"
import type { EffectHookInfo, HookSummary, JsxElementInfo, LoweredReactComponent, LoweredReactModule, ReactEffectKind, SetterCallInfo, SyncStoreInfo } from "./types"

interface HelperMeta {
  readonly name: string
  readonly params: readonly string[]
  readonly callsHooks: readonly string[]
  readonly mutatesRefParams: readonly string[]
}

const DIRECT_HOOK_RE = /^use[A-Z][A-Za-z0-9_]*$/

const isFnDef = (ts: TsModule, n: TsNode): n is import("typescript").ArrowFunction | import("typescript").FunctionExpression | import("typescript").FunctionDeclaration =>
  ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)

const isShadowingFn = (ts: TsModule, n: TsNode, stateName: string): boolean => {
  if (!isFnDef(ts, n)) return false
  const inner = new Set<string>()
  for (const p of n.parameters) collectPatternNames(ts, p.name, inner)
  return inner.has(stateName)
}

const isPropAccessName = (ts: TsModule, n: TsNode, p: TsNode): boolean => ts.isPropertyAccessExpression(p) && p.name === n
const isObjKeyName = (ts: TsModule, n: TsNode, p: TsNode): boolean => (ts.isPropertyAssignment(p) || ts.isMethodDeclaration(p)) && p.name === n
const isMemberOrKeyIdent = (ts: TsModule, n: TsNode): boolean => n.parent !== undefined && (isPropAccessName(ts, n, n.parent) || isObjKeyName(ts, n, n.parent))

const isFreeStateIdent = (ts: TsModule, n: TsNode, stateName: string): boolean => ts.isIdentifier(n) && n.text === stateName && !isMemberOrKeyIdent(ts, n)

const argReferencesState = (ts: TsModule, root: TsNode | undefined, stateName: string): boolean => {
  if (root === undefined) return false
  let found = false
  const visit = (n: TsNode): void => {
    if (found || isShadowingFn(ts, n, stateName)) return
    if (isFreeStateIdent(ts, n, stateName)) found = true
    else ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}

const collectLoopBindingNames = (ts: TsModule, init: import("typescript").ForInitializer | undefined, out: Set<string>): void => {
  if (init === undefined || !ts.isVariableDeclarationList(init)) return
  for (const d of init.declarations) collectPatternNames(ts, d.name, out)
}

const analyzeHelpers = (ts: TsModule, sf: TsSourceFile): ReadonlyMap<string, HelperMeta> => {
  const helpers = new Map<string, HelperMeta>()
  const inspect = (name: string, params: readonly TsParam[], body: TsFnBody): void => {
    const paramNames = params.map((p) => (ts.isIdentifier(p.name) ? p.name.text : p.name.getText(sf)))
    const paramSet = new Set(paramNames)
    const callsHooks: string[] = []
    const mutatesRefParams: string[] = []
    const visit = (n: TsNode): void => {
      if (ts.isCallExpression(n)) {
        const callee = normalizeHookName(getCalleeText(ts, sf, n.expression))
        if (DIRECT_HOOK_RE.test(callee)) callsHooks.push(callee)
      }
      if (
        paramSet.size > 0 &&
        ts.isBinaryExpression(n) &&
        n.operatorToken.kind === ts.SyntaxKind.EqualsToken &&
        ts.isPropertyAccessExpression(n.left) &&
        n.left.name.text === "current"
      ) {
        const root = ts.isIdentifier(n.left.expression) ? n.left.expression.text : n.left.expression.getText(sf)
        if (paramSet.has(root)) mutatesRefParams.push(root)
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

const isAnyJsxNode = (ts: TsModule, n: TsNode): boolean => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)

const hasJsxNode = (ts: TsModule, node: TsNode): boolean => {
  let found = false
  const visit = (n: TsNode): void => {
    if (found) return
    if (isAnyJsxNode(ts, n)) found = true
    else ts.forEachChild(n, visit)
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
  const tag = ts.isIdentifier(openNode.tagName) ? openNode.tagName.text : openNode.tagName.getText(sf)
  const isProvider = tag.endsWith(".Provider")
  const contextName = isProvider ? tag.slice(0, -".Provider".length) : undefined
  let hasKey = false
  let keyIsIndex = false
  let keyExprText: string | undefined
  for (const attr of openNode.attributes.properties) {
    if (ts.isJsxAttribute(attr) && ts.isIdentifier(attr.name) && attr.name.text === "key") {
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
  sourceLines: () => readonly string[],
  name: string,
  line: number,
  params: readonly TsParam[],
  body: TsFnBody,
  helpers: ReadonlyMap<string, HelperMeta>,
  hookSummaries: Readonly<Record<string, HookSummary>>
): LoweredReactComponent => {
  const props: string[] = []
  const refVars = new Set<string>()
  for (const p of params) {
    if (ts.isObjectBindingPattern(p.name)) {
      const tTxt = p.type !== undefined ? p.type.getText(sf) : ""
      for (const el of p.name.elements) {
        const pn = ts.isIdentifier(el.name) ? el.name.text : el.name.getText(sf)
        props.push(pn)
        if (new RegExp(`\\b${pn}\\??\\s*:\\s*(?:(?:React\\.)?(?:Mutable)?RefObject<|\\{\\s*current\\s*:)`).test(tTxt)) refVars.add(pn)
      }
    } else props.push(ts.isIdentifier(p.name) ? p.name.text : p.name.getText(sf))
  }
  const stateVars = new Map<string, string>()
  const setterToState = new Map<string, string>()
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

  const bindingText = (el: import("typescript").ArrayBindingElement | undefined): string | undefined => {
    if (el === undefined) return undefined
    if (ts.isBindingElement(el) && ts.isIdentifier(el.name) && el.initializer === undefined && el.dotDotDotToken === undefined) return el.name.text
    return el.getText(sf)
  }

  const pass1 = (n: TsNode): void => {
    if (ts.isVariableDeclaration(n) && n.initializer !== undefined && ts.isCallExpression(n.initializer)) {
      const callee = normalizeHookName(getCalleeText(ts, sf, n.initializer.expression))
      if ((callee === "useState" || callee === "useReducer") && ts.isArrayBindingPattern(n.name)) {
        const st = bindingText(n.name.elements[0])
        const setter = bindingText(n.name.elements[1])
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
  const blockIds = new WeakMap<TsNode, number>()
  let nextBlockId = 1
  const getBlockKey = (n: TsNode): string => {
    let cur: TsNode | undefined = n.parent
    while (cur !== undefined) {
      if (ts.isBlock(cur) || ts.isIfStatement(cur) || ts.isArrowFunction(cur) || ts.isFunctionExpression(cur)) {
        const isBranch = ts.isIfStatement(cur)
        const target = isBranch ? n : cur
        let id = blockIds.get(target)
        if (id === undefined) {
          id = nextBlockId
          nextBlockId += 1
          blockIds.set(target, id)
        }
        return `blk-${id}`
      }
      cur = cur.parent
    }
    return "blk-0"
  }

  const isInLoopOrAsync = (n: TsNode): boolean => {
    let cur: TsNode | undefined = n.parent
    while (cur !== undefined && cur !== body) {
      if (ts.isForStatement(cur) || ts.isForOfStatement(cur) || ts.isForInStatement(cur) || ts.isWhileStatement(cur) || ts.isDoStatement(cur)) return true
      if (ts.isCallExpression(cur) && ts.isPropertyAccessExpression(cur.expression)) {
        const m = cur.expression.name.text
        if (m === "then" || m === "catch" || m === "finally" || m === "forEach" || m === "map") return true
      }
      if (
        ts.isCallExpression(cur) &&
        ts.isIdentifier(cur.expression) &&
        (cur.expression.text === "setTimeout" || cur.expression.text === "setInterval" || cur.expression.text === "queueMicrotask")
      ) {
        return true
      }
      if ((ts.isArrowFunction(cur) || ts.isFunctionExpression(cur) || ts.isFunctionDeclaration(cur)) && cur.modifiers?.some((mod) => mod.kind === ts.SyntaxKind.AsyncKeyword)) {
        return true
      }
      cur = cur.parent
    }
    return false
  }

  const pass2 = (n: TsNode, parentJsxIdx: number, insideMap: boolean, inNestedFn: boolean, shadowed: ReadonlySet<string>): void => {
    if (n !== body && (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n))) {
      const nextShadow = new Set(shadowed)
      for (const p of n.parameters) collectPatternNames(ts, p.name, nextShadow)
      ts.forEachChild(n, (c) => pass2(c, parentJsxIdx, insideMap, true, nextShadow))
      return
    }
    if (ts.isCatchClause(n) && n.variableDeclaration !== undefined) {
      const nextShadow = new Set(shadowed)
      collectPatternNames(ts, n.variableDeclaration.name, nextShadow)
      pass2(n.block, parentJsxIdx, insideMap, inNestedFn, nextShadow)
      return
    }
    if (ts.isForOfStatement(n) || ts.isForInStatement(n) || ts.isForStatement(n)) {
      const nextShadow = new Set(shadowed)
      collectLoopBindingNames(ts, n.initializer, nextShadow)
      ts.forEachChild(n, (c) => pass2(c, parentJsxIdx, insideMap, inNestedFn, nextShadow))
      return
    }
    if (n !== body && ts.isBlock(n)) {
      let nextShadow: Set<string> | undefined
      for (const stmt of n.statements) {
        if (ts.isVariableStatement(stmt)) {
          nextShadow ??= new Set(shadowed)
          for (const d of stmt.declarationList.declarations) {
            if (d.initializer !== undefined) pass2(d.initializer, parentJsxIdx, insideMap, inNestedFn, nextShadow)
            collectPatternNames(ts, d.name, nextShadow)
          }
        } else {
          pass2(stmt, parentJsxIdx, insideMap, inNestedFn, nextShadow ?? shadowed)
        }
      }
      return
    }
    if (ts.isJsxElement(n)) {
      const idx = pushJsxNode(ts, sf, n.openingElement, parentJsxIdx, insideMap, jsxElements)
      pass2(n.openingElement.attributes, idx, false, inNestedFn, shadowed)
      for (const ch of n.children) {
        if (!hasDynamicChildren && ts.isJsxExpression(ch) && ch.expression !== undefined && /\bchildren\b/.test(ch.expression.getText(sf))) hasDynamicChildren = true
        pass2(ch, idx, false, inNestedFn, shadowed)
      }
      return
    }
    if (ts.isJsxSelfClosingElement(n)) {
      const idx = pushJsxNode(ts, sf, n, parentJsxIdx, insideMap, jsxElements)
      pass2(n.attributes, idx, false, inNestedFn, shadowed)
      return
    }
    if (ts.isCallExpression(n)) {
      const callee = normalizeHookName(getCalleeText(ts, sf, n.expression))
      const callLine = getLine(sf, n)
      if (DIRECT_HOOK_RE.test(callee)) {
        hookCalls.push({ name: callee, line: callLine, conditional: isConditionalAncestor(ts, n, body) })
        const summary = hookSummaries[callee]
        if (summary !== undefined) {
          for (const ef of summary.effects) effectsUsed.add(ef)
        } else if (!KNOWN_BUILTIN_HOOKS.has(callee) && !helpers.has(callee)) {
          opaqueHooks.push({ name: callee, line: callLine })
        }
        if (callee === "useEffect" || callee === "useLayoutEffect") {
          effects.push(lowerEffectBody(ts, sf, sourceLines(), n, effects.length, callee, setterToState, reactiveVars, effectsUsed, refVars))
          return
        }
        if ((callee === "useMemo" || callee === "useCallback") && n.arguments[0] !== undefined) {
          const depsArg = n.arguments[1]
          const hasDeps = depsArg !== undefined && ts.isArrayLiteralExpression(depsArg)
          const deps = hasDeps ? depsArg.elements.map((el) => el.getText(sf).trim()) : []
          const intent = parseDepsIntent(sourceLines(), callLine)
          const used = new Set<string>()
          collectIdentifiers(ts, n.arguments[0], used)
          memoHooks.push({
            name: callee,
            line: callLine,
            hasDeps,
            deps,
            depsIntentIgnore: intent.ignore,
            capturedReactiveVars: [...used].filter((v) => !isRefAccess(v, refVars) && (reactiveVars.has(v) || reactiveVars.has(v.split(".")[0]!))),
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
        if (!inNestedFn && refVars.size > 0 && helper.mutatesRefParams.length > 0) {
          for (let i = 0; i < n.arguments.length; i += 1) {
            const arg = n.arguments[i]
            const argName = arg !== undefined && ts.isIdentifier(arg) ? arg.text : arg?.getText(sf)
            const pName = helper.params[i]
            if (argName !== undefined && pName !== undefined && refVars.has(argName) && helper.mutatesRefParams.includes(pName)) {
              refMutationsInRender.push({ refName: argName, line: callLine, viaHelper: callee })
            }
          }
        }
      }
      const stateName = !shadowed.has(callee) ? setterToState.get(callee) : undefined
      if (stateName !== undefined) {
        const arg0 = n.arguments[0]
        const argText = arg0 !== undefined ? arg0.getText(sf) : ""
        const isFunctional = arg0 !== undefined && (ts.isArrowFunction(arg0) || ts.isFunctionExpression(arg0))
        const isShadowedState = shadowed.has(stateName)
        const readsStateDirectly = !isFunctional && !isShadowedState && argReferencesState(ts, arg0, stateName)
        const deltaStep = readsStateDirectly ? extractDeltaStep(argText, stateName) : undefined
        setterCalls.push({
          setter: callee,
          stateName,
          line: callLine,
          isFunctional,
          argText,
          readsStateDirectly,
          blockKey: getBlockKey(n),
          ...(deltaStep !== undefined ? { deltaStep } : {}),
          guardedByCancel: false,
          inLoopOrAsync: isInLoopOrAsync(n),
        })
      }
      if (ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "map") {
        pass2(n.expression, parentJsxIdx, false, inNestedFn, shadowed)
        for (const arg of n.arguments) pass2(arg, parentJsxIdx, true, inNestedFn, shadowed)
        return
      }
      if (callee === "React.lazy" || callee === "lazy") hasLazyChild = true
    }
    if (insideMap && ts.isObjectLiteralExpression(n)) {
      ts.forEachChild(n, (c) => pass2(c, parentJsxIdx, false, inNestedFn, shadowed))
      return
    }
    if (
      refVars.size > 0 &&
      !inNestedFn &&
      ts.isBinaryExpression(n) &&
      (n.operatorToken.kind === ts.SyntaxKind.EqualsToken || n.operatorToken.kind === ts.SyntaxKind.PlusEqualsToken || n.operatorToken.kind === ts.SyntaxKind.MinusEqualsToken) &&
      ts.isPropertyAccessExpression(n.left) &&
      n.left.name.text === "current"
    ) {
      const refName = ts.isIdentifier(n.left.expression) ? n.left.expression.text : n.left.expression.getText(sf)
      if (refVars.has(refName) && !isRefLazyInitWrite(ts, n, refName, body) && !isIdempotentLatestRefSync(ts, n, refName)) {
        refMutationsInRender.push({ refName, line: getLine(sf, n) })
      }
    }
    ts.forEachChild(n, (c) => pass2(c, parentJsxIdx, insideMap, inNestedFn, shadowed))
  }
  pass2(body, -1, false, false, new Set())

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
  let cachedLines: readonly string[] | undefined
  const getSourceLines = (): readonly string[] => (cachedLines ??= source.split(/\r?\n/))
  const helpers = analyzeHelpers(ts, sf)
  const components: LoweredReactComponent[] = []
  const unwrapComponentFn = (expr: import("typescript").Expression): import("typescript").ArrowFunction | import("typescript").FunctionExpression | undefined => {
    if (ts.isParenthesizedExpression(expr) || ts.isAsExpression(expr) || ts.isSatisfiesExpression(expr)) return unwrapComponentFn(expr.expression)
    if (ts.isArrowFunction(expr) || ts.isFunctionExpression(expr)) return expr
    if (ts.isCallExpression(expr) && expr.arguments[0] !== undefined) {
      const callee = getCalleeText(ts, sf, expr.expression)
      if (callee === "memo" || callee === "React.memo" || callee === "forwardRef" || callee === "React.forwardRef") {
        return unwrapComponentFn(expr.arguments[0])
      }
    }
    return undefined
  }
  const maybeAdd = (name: string, node: TsNode, params: readonly TsParam[], body: TsFnBody, allowLower = false): void => {
    if (!allowLower && !/^[A-Z]/.test(name) && !hasJsxNode(ts, body)) return
    components.push(lowerComponent(ts, sf, getSourceLines, name, getLine(sf, node), params, body, helpers, hookSummaries))
  }
  for (const stmt of sf.statements) {
    if (ts.isFunctionDeclaration(stmt) && stmt.body) {
      const isDefault = stmt.modifiers?.some((m) => m.kind === ts.SyntaxKind.DefaultKeyword) === true
      maybeAdd(stmt.name?.text ?? "DefaultExport", stmt, stmt.parameters, stmt.body, isDefault && hasJsxNode(ts, stmt.body))
    } else if (ts.isExportAssignment(stmt)) {
      const fn = unwrapComponentFn(stmt.expression)
      if (fn !== undefined && hasJsxNode(ts, fn.body)) {
        maybeAdd(ts.isFunctionExpression(fn) && fn.name ? fn.name.text : "DefaultExport", stmt, fn.parameters, fn.body, true)
      }
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (ts.isIdentifier(decl.name) && decl.initializer) {
          const fn = unwrapComponentFn(decl.initializer)
          if (fn !== undefined) maybeAdd(decl.name.text, decl, fn.parameters, fn.body)
        }
      }
    }
  }
  return { fileName, components, unsupported: [] }
}
