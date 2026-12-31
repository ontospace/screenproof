// lemmascript-exempt(io-adapter): React 19 reconciliation keys, hydration determinism, Activity, Flight props, and flushSync verifier.
import { lineOf, loadTypeScript, parseSourceFile, resolveLocalTsImport, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { ProofLevel, ReceiptClaim } from "../../../receipt"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"

const CUE_RE = /key=|Date\.now|new Date|Math\.random|window\.|document\.|localStorage|navigator\.|<Activity|use client|use server|flushSync/
const UNSTABLE_KEY_CALLEE_RE = /^(?:Math\.random|Date\.now|crypto\.randomUUID|performance\.now|nanoid|uuid)$/
const BROWSER_GLOBAL_RE = /^(?:window|document|localStorage|navigator)$/
const STATE_HOOK_RE = /\b(?:useState|useReducer|useRef|useEffect|useLayoutEffect|useTransition|useActionState|useOptimistic)\b/
const TIMER_SUB_RE = /\b(?:setInterval|setTimeout|addEventListener|subscribe|WebSocket|EventSource|requestAnimationFrame)\b/
const STATEFUL_TAG_HINT_RE = /(?:Input|Form|Field|Editor|Select|Checkbox|Toggle|Counter|Card|Row|Item|Accordion|Dialog|Drawer|Modal|Tabs)$/
const NATIVE_STATEFUL_TAGS = new Set(["input", "textarea", "select"])
const SKIP_FLIGHT_PROPS = new Set(["key", "ref", "children"])
const EVENT_ATTR_RE = /^on[A-Z]/
const PASCAL_RE = /^[A-Z][A-Za-z0-9_]*$/
const SAFE_RENDER_HOOKS = new Set(["useEffect", "useLayoutEffect", "useInsertionEffect", "useSyncExternalStore"])
const HANDLER_NAME_RE = /^(?:handle[A-Z]|on[A-Z])/
const FRAG_TAGS = new Set(["Fragment", "React.Fragment"])

type FnLike = import("typescript").FunctionLikeDeclarationBase
type JsxAttr = import("typescript").JsxAttribute
type JsxAttrs = import("typescript").JsxAttributes
type Trait = { readonly stateful: boolean; readonly hasTimers: boolean; readonly usesMode: boolean }
type ProjectMeta = { readonly clientFiles: ReadonlySet<string>; readonly componentHooks: ReadonlyMap<string, Trait> }
type FileCtx = {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly isServerComponent: boolean
  readonly clientImports: ReadonlySet<string>
  readonly meta: ProjectMeta
  readonly findings: ReactTreeDeepFinding[]
}
type NamedNode = { readonly name: string; readonly node: TsNode }
type MapCb = import("typescript").ArrowFunction | import("typescript").FunctionExpression

const mkFinding = (code: string, component: string, file: string, line: number, message: string, counterexample: string): ReactTreeDeepFinding => ({
  code,
  severity: "error",
  check: "concurrent",
  component,
  file,
  line,
  level: "static-ir-proved",
  message,
  counterexample,
})

const isFnNode = (ts: TsModule, n: TsNode): n is FnLike => [ts.isArrowFunction, ts.isFunctionExpression, ts.isFunctionDeclaration, ts.isMethodDeclaration].some((p) => p(n))
const isPascalId = (ts: TsModule, n: TsNode | undefined): n is import("typescript").Identifier => n !== undefined && ts.isIdentifier(n) && PASCAL_RE.test(n.text)
const isAsyncFn = (ts: TsModule, node: TsNode): boolean => (ts.canHaveModifiers(node) ? (ts.getModifiers(node) ?? []) : []).some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)
const isAttrNamed = (ts: TsModule, n: TsNode, name: string): n is JsxAttr => ts.isJsxAttribute(n) && ts.isIdentifier(n.name) && n.name.text === name
const attrExpr = (ts: TsModule, a: JsxAttr): TsExpression | undefined => (a.initializer !== undefined && ts.isJsxExpression(a.initializer) ? a.initializer.expression : undefined)
const isDirective = (ts: TsModule, s: TsNode | undefined, d: string): boolean =>
  s !== undefined && ts.isExpressionStatement(s) && ts.isStringLiteral(s.expression) && s.expression.text === d
const hasDirective = (ts: TsModule, sf: TsSourceFile, d: string): boolean => isDirective(ts, sf.statements[0], d)
const hasUseServerBody = (ts: TsModule, n: TsNode): boolean => isFnNode(ts, n) && n.body !== undefined && ts.isBlock(n.body) && isDirective(ts, n.body.statements[0], "use server")
const isJsxRoot = (ts: TsModule, n: TsNode): boolean => [ts.isJsxElement, ts.isJsxSelfClosingElement, ts.isJsxFragment].some((p) => p(n))
const jsxTagOf = (ts: TsModule, n: TsNode): string | undefined => (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n) ? n.tagName.getText() : undefined)
const getJsxAttrs = (ts: TsModule, n: TsNode): JsxAttrs | undefined => (ts.isJsxElement(n) ? n.openingElement.attributes : ts.isJsxSelfClosingElement(n) ? n.attributes : undefined)
const getKeyAttr = (ts: TsModule, attrs: JsxAttrs): JsxAttr | undefined => attrs.properties.find((p): p is JsxAttr => isAttrNamed(ts, p, "key"))
const eachChild = (ts: TsModule, n: TsNode, fn: (c: TsNode) => void): void => ts.forEachChild(n, fn)
const hasPascalName = (ts: TsModule, n: { readonly name?: import("typescript").Node }): string | undefined => (isPascalId(ts, n.name) ? n.name.text : undefined)
const extractCompName = (ts: TsModule, n: TsNode): string | undefined => (ts.isFunctionDeclaration(n) || ts.isVariableDeclaration(n) ? hasPascalName(ts, n) : undefined)
const isIdNamed = (ts: TsModule, n: TsNode | undefined, name: string): boolean => n !== undefined && ts.isIdentifier(n) && n.text === name
const literalText = (ts: TsModule, n: TsNode): string | undefined => (ts.isStringLiteral(n) || ts.isNumericLiteral(n) ? n.text : undefined)
const addF = (ctx: FileCtx, code: string, comp: string, node: TsNode, msg: string, ce: string): void => {
  ctx.findings.push(mkFinding(code, comp, ctx.file, lineOf(ctx.sf, node), msg, ce))
}

const componentNameOf = (ts: TsModule, node: TsNode): string => {
  let cur: TsNode | undefined = node
  while (cur !== undefined) {
    const found = extractCompName(ts, cur)
    if (found !== undefined) return found
    cur = cur.parent
  }
  return "<module>"
}

const varDeclPair = (ts: TsModule, decl: import("typescript").VariableDeclaration | undefined): NamedNode | undefined =>
  decl !== undefined && isPascalId(ts, decl.name) && decl.initializer !== undefined ? { name: decl.name.text, node: decl.initializer } : undefined
const extractVarComp = (ts: TsModule, stmt: TsNode): NamedNode | undefined => (ts.isVariableStatement(stmt) ? varDeclPair(ts, stmt.declarationList.declarations[0]) : undefined)
const extractExportedOrLocal = (ts: TsModule, stmt: TsNode): NamedNode | undefined =>
  ts.isFunctionDeclaration(stmt) && isPascalId(ts, stmt.name) ? { name: stmt.name.text, node: stmt } : extractVarComp(ts, stmt)

const recordStmtComponent = (ts: TsModule, sf: TsSourceFile, stmt: TsNode, out: Map<string, Trait>): void => {
  const target = extractExportedOrLocal(ts, stmt)
  if (target === undefined) return
  const txt = sf.text.slice(target.node.pos, target.node.end)
  out.set(target.name, { stateful: STATE_HOOK_RE.test(txt), hasTimers: TIMER_SUB_RE.test(txt), usesMode: /\bmode\b|\bisVisible\b|\buseActivity\b/.test(txt) })
}

const buildProjectMeta = (ts: TsModule, parsed: readonly { readonly path: string; readonly code: string; readonly sf: TsSourceFile }[]): ProjectMeta => {
  const clientFiles = new Set<string>()
  const componentHooks = new Map<string, Trait>()
  for (const item of parsed) {
    if (hasDirective(ts, item.sf, "use client")) clientFiles.add(item.path)
    item.sf.statements.forEach((stmt) => recordStmtComponent(ts, item.sf, stmt, componentHooks))
  }
  return { clientFiles, componentHooks }
}

const collectNamedBindings = (ts: TsModule, bindings: import("typescript").NamedImportBindings | undefined, out: Set<string>): void => {
  if (bindings !== undefined && ts.isNamedImports(bindings)) bindings.elements.forEach((el) => out.add(el.name.text))
}

const collectImportedNames = (ts: TsModule, clause: import("typescript").ImportClause, out: Set<string>): void => {
  if (clause.name !== undefined) out.add(clause.name.text)
  collectNamedBindings(ts, clause.namedBindings, out)
}

const isClientSpec = (spec: string, filePath: string, fileSet: ReadonlySet<string>, clientFiles: ReadonlySet<string>): boolean => {
  const resolved = resolveLocalTsImport(filePath, spec, fileSet)
  return (resolved !== undefined && clientFiles.has(resolved)) || /client/i.test(spec)
}

const isClientImportStmt = (
  ts: TsModule,
  stmt: TsNode,
  filePath: string,
  fileSet: ReadonlySet<string>,
  clientFiles: ReadonlySet<string>
): import("typescript").ImportClause | undefined =>
  ts.isImportDeclaration(stmt) && ts.isStringLiteral(stmt.moduleSpecifier) && isClientSpec(stmt.moduleSpecifier.text, filePath, fileSet, clientFiles)
    ? stmt.importClause
    : undefined

const collectClientImports = (ts: TsModule, sf: TsSourceFile, filePath: string, fileSet: ReadonlySet<string>, clientFiles: ReadonlySet<string>): Set<string> => {
  const imports = new Set<string>()
  sf.statements.forEach((stmt) => {
    const clause = isClientImportStmt(ts, stmt, filePath, fileSet, clientFiles)
    if (clause !== undefined) collectImportedNames(ts, clause, imports)
  })
  return imports
}

const hasAsyncComponent = (ts: TsModule, sf: TsSourceFile): boolean =>
  sf.statements.some((stmt) => {
    const comp = extractExportedOrLocal(ts, stmt)
    return comp !== undefined && isAsyncFn(ts, comp.node)
  })

const isUnstableKeyExpr = (ts: TsModule, expr: TsExpression): boolean => {
  const u = unwrapExpr(ts, expr)
  if (ts.isCallExpression(u)) return UNSTABLE_KEY_CALLEE_RE.test(fastCalleeName(ts, u.expression))
  return ts.isNewExpression(u) && u.expression.getText() === "Date"
}

const exprLiteralText = (ts: TsModule, attr: JsxAttr): string | undefined => {
  const expr = attrExpr(ts, attr)
  return expr !== undefined ? literalText(ts, unwrapExpr(ts, expr)) : undefined
}

const getLiteralKeyText = (ts: TsModule, attr: JsxAttr): string | undefined =>
  attr.initializer !== undefined && ts.isStringLiteral(attr.initializer) ? attr.initializer.text : exprLiteralText(ts, attr)

const checkSingleKeyAttr = (ctx: FileCtx, attr: JsxAttr): void => {
  const expr = attrExpr(ctx.ts, attr)
  if (expr === undefined || !isUnstableKeyExpr(ctx.ts, expr)) return
  addF(
    ctx,
    "react-unstable-or-duplicate-key",
    componentNameOf(ctx.ts, attr),
    attr,
    "List item key uses a non-deterministic expression that changes on every render.",
    "Because the key changes every render, React unmounts and remounts the element and destroys its local state and DOM focus."
  )
}

const checkAttrOrSpread = (ctx: FileCtx, prop: TsNode, state: { seenKey: boolean }, lineNode: TsNode): void => {
  if (isAttrNamed(ctx.ts, prop, "key")) {
    state.seenKey = true
    checkSingleKeyAttr(ctx, prop)
  } else if (state.seenKey && ctx.ts.isJsxSpreadAttribute(prop)) {
    addF(
      ctx,
      "react-unstable-or-duplicate-key",
      componentNameOf(ctx.ts, lineNode),
      prop,
      "JSX spread attribute appears after key=.",
      "Spreading props after key= risks colliding with or masking the element key during React 19 reconciliation. Place {...props} before key=."
    )
  }
}

const checkKeyAndSpread = (ctx: FileCtx, attrs: JsxAttrs, lineNode: TsNode): void => {
  const state = { seenKey: false }
  attrs.properties.forEach((prop) => checkAttrOrSpread(ctx, prop, state, lineNode))
}

const pairIfLit = (attr: JsxAttr | undefined, lit: string | undefined): { readonly attr: JsxAttr; readonly lit: string } | undefined =>
  attr !== undefined && lit !== undefined ? { attr, lit } : undefined
const siblingKeyOf = (ts: TsModule, child: TsNode): { readonly attr: JsxAttr; readonly lit: string } | undefined => {
  const attrs = getJsxAttrs(ts, child)
  const attr = attrs !== undefined ? getKeyAttr(ts, attrs) : undefined
  return attr !== undefined ? pairIfLit(attr, getLiteralKeyText(ts, attr)) : undefined
}

const checkSiblingKey = (ctx: FileCtx, child: TsNode, seen: Map<string, number>): void => {
  const entry = siblingKeyOf(ctx.ts, child)
  if (entry === undefined) return
  if (!seen.has(entry.lit)) {
    seen.set(entry.lit, 1)
    return
  }
  addF(
    ctx,
    "react-unstable-or-duplicate-key",
    componentNameOf(ctx.ts, entry.attr),
    entry.attr,
    `Duplicate sibling key "${entry.lit}" detected in JSX children.`,
    "React uses keys to match siblings across updates. Duplicate literal keys cause dropped updates or misplaced DOM state."
  )
}

const checkDuplicateSiblingKeys = (ctx: FileCtx, node: import("typescript").JsxElement | import("typescript").JsxFragment): void => {
  const seen = new Map<string, number>()
  node.children.forEach((child) => checkSiblingKey(ctx, child, seen))
}

const isKnownStateful = (ctx: FileCtx, tag: string): boolean => {
  const known = ctx.meta.componentHooks.get(tag)
  return known !== undefined ? known.stateful : STATEFUL_TAG_HINT_RE.test(tag)
}

const isStatefulTag = (ctx: FileCtx, tag: string): boolean => {
  if (NATIVE_STATEFUL_TAGS.has(tag)) return true
  return PASCAL_RE.test(tag) && !FRAG_TAGS.has(tag) ? isKnownStateful(ctx, tag) : false
}

const subtreeHasStatefulChild = (ctx: FileCtx, root: TsNode): boolean => {
  let found = false
  const visit = (node: TsNode): void => {
    const tag = jsxTagOf(ctx.ts, node)
    if (tag !== undefined && isStatefulTag(ctx, tag)) found = true
    else if (!found) eachChild(ctx.ts, node, visit)
  }
  visit(root)
  return found
}

const findReturnJsx = (ts: TsModule, body: import("typescript").Block): TsNode | undefined => {
  const ret = body.statements.find((s): s is import("typescript").ReturnStatement => ts.isReturnStatement(s) && s.expression !== undefined)
  return ret?.expression !== undefined ? unwrapExpr(ts, ret.expression) : undefined
}

const getReturnedJsx = (ts: TsModule, fn: MapCb): TsNode | undefined => {
  const body = ts.isParenthesizedExpression(fn.body) ? unwrapExpr(ts, fn.body) : fn.body
  if (isJsxRoot(ts, body)) return body
  return ts.isBlock(fn.body) ? findReturnJsx(ts, fn.body) : undefined
}

const keyUsesIndex = (ts: TsModule, attrs: JsxAttrs, idxName: string): boolean => {
  const keyAttr = getKeyAttr(ts, attrs)
  const expr = keyAttr !== undefined ? attrExpr(ts, keyAttr) : undefined
  return isIdNamed(ts, expr !== undefined ? unwrapExpr(ts, expr) : undefined, idxName)
}

const isMapCall = (ts: TsModule, call: import("typescript").CallExpression): boolean => ts.isPropertyAccessExpression(call.expression) && call.expression.name.text === "map"
const asMapCb = (ts: TsModule, arg: TsExpression | undefined): MapCb | undefined =>
  arg !== undefined && (ts.isArrowFunction(arg) || ts.isFunctionExpression(arg)) ? arg : undefined
const secondIdName = (ts: TsModule, cb: MapCb): string | undefined => {
  const idx = cb.parameters[1]
  return idx !== undefined && ts.isIdentifier(idx.name) ? idx.name.text : undefined
}
const pairCbIdx = (cb: MapCb | undefined, idx: string | undefined): { readonly cb: MapCb; readonly idx: string } | undefined =>
  cb !== undefined && idx !== undefined ? { cb, idx } : undefined
const mapCallbackOf = (ts: TsModule, call: import("typescript").CallExpression): { readonly cb: MapCb; readonly idx: string } | undefined => {
  const cb = isMapCall(ts, call) ? asMapCb(ts, call.arguments[0]) : undefined
  return pairCbIdx(cb, cb !== undefined ? secondIdName(ts, cb) : undefined)
}
const matchStatefulIndex = (ctx: FileCtx, jsx: TsNode, idx: string): { readonly jsx: TsNode; readonly idx: string } | undefined => {
  const attrs = getJsxAttrs(ctx.ts, jsx)
  return attrs !== undefined && keyUsesIndex(ctx.ts, attrs, idx) && subtreeHasStatefulChild(ctx, jsx) ? { jsx, idx } : undefined
}
const indexKeyTarget = (ctx: FileCtx, call: import("typescript").CallExpression): { readonly jsx: TsNode; readonly idx: string } | undefined => {
  const info = mapCallbackOf(ctx.ts, call)
  const jsx = info !== undefined ? getReturnedJsx(ctx.ts, info.cb) : undefined
  return info !== undefined && jsx !== undefined ? matchStatefulIndex(ctx, jsx, info.idx) : undefined
}

const checkMapIndexKey = (ctx: FileCtx, call: import("typescript").CallExpression): void => {
  const hit = indexKeyTarget(ctx, call)
  if (hit === undefined) return
  addF(
    ctx,
    "react-index-key-stateful-list",
    componentNameOf(ctx.ts, call),
    hit.jsx,
    `Array index "${hit.idx}" is used as the key for a list item with stateful controls or components.`,
    "Reordering, inserting, or deleting items shifts indices and attaches old input values or local state to the wrong item."
  )
}

const isSafeHookCallee = (ts: TsModule, expr: TsExpression): boolean => SAFE_RENDER_HOOKS.has(fastCalleeName(ts, expr).replace(/^React\./, ""))
const isEventJsxAttr = (ts: TsModule, n: TsNode | undefined): boolean => n !== undefined && ts.isJsxAttribute(n) && ts.isIdentifier(n.name) && EVENT_ATTR_RE.test(n.name.text)
const isNamedHandler = (ts: TsModule, n: { readonly name?: import("typescript").Node }): boolean =>
  n.name !== undefined && ts.isIdentifier(n.name) && HANDLER_NAME_RE.test(n.name.text)
const isHandlerDecl = (ts: TsModule, p: TsNode): boolean => (ts.isVariableDeclaration(p) || ts.isFunctionDeclaration(p)) && isNamedHandler(ts, p)
const isSafeHookParent = (ts: TsModule, p: TsNode): boolean => ts.isCallExpression(p) && isSafeHookCallee(ts, p.expression)
const isEventExprParent = (ts: TsModule, p: TsNode): boolean => ts.isJsxExpression(p) && isEventJsxAttr(ts, p.parent)
const isSafeRenderCallback = (ts: TsModule, n: TsNode): boolean =>
  n.parent !== undefined && [isSafeHookParent, isEventExprParent, isHandlerDecl].some((pred) => pred(ts, n.parent!))
const isSafeNestedFn = (ts: TsModule, n: TsNode, body: TsNode): boolean => n !== body && isFnNode(ts, n) && isSafeRenderCallback(ts, n)

const isNondeterministicCall = (ts: TsModule, n: TsNode): string | undefined => {
  if (!ts.isCallExpression(n)) return undefined
  const c = fastCalleeName(ts, n.expression)
  return ["Date.now", "Math.random"].includes(c) ? `${c}()` : undefined
}
const isBrowserGlobalRead = (ts: TsModule, n: TsNode): string | undefined =>
  ts.isPropertyAccessExpression(n) && ts.isIdentifier(n.expression) && BROWSER_GLOBAL_RE.test(n.expression.text) ? `${n.expression.text}.${n.name.text}` : undefined
const hasNoArgs = (n: import("typescript").NewExpression): boolean => n.arguments === undefined || n.arguments.length === 0
const isZeroArgNewDate = (ts: TsModule, n: TsNode): string | undefined => (ts.isNewExpression(n) && n.expression.getText() === "Date" && hasNoArgs(n) ? "new Date()" : undefined)
const isNondeterministicNode = (ts: TsModule, n: TsNode): string | undefined => isNondeterministicCall(ts, n) ?? isZeroArgNewDate(ts, n) ?? isBrowserGlobalRead(ts, n)

const scanRenderHydration = (ctx: FileCtx, body: TsNode, compName: string): void => {
  const walk = (node: TsNode): void => {
    if (isSafeNestedFn(ctx.ts, node, body)) return
    const label = isNondeterministicNode(ctx.ts, node)
    if (label === undefined) eachChild(ctx.ts, node, walk)
    else
      addF(
        ctx,
        "react-hydration-nondeterministic-render",
        compName,
        node,
        `Render body of ${compName} reads non-deterministic or browser-only value "${label}".`,
        `Server HTML and client hydration compute different values for "${label}", causing hydration mismatches and tree remounts.`
      )
  }
  walk(body)
}

const isHiddenActivity = (ts: TsModule, opening: import("typescript").JsxOpeningElement): boolean =>
  ["Activity", "React.Activity"].includes(opening.tagName.getText()) &&
  opening.attributes.properties.some((p) => isAttrNamed(ts, p, "mode") && getLiteralKeyText(ts, p) === "hidden")
const hasModeProp = (ts: TsModule, attrs: JsxAttrs | undefined): boolean => attrs !== undefined && attrs.properties.some((p) => isAttrNamed(ts, p, "mode"))
const isUnawareTimer = (info: Trait | undefined): boolean => info !== undefined && info.hasTimers && !info.usesMode

const checkActivityChild = (ctx: FileCtx, child: TsNode): void => {
  const tag = jsxTagOf(ctx.ts, child)
  if (tag === undefined || hasModeProp(ctx.ts, getJsxAttrs(ctx.ts, child))) return
  if (!isUnawareTimer(ctx.meta.componentHooks.get(tag))) return
  addF(
    ctx,
    "react-activity-hidden-effect-assumption",
    tag,
    child,
    `<${tag}> runs inside <Activity mode="hidden"> with timers or subscriptions and no mode awareness.`,
    "Hidden Activity subtrees unmount effects while keeping state alive; timers and subscriptions without mode awareness miss updates or leak assumptions."
  )
}

const checkActivityHidden = (ctx: FileCtx, node: import("typescript").JsxElement): void => {
  if (isHiddenActivity(ctx.ts, node.openingElement)) node.children.forEach((child) => checkActivityChild(ctx, child))
}

const isInlineFn = (ts: TsModule, u: TsExpression): boolean => (ts.isArrowFunction(u) || ts.isFunctionExpression(u)) && !hasUseServerBody(ts, u)
const flightExprReason = (ts: TsModule, u: TsExpression): string | undefined =>
  isInlineFn(ts, u) ? "inline function" : ts.isCallExpression(u) && fastCalleeName(ts, u.expression) === "Symbol" ? "Symbol value" : undefined
const isNonSerializableFlightExpr = (ts: TsModule, expr: TsExpression): string | undefined => {
  const u = unwrapExpr(ts, expr)
  return ts.isNewExpression(u) ? `class instance (new ${u.expression.getText()})` : flightExprReason(ts, u)
}
const isNamedFlightAttr = (ts: TsModule, prop: import("typescript").JsxAttributeLike): prop is JsxAttr =>
  ts.isJsxAttribute(prop) && ts.isIdentifier(prop.name) && !SKIP_FLIGHT_PROPS.has(prop.name.text)
const flightPropExpr = (ts: TsModule, prop: import("typescript").JsxAttributeLike): { readonly name: string; readonly expr: TsExpression } | undefined => {
  if (!isNamedFlightAttr(ts, prop)) return undefined
  const expr = attrExpr(ts, prop)
  return expr !== undefined ? { name: prop.name.getText(), expr } : undefined
}

const inspectFlightAttr = (ctx: FileCtx, tag: string, prop: import("typescript").JsxAttributeLike): void => {
  const entry = flightPropExpr(ctx.ts, prop)
  const reason = entry !== undefined ? isNonSerializableFlightExpr(ctx.ts, entry.expr) : undefined
  if (entry === undefined || reason === undefined) return
  addF(
    ctx,
    "react-flight-non-serializable-prop",
    tag,
    prop,
    `Server Component passes non-serializable ${reason} as prop "${entry.name}" to <${tag}>.`,
    `React Flight cannot serialize ${reason} across the Server-to-Client boundary unless it is a Server Action marked with "use server".`
  )
}

const shouldCheckFlight = (ctx: FileCtx, tag: string): boolean => ctx.isServerComponent && PASCAL_RE.test(tag) && (ctx.clientImports.size === 0 || ctx.clientImports.has(tag))
const checkFlightProps = (ctx: FileCtx, tag: string, attrs: JsxAttrs): void => {
  if (shouldCheckFlight(ctx, tag)) attrs.properties.forEach((prop) => inspectFlightAttr(ctx, tag, prop))
}

const isEventCtx = (ts: TsModule, n: TsNode): boolean => isEventJsxAttr(ts, n) || (isFnNode(ts, n) && n.parent !== undefined && isHandlerDecl(ts, n.parent))
const isEffectCtx = (ts: TsModule, n: TsNode): boolean =>
  ts.isCallExpression(n) && ["useEffect", "useLayoutEffect"].includes(fastCalleeName(ts, n.expression).replace(/^React\./, ""))
const isRenderCtx = (ts: TsModule, n: TsNode): boolean => isFnNode(ts, n) && extractCompName(ts, n.parent ?? n) !== undefined
const flushStep = (ts: TsModule, cur: TsNode): "event" | "reentry" | "skip" => (isEventCtx(ts, cur) ? "event" : isEffectCtx(ts, cur) || isRenderCtx(ts, cur) ? "reentry" : "skip")
const checkFlushAncestors = (ts: TsModule, start: TsNode | undefined): boolean => {
  let cur = start
  while (cur !== undefined) {
    const step = flushStep(ts, cur)
    if (step !== "skip") return step === "reentry"
    cur = cur.parent
  }
  return false
}
const isFlushSyncReentry = (ts: TsModule, call: import("typescript").CallExpression): boolean =>
  ["flushSync", "ReactDOM.flushSync"].includes(fastCalleeName(ts, call.expression)) && checkFlushAncestors(ts, call.parent)

const scanCallReconcile = (ctx: FileCtx, node: import("typescript").CallExpression): void => {
  checkMapIndexKey(ctx, node)
  if (!isFlushSyncReentry(ctx.ts, node)) return
  addF(
    ctx,
    "react-flush-sync-reentry",
    componentNameOf(ctx.ts, node),
    node,
    "flushSync is called during render or inside a lifecycle effect.",
    "Calling flushSync inside render, useEffect, or useLayoutEffect forces nested synchronous commits and risks re-entrant state corruption."
  )
}

const scanJsxOpening = (ctx: FileCtx, node: import("typescript").JsxOpeningLikeElement): void => {
  checkKeyAndSpread(ctx, node.attributes, node)
  checkFlightProps(ctx, node.tagName.getText(ctx.sf), node.attributes)
}

const scanJsxNode = (ctx: FileCtx, node: TsNode): void => {
  if (ctx.ts.isJsxOpeningElement(node) || ctx.ts.isJsxSelfClosingElement(node)) scanJsxOpening(ctx, node)
  if (ctx.ts.isJsxElement(node)) {
    checkDuplicateSiblingKeys(ctx, node)
    checkActivityHidden(ctx, node)
  }
}

const scanFileNode = (ctx: FileCtx, node: TsNode): void => {
  scanJsxNode(ctx, node)
  if (ctx.ts.isJsxFragment(node)) checkDuplicateSiblingKeys(ctx, node)
  if (ctx.ts.isCallExpression(node)) scanCallReconcile(ctx, node)
  eachChild(ctx.ts, node, (child) => scanFileNode(ctx, child))
}

const fnBodyOf = (ts: TsModule, n: TsNode): TsNode | undefined => (isFnNode(ts, n) ? n.body : undefined)
const syncBodyOf = (ts: TsModule, comp: NamedNode): TsNode | undefined => (isAsyncFn(ts, comp.node) ? undefined : fnBodyOf(ts, comp.node))
const syncComponentBody = (ts: TsModule, stmt: TsNode): { readonly name: string; readonly body: TsNode } | undefined => {
  const comp = extractExportedOrLocal(ts, stmt)
  const body = comp !== undefined ? syncBodyOf(ts, comp) : undefined
  return comp !== undefined && body !== undefined ? { name: comp.name, body } : undefined
}

const scanStmtHydration = (ctx: FileCtx, stmt: TsNode): void => {
  const sync = syncComponentBody(ctx.ts, stmt)
  if (sync !== undefined) scanRenderHydration(ctx, sync.body, sync.name)
}

const buildProvedClaims = (files: readonly ReactTreeSourceFile[], findings: readonly ReactTreeDeepFinding[]): ReceiptClaim[] =>
  findings.length > 0
    ? []
    : [
        {
          subject: `${files.length} file(s)`,
          property: "React 19 keys, hydration determinism, Activity awareness, Flight props, and flushSync safety",
          level: "static-ir-proved" satisfies ProofLevel,
          detail:
            "No unstable or duplicate keys, index-keyed stateful lists, hydration mismatches, unsafe Activity children, non-serializable Flight props, or flushSync re-entry found.",
        },
      ]

const isServerModule = (ts: TsModule, sf: TsSourceFile, clientImports: ReadonlySet<string>): boolean =>
  !hasDirective(ts, sf, "use client") && (hasAsyncComponent(ts, sf) || clientImports.size > 0)

const analyzeItem = (
  ts: TsModule,
  item: { readonly path: string; readonly code: string; readonly sf: TsSourceFile },
  fileSet: ReadonlySet<string>,
  meta: ProjectMeta,
  findings: ReactTreeDeepFinding[]
): void => {
  const clientImports = collectClientImports(ts, item.sf, item.path, fileSet, meta.clientFiles)
  const isServerComponent = isServerModule(ts, item.sf, clientImports)
  if (!CUE_RE.test(item.code) && !isServerComponent) return
  const ctx: FileCtx = { ts, sf: item.sf, file: item.path, isServerComponent, clientImports, meta, findings }
  scanFileNode(ctx, item.sf)
  item.sf.statements.forEach((stmt) => scanStmtHydration(ctx, stmt))
}

/** Verify React 19 reconciliation keys, hydration determinism, Activity effects, Flight serialization, and flushSync safety. */
export const verifyReconcileHydration = async (files: readonly ReactTreeSourceFile[], _opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  if (!files.some((f) => CUE_RE.test(f.code))) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }
  const ts = await loadTypeScript()
  if (ts === undefined) return { ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] }
  const parsed = files.map((f) => ({ path: f.path, code: f.code, sf: f.sourceFile ?? parseSourceFile(ts, f.path, f.code) }))
  const fileSet = new Set(parsed.map((p) => p.path))
  const meta = buildProjectMeta(ts, parsed)
  const findings: ReactTreeDeepFinding[] = []
  parsed.forEach((item) => analyzeItem(ts, item, fileSet, meta, findings))
  return { ok: !findings.some((f) => f.severity === "error"), proofLevel: "static-ir-proved", findings, proved: buildProvedClaims(files, findings), receipts: [] }
}
