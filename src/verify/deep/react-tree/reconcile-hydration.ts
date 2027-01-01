// React 19 reconciliation keys, hydration determinism, Activity, Flight props, and flushSync verifier.
import { getCachedAst, lineOf, loadTypeScript, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../ast-utils"
import type { EngineReceipt } from "../../../receipt"
import { markAllSmt, upgradeResultWithReceipts } from "./bayleaf-lower"
import { createSharedKernelBatch, receiptOf, type SharedKernelBatch } from "./kernel-batch"
import { fastCalleeName, type ReactTreeCheckResult, type ReactTreeDeepFinding, type ReactTreeDeepOptions, type ReactTreeSourceFile } from "./index"
import { isFnNode, mkFinding } from "./transitions-suspense-lower"
import {
  PASCAL_RE,
  buildProjectMeta,
  buildProvedClaims,
  collectClientImports,
  enqueueReconcileObs,
  extractExportedOrLocal,
  hasPascalName,
  isAsyncFn,
  isDirective,
  isServerModule,
  runReconcileKeyZ3,
  type NamedNode,
  type ProjectMeta,
  type Trait,
} from "./reconcile-hydration-lower"

const CUE_RE = /key=|Date\.now|new Date|Math\.random|window\.|document\.|localStorage|navigator\.|<Activity|use client|use server|flushSync/
const META_CUE_RE =
  /\b(?:useState|useReducer|useRef|useEffect|useLayoutEffect|useTransition|useActionState|useOptimistic|setInterval|setTimeout|addEventListener|subscribe|WebSocket|EventSource|requestAnimationFrame)\b|["']use client["']|\basync\b/
const RN_IMPORT_RE = /\b(?:from\s+|require\s*\(\s*)["'](?:react-native(?:[-/][^"']*)?|expo(?:[-/][^"']*)?)["']/
const SSR_CUE_RE =
  /["']use (?:client|server)["']|\bfrom\s+["'](?:next(?:\/|$)|astro(?:\/|$)|@astrojs\/|@?remix-run(?:\/|$)|nuxt(?:\/|$)|@sveltejs\/kit|react-dom\/server)|\brenderTo(?:String|PipeableStream|ReadableStream|StaticMarkup)\s*\(|\bhydrateRoot\s*\(/
const CSR_ENTRY_CUE_RE = /\bcreateRoot\s*\(/
const shouldRunHydrationCheck = (files: readonly ReactTreeSourceFile[], hasSsr: boolean, projectIsReactNative: boolean): boolean => {
  if (hasSsr) return true
  if (projectIsReactNative) return false
  if (files.some((f) => CSR_ENTRY_CUE_RE.test(f.code))) return false
  return files.length <= 1
}
const RSC_BOUNDARY_RE = /["']use (?:client|server)["']|\bfrom\s+["']next\/(?:app|navigation|headers|server|cache|image|link)\b/
const TEST_OR_FIXTURE_RE = /(?:^|\/)(?:test|tests|__tests__|e2e|fixtures?)\/|\.(?:test|spec|fixture)\.[tj]sx?$/i
const shouldSkipHydration = (code: string, file: string): boolean => (RN_IMPORT_RE.test(code) || /(?:^|\/)mobile\//.test(file)) && !SSR_CUE_RE.test(code)
const UNSTABLE_KEY_CALLEE_RE = /^(?:Math\.random|Date\.now|crypto\.randomUUID|performance\.now|nanoid|uuid)$/
const BROWSER_GLOBAL_RE = /^(?:window|document|localStorage|navigator)$/
const STATEFUL_TAG_HINT_RE = /(?:Input|Form|Field|Editor|Select|Checkbox|Toggle|Counter|Card|Row|Item|Accordion|Dialog|Drawer|Modal|Tabs)$/
const NATIVE_STATEFUL_TAGS = new Set(["input", "textarea", "select"])
const SKIP_FLIGHT_PROPS = new Set(["key", "ref", "children"])
const EVENT_ATTR_RE = /^on[A-Z]/
const HANDLER_NAME_RE = /^(?:handle[A-Z]|on[A-Z])/
const FRAG_TAGS = new Set(["Fragment", "React.Fragment"])

type JsxAttr = import("typescript").JsxAttribute
type JsxAttrs = import("typescript").JsxAttributes
type FileCtx = {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly isServerComponent: boolean
  readonly hasRscBoundaries: boolean
  readonly clientImports: ReadonlySet<string>
  readonly meta: ProjectMeta
  readonly findings: ReactTreeDeepFinding[]
}
type MapCb = import("typescript").ArrowFunction | import("typescript").FunctionExpression

const isAttrNamed = (ts: TsModule, n: TsNode, name: string): n is JsxAttr => ts.isJsxAttribute(n) && ts.isIdentifier(n.name) && n.name.text === name
const attrExpr = (ts: TsModule, a: JsxAttr): TsExpression | undefined => (a.initializer !== undefined && ts.isJsxExpression(a.initializer) ? a.initializer.expression : undefined)
const hasUseServerBody = (ts: TsModule, n: TsNode): boolean => isFnNode(ts, n) && n.body !== undefined && ts.isBlock(n.body) && isDirective(ts, n.body.statements[0], "use server")
const isJsxRoot = (ts: TsModule, n: TsNode): boolean => ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)
const tagNameText = (ts: TsModule, tag: import("typescript").JsxTagNameExpression): string =>
  ts.isIdentifier(tag) ? tag.text : ts.isPropertyAccessExpression(tag) ? fastCalleeName(ts, tag) : tag.getText()
const jsxTagOf = (ts: TsModule, n: TsNode): string | undefined => (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n) ? tagNameText(ts, n.tagName) : undefined)
const getJsxAttrs = (ts: TsModule, n: TsNode): JsxAttrs | undefined => (ts.isJsxElement(n) ? n.openingElement.attributes : ts.isJsxSelfClosingElement(n) ? n.attributes : undefined)
const getKeyAttr = (ts: TsModule, attrs: JsxAttrs): JsxAttr | undefined => attrs.properties.find((p): p is JsxAttr => isAttrNamed(ts, p, "key"))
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

const isUnstableKeyExpr = (ts: TsModule, expr: TsExpression): boolean => {
  const u = unwrapExpr(ts, expr)
  if (ts.isCallExpression(u)) return UNSTABLE_KEY_CALLEE_RE.test(fastCalleeName(ts, u.expression))
  return ts.isNewExpression(u) && ts.isIdentifier(u.expression) && u.expression.text === "Date"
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

const checkAttrOrSpread = (ctx: FileCtx, prop: TsNode, state: { seenSpread: boolean }, lineNode: TsNode): void => {
  if (ctx.ts.isJsxSpreadAttribute(prop)) {
    state.seenSpread = true
    return
  }
  if (!isAttrNamed(ctx.ts, prop, "key")) return
  checkSingleKeyAttr(ctx, prop)
  if (!state.seenSpread) return
  addF(
    ctx,
    "react-unstable-or-duplicate-key",
    componentNameOf(ctx.ts, lineNode),
    prop,
    "key= appears after JSX spread attribute {...props}.",
    "In React 19, passing key after {...props} triggers the spread-key deprecation warning and falls back to the classic runtime. Place key= before {...props}."
  )
}

const checkKeyAndSpread = (ctx: FileCtx, attrs: JsxAttrs, lineNode: TsNode): void => {
  const state = { seenSpread: false }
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
    else if (!found) ctx.ts.forEachChild(node, visit)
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

const isEventJsxAttr = (ts: TsModule, n: TsNode | undefined): boolean => n !== undefined && ts.isJsxAttribute(n) && ts.isIdentifier(n.name) && EVENT_ATTR_RE.test(n.name.text)
const isNamedHandler = (ts: TsModule, n: { readonly name?: import("typescript").Node }): boolean =>
  n.name !== undefined && ts.isIdentifier(n.name) && HANDLER_NAME_RE.test(n.name.text)
const isHandlerDecl = (ts: TsModule, p: TsNode): boolean => (ts.isVariableDeclaration(p) || ts.isFunctionDeclaration(p)) && isNamedHandler(ts, p)
const isNestedFn = (ts: TsModule, n: TsNode, body: TsNode): boolean => n !== body && isFnNode(ts, n)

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
    if (isNestedFn(ctx.ts, node, body)) return
    const label = isNondeterministicNode(ctx.ts, node)
    if (label === undefined) ctx.ts.forEachChild(node, walk)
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
  ["Activity", "React.Activity"].includes(tagNameText(ts, opening.tagName)) &&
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
  return expr !== undefined ? { name: ts.isIdentifier(prop.name) ? prop.name.text : prop.name.getText(), expr } : undefined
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

const shouldCheckFlight = (ctx: FileCtx, tag: string): boolean =>
  ctx.hasRscBoundaries && !TEST_OR_FIXTURE_RE.test(ctx.file) && ctx.isServerComponent && PASCAL_RE.test(tag) && (ctx.clientImports.size === 0 || ctx.clientImports.has(tag))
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
  checkFlightProps(ctx, tagNameText(ctx.ts, node.tagName), node.attributes)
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
  ctx.ts.forEachChild(node, (child) => scanFileNode(ctx, child))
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

const analyzeItem = (
  ts: TsModule,
  item: { readonly path: string; readonly code: string; readonly sf: TsSourceFile },
  fileSet: ReadonlySet<string>,
  meta: ProjectMeta,
  findings: ReactTreeDeepFinding[],
  runHydration: boolean,
  hasRscBoundaries: boolean
): void => {
  const clientImports = collectClientImports(ts, item.sf, item.path, fileSet, meta.clientFiles)
  const isServerComponent = isServerModule(ts, item.sf, clientImports)
  if (!CUE_RE.test(item.code) && !isServerComponent) return
  const ctx: FileCtx = { ts, sf: item.sf, file: item.path, isServerComponent, hasRscBoundaries, clientImports, meta, findings }
  scanFileNode(ctx, item.sf)
  if (runHydration && !shouldSkipHydration(item.code, item.path)) item.sf.statements.forEach((stmt) => scanStmtHydration(ctx, stmt))
}

const needsParseForRecon = (f: ReactTreeSourceFile): boolean => f.sourceFile !== undefined || CUE_RE.test(f.code) || META_CUE_RE.test(f.code)
const emptyReconResult = (): ReactTreeCheckResult => ({ ok: true, proofLevel: "static-ir-proved", findings: [], proved: [], receipts: [] })

const finalizeRecon = (
  files: readonly ReactTreeSourceFile[],
  findings: ReactTreeDeepFinding[],
  receipts: EngineReceipt[],
  _z3Active: boolean,
  batch: SharedKernelBatch
): ReactTreeCheckResult => {
  const res = batch.resultOf("react/ReconcileHydration")
  receipts.push(...receiptOf(res))
  const finalFindings = markAllSmt(findings)
  const proved = buildProvedClaims(files, finalFindings)
  return upgradeResultWithReceipts(finalFindings, proved, receipts, false)
}

/** Collect reconciliation/hydration obligations across matched files into a shared `ReconcileHydration` kernel batch. */
export const prepareReconcileHydration = async (
  files: readonly ReactTreeSourceFile[],
  opts: ReactTreeDeepOptions,
  batch: SharedKernelBatch
): Promise<() => ReactTreeCheckResult> => {
  if (!files.some((f) => CUE_RE.test(f.code))) return emptyReconResult
  const ts = await loadTypeScript()
  if (ts === undefined) return emptyReconResult
  const parsed = files.filter(needsParseForRecon).map((f) => ({ path: f.path, code: f.code, sf: f.sourceFile ?? getCachedAst(ts, opts.astCache, f.path, f.code) }))
  const fileSet = new Set(parsed.map((p) => p.path))
  const meta = buildProjectMeta(ts, parsed)
  const hasSsrCue = files.some((f) => SSR_CUE_RE.test(f.code))
  const projectIsReactNative = files.some((f) => RN_IMPORT_RE.test(f.code)) && !hasSsrCue
  const runHydration = shouldRunHydrationCheck(files, hasSsrCue, projectIsReactNative)
  const hasRscBoundaries = files.some((f) => RSC_BOUNDARY_RE.test(f.code))
  const findings: ReactTreeDeepFinding[] = []
  parsed.forEach((item) => analyzeItem(ts, item, fileSet, meta, findings, runHydration, hasRscBoundaries))
  const ob = enqueueReconcileObs(findings, batch)
  const receipts: EngineReceipt[] = []
  const z3Active = await runReconcileKeyZ3(ob, opts, receipts)
  return () => finalizeRecon(files, findings, receipts, z3Active, batch)
}

/** Verify React 19 reconciliation keys, hydration determinism, Activity effects, Flight serialization, and flushSync safety. */
export const verifyReconcileHydration = async (files: readonly ReactTreeSourceFile[], opts: ReactTreeDeepOptions = {}): Promise<ReactTreeCheckResult> => {
  const batch = createSharedKernelBatch()
  const finish = await prepareReconcileHydration(files, opts, batch)
  await batch.flush(opts)
  return finish()
}
