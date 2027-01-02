// Standard Window/Document API sets and safe target/key type helpers for P23 proto-clobber verification.

import { unwrapExpr } from "../ast-utils"
import { DANGEROUS_KEY_SET, SAFE_GLOBALS, type TsModule } from "./guards"
import { isNumericTypeNode, isSafeArrayOrMapType, isSafeContainerElemType } from "./safe-types"

type TsExpr = import("../../lang/ts").Expression
type TsNode = import("../../lang/ts").Node
type TsTypeNode = import("../../lang/ts").TypeNode

export const SAFE_DOCUMENT_PROPS: ReadonlySet<string> = new Set(
  (
    "createElement createElementNS createTextNode createDocumentFragment createComment createRange createEvent " +
    "createTreeWalker createNodeIterator createAttribute getElementById querySelector querySelectorAll " +
    "getElementsByTagName getElementsByTagNameNS getElementsByClassName getElementsByName elementFromPoint " +
    "elementsFromPoint addEventListener removeEventListener dispatchEvent head body documentElement location " +
    "cookie title activeElement scrollingElement fullscreenElement pointerLockElement pictureInPictureElement " +
    "defaultView hidden visibilityState readyState hasFocus referrer URL documentURI domain characterSet charset " +
    "compatMode contentType doctype implementation dir designMode lastModified fonts styleSheets adoptedStyleSheets " +
    "timeline forms images links scripts anchors embeds plugins nodeType nodeName firstChild lastChild childNodes " +
    "children parentNode contains compareDocumentPosition importNode adoptNode getSelection getAnimations " +
    "execCommand exitFullscreen exitPointerLock exitPictureInPicture startViewTransition open close write writeln " +
    "hasStorageAccess requestStorageAccess pictureInPictureEnabled fullscreenEnabled webkitFullscreenElement " +
    "webkitFullscreenEnabled ownerDocument prerendering wasDiscarded"
  ).split(" ")
)

export const SAFE_WINDOW_PROPS: ReadonlySet<string> = new Set([
  ...SAFE_GLOBALS,
  ...(
    "self parent top opener frames frameElement name origin closed length innerWidth innerHeight outerWidth " +
    "outerHeight scrollX scrollY pageXOffset pageYOffset screenX screenY screenLeft screenTop devicePixelRatio " +
    "screen visualViewport scroll scrollTo scrollBy focus blur open close print stop alert confirm prompt " +
    "postMessage matchMedia getComputedStyle getSelection moveTo moveBy resizeTo resizeBy find dispatchEvent " +
    "setImmediate clearImmediate cancelAnimationFrame requestIdleCallback cancelIdleCallback queueMicrotask " +
    "indexedDB caches customElements speechSynthesis CSS Intl isSecureContext crossOriginIsolated atob btoa " +
    "structuredClone reportError createImageBitmap TypeError RangeError SyntaxError Uint8ClampedArray Int8Array " +
    "Uint16Array Int16Array Uint32Array Int32Array Float32Array Float64Array ArrayBuffer SharedArrayBuffer " +
    "DataView Atomics WebAssembly TextEncoder TextDecoder AbortController AbortSignal Headers Request Response " +
    "FormData Blob File FileReader WebSocket EventSource Worker SharedWorker BroadcastChannel MessageChannel " +
    "MessagePort Event CustomEvent EventTarget KeyboardEvent MouseEvent PointerEvent TouchEvent WheelEvent " +
    "FocusEvent InputEvent ClipboardEvent DragEvent AnimationEvent TransitionEvent ErrorEvent " +
    "PromiseRejectionEvent StorageEvent HashChangeEvent PopStateEvent PageTransitionEvent MessageEvent " +
    "HTMLElement Element Node Document DocumentFragment DOMParser XMLSerializer Range Selection MutationObserver " +
    "ResizeObserver IntersectionObserver PerformanceObserver AudioContext webkitAudioContext Image ImageData " +
    "Audio Option XMLHttpRequest ReadableStream WritableStream TransformStream CompressionStream " +
    "DecompressionStream Notification ClipboardItem MediaRecorder RTCPeerConnection PublicKeyCredential encodeURI decodeURI " +
    "undefined NaN Infinity process Buffer Bun"
  ).split(" "),
])

const DOM_EVENT_HANDLER_RE = /^on[a-z]+$/
const DOM_GLOBAL_NAMES = new Set(["window", "document", "globalThis"])

export const GLTF_DOCUMENT_METHODS: ReadonlySet<string> = new Set(
  "createAccessor createBuffer createPrimitive createMesh createMaterial createNode createScene createTexture createSkin createAnimation createCamera createExtension getRoot getLogger transform dispose".split(
    " "
  )
)

const PW_EVAL_METHODS = new Set(["evaluate", "evaluateHandle", "addInitScript", "$eval", "$$eval"])

export const isPlaywrightEvalCallee = (ts: TsModule, expr: TsExpr): boolean => ts.isPropertyAccessExpression(expr) && PW_EVAL_METHODS.has(expr.name.text)

export const hasGltfDocumentImport = (ts: TsModule, sf: import("../../lang/ts").SourceFile): boolean => {
  for (const stmt of sf.statements) {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) continue
    if (!stmt.moduleSpecifier.text.startsWith("@gltf-transform/")) continue
    const nb = stmt.importClause?.namedBindings
    if (nb && ts.isNamedImports(nb) && nb.elements.some((el) => (el.propertyName ?? el.name).text === "Document")) return true
  }
  return false
}

const isNumericLitOrSigned = (ts: TsModule, expr: TsExpr): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (ts.isNumericLiteral(inner)) return true
  return (
    ts.isPrefixUnaryExpression(inner) &&
    (inner.operator === ts.SyntaxKind.MinusToken || inner.operator === ts.SyntaxKind.PlusToken) &&
    ts.isNumericLiteral(unwrapExpr(ts, inner.operand))
  )
}

export const isSafeNumericArrayLiteral = (ts: TsModule, expr: TsExpr): boolean => {
  const inner = unwrapExpr(ts, expr)
  return ts.isArrayLiteralExpression(inner) && inner.elements.length > 0 && inner.elements.every((el) => isNumericLitOrSigned(ts, el))
}

const unwrapArrayElemType = (ts: TsModule, t: TsTypeNode | undefined): TsTypeNode | undefined => {
  if (t === undefined) return undefined
  if (ts.isParenthesizedTypeNode(t)) return unwrapArrayElemType(ts, t.type)
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return unwrapArrayElemType(ts, t.type)
  if (ts.isArrayTypeNode(t)) return t.elementType
  return getArrayRefElemType(ts, t)
}

/** Extract numeric property names from an array of typed/literal objects (e.g. `readonly { side: number }[]`). */
export const extractObjectArrayNumericProps = (ts: TsModule, sf: import("../../lang/ts").SourceFile, t: TsTypeNode | undefined, init: TsExpr | undefined): Set<string> => {
  const out = new Set<string>()
  const elem = unwrapArrayElemType(ts, t)
  if (elem !== undefined && ts.isTypeLiteralNode(elem)) {
    for (const m of elem.members) {
      if (ts.isPropertySignature(m) && isNumericTypeNode(ts, m.type)) out.add(ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf))
    }
    if (out.size > 0) return out
  }
  const inner = init !== undefined ? unwrapExpr(ts, init) : undefined
  if (inner === undefined || !ts.isArrayLiteralExpression(inner) || inner.elements.length === 0) return out
  const first = unwrapExpr(ts, inner.elements[0]!)
  if (!ts.isObjectLiteralExpression(first)) return out
  for (const p of first.properties) {
    if (!ts.isPropertyAssignment(p) || !ts.isIdentifier(p.name)) continue
    const key = p.name.text
    const allNum = inner.elements.every((el) => {
      const obj = unwrapExpr(ts, el)
      if (!ts.isObjectLiteralExpression(obj)) return false
      const found = obj.properties.find((q) => ts.isPropertyAssignment(q) && ts.isIdentifier(q.name) && q.name.text === key)
      return found !== undefined && ts.isPropertyAssignment(found) && isNumericLitOrSigned(ts, found.initializer)
    })
    if (allNum) out.add(key)
  }
  return out
}

/** Extract destructured numeric variable names from `for (const { side } of AXES)`. */
export const getObjectNumericForOfKeys = (
  ts: TsModule,
  stmt: import("../../lang/ts").ForOfStatement,
  objectArrayNumericProps: ReadonlyMap<string, ReadonlySet<string>>
): string[] => {
  const decl = getSingleForOfDecl(ts, stmt)
  if (decl === undefined || !ts.isObjectBindingPattern(decl.name)) return []
  const inner = unwrapExpr(ts, stmt.expression)
  const props = ts.isIdentifier(inner) ? objectArrayNumericProps.get(inner.text) : undefined
  if (props === undefined || props.size === 0) return []
  const out: string[] = []
  for (const el of decl.name.elements) {
    if (!ts.isIdentifier(el.name!)) continue
    const propName = el.propertyName !== undefined && ts.isIdentifier(el.propertyName) ? el.propertyName.text : el.name!.text
    if (props.has(propName)) out.push(el.name!.text)
  }
  return out
}

/** Collect 2D safe-container property names (e.g. `grid: Cell[][]`) from interface/type literal members. */
export const getInterfaceSafeElemProps = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  members: import("../../lang/ts").NodeArray<import("../../lang/ts").TypeElement>,
  safeAliases?: ReadonlySet<string>
): Set<string> => {
  const out = new Set<string>()
  for (const m of members) {
    if (ts.isPropertySignature(m) && isSafeContainerElemType(ts, m.type, safeAliases)) out.add(ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf))
  }
  return out
}

/** Register an inline `TypeLiteralNode` parameter/variable type into safe/numeric property maps and return its synthetic key. */
export const registerInlineTypeLiteral = (
  ts: TsModule,
  sf: import("../../lang/ts").SourceFile,
  rawType: TsTypeNode | undefined,
  safeAliases: ReadonlySet<string>,
  typeSafeProps: Map<string, Set<string>>,
  typeNumericProps: Map<string, Set<string>>,
  typeSafeElemProps: Map<string, Set<string>>
): string | undefined => {
  if (rawType === undefined || !ts.isTypeLiteralNode(rawType)) return undefined
  const key = `__inline_${rawType.pos}`
  const safe = new Set<string>()
  const nums = new Set<string>()
  const elems = new Set<string>()
  for (const m of rawType.members) {
    if (!ts.isPropertySignature(m)) continue
    const name = ts.isIdentifier(m.name) ? m.name.text : m.name.getText(sf)
    if (isSafeArrayOrMapType(ts, m.type, safeAliases)) safe.add(name)
    if (isSafeContainerElemType(ts, m.type, safeAliases)) elems.add(name)
    if (isNumericTypeNode(ts, m.type)) nums.add(name)
  }
  if (safe.size === 0 && nums.size === 0 && elems.size === 0) return undefined
  if (safe.size > 0) typeSafeProps.set(key, safe)
  if (nums.size > 0) typeNumericProps.set(key, nums)
  if (elems.size > 0) typeSafeElemProps.set(key, elems)
  return key
}

export const getNumericForOfKeyVar = (ts: TsModule, stmt: import("../../lang/ts").ForOfStatement, numericArrays: ReadonlySet<string>): string | undefined => {
  const decl = getSingleForOfDecl(ts, stmt)
  if (decl === undefined || !ts.isIdentifier(decl.name)) return undefined
  const inner = unwrapExpr(ts, stmt.expression)
  const isNumArr = isSafeNumericArrayLiteral(ts, inner) || (ts.isIdentifier(inner) && numericArrays.has(inner.text))
  return isNumArr ? decl.name.text : undefined
}

export const getSafeTuplePositions = (ts: TsModule, expr: TsExpr): ReadonlySet<number> => {
  const inner = unwrapExpr(ts, expr)
  const positions = new Set<number>()
  if (!ts.isArrayLiteralExpression(inner) || inner.elements.length === 0) return positions
  const firstTuple = unwrapExpr(ts, inner.elements[0]!)
  if (!ts.isArrayLiteralExpression(firstTuple) || firstTuple.elements.length === 0) return positions
  for (let idx = 0; idx < firstTuple.elements.length; idx += 1) {
    const allSafe = inner.elements.every((el) => {
      const tup = unwrapExpr(ts, el)
      if (!ts.isArrayLiteralExpression(tup) || idx >= tup.elements.length) return false
      const item = unwrapExpr(ts, tup.elements[idx]!)
      return ts.isStringLiteral(item) && !DANGEROUS_KEY_SET.has(item.text)
    })
    if (allSafe) positions.add(idx)
  }
  return positions
}

export const isSafeTupleStringArrayLiteral = (ts: TsModule, expr: TsExpr): boolean => getSafeTuplePositions(ts, expr).size > 0

export const getSafeTupleForOfKeyVars = (ts: TsModule, stmt: import("../../lang/ts").ForOfStatement, safeTupleArrays: ReadonlyMap<string, ReadonlySet<number>>): string[] => {
  const decl = getSingleForOfDecl(ts, stmt)
  if (decl === undefined || !ts.isArrayBindingPattern(decl.name)) return []
  const inner = unwrapExpr(ts, stmt.expression)
  const positions = ts.isIdentifier(inner) ? safeTupleArrays.get(inner.text) : getSafeTuplePositions(ts, inner)
  if (positions === undefined || positions.size === 0) return []
  const out: string[] = []
  for (const idx of positions) {
    const id = getFirstBindingId(ts, decl.name.elements[idx])
    if (id !== undefined) out.push(id)
  }
  return out
}

export const isDomGlobalName = (name: string): boolean => DOM_GLOBAL_NAMES.has(name)

export const isSafeDomGlobalRead = (recv: string, prop: string): boolean => {
  if (recv === "document") return SAFE_DOCUMENT_PROPS.has(prop) || DOM_EVENT_HANDLER_RE.test(prop)
  return SAFE_WINDOW_PROPS.has(prop) || DOM_EVENT_HANDLER_RE.test(prop)
}

export const isSafeConstStringSet = (set: ReadonlySet<string>): boolean => set.size > 0 && !set.has("__proto__") && !set.has("constructor") && !set.has("prototype")

const isProcessBase = (ts: TsModule, expr: TsExpr): boolean => {
  if (ts.isIdentifier(expr)) return expr.text === "process" || expr.text === "Bun"
  return ts.isPropertyAccessExpression(expr) && expr.name.text === "process"
}

export const isEnvMapTarget = (ts: TsModule, rawExpr: TsExpr): boolean => {
  const expr = unwrapExpr(ts, rawExpr)
  if (!ts.isPropertyAccessExpression(expr) || expr.name.text !== "env") return false
  const base = unwrapExpr(ts, expr.expression)
  return isProcessBase(ts, base) || ts.isMetaProperty(base)
}

const isSafeStringLiteralType = (ts: TsModule, t: TsTypeNode): boolean => ts.isLiteralTypeNode(t) && ts.isStringLiteral(t.literal) && !DANGEROUS_KEY_SET.has(t.literal.text)

const getTypeQueryId = (ts: TsModule, t: TsTypeNode): string | undefined => {
  const inner = ts.isParenthesizedTypeNode(t) ? t.type : t
  return ts.isTypeQueryNode(inner) && ts.isIdentifier(inner.exprName) ? inner.exprName.text : undefined
}

const isSafeIndexedConstType = (ts: TsModule, t: TsTypeNode, constSets: ReadonlyMap<string, ReadonlySet<string>>): boolean => {
  if (!ts.isIndexedAccessTypeNode(t)) return false
  const id = getTypeQueryId(ts, t.objectType)
  const set = id !== undefined ? constSets.get(id) : undefined
  return set !== undefined && isSafeConstStringSet(set)
}

const isSafeRefKeyType = (ts: TsModule, t: TsTypeNode, safeKeyTypes: ReadonlySet<string>): boolean =>
  ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && safeKeyTypes.has(t.typeName.text)

const isKeyOfType = (ts: TsModule, t: TsTypeNode): boolean => ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.KeyOfKeyword

const isLeafSafeKeyType = (ts: TsModule, t: TsTypeNode, safeKeyTypes: ReadonlySet<string>, constSets: ReadonlyMap<string, ReadonlySet<string>>): boolean =>
  isKeyOfType(ts, t) || isSafeStringLiteralType(ts, t) || isSafeRefKeyType(ts, t, safeKeyTypes) || isSafeIndexedConstType(ts, t, constSets)

const isSafeUnionType = (ts: TsModule, t: import("../../lang/ts").UnionTypeNode, safeKeyTypes: ReadonlySet<string>, constSets: ReadonlyMap<string, ReadonlySet<string>>): boolean =>
  t.types.length > 0 && t.types.every((m) => isSafeKeyTypeNode(ts, m, safeKeyTypes, constSets))

export const isSafeKeyTypeNode = (ts: TsModule, t: TsTypeNode | undefined, safeKeyTypes: ReadonlySet<string>, constSets: ReadonlyMap<string, ReadonlySet<string>>): boolean => {
  if (t === undefined) return false
  if (ts.isParenthesizedTypeNode(t)) return isSafeKeyTypeNode(ts, t.type, safeKeyTypes, constSets)
  return ts.isUnionTypeNode(t) ? isSafeUnionType(ts, t, safeKeyTypes, constSets) : isLeafSafeKeyType(ts, t, safeKeyTypes, constSets)
}

const unwrapReadonlyType = (ts: TsModule, t: TsTypeNode): TsTypeNode => {
  if (ts.isParenthesizedTypeNode(t)) return unwrapReadonlyType(ts, t.type)
  if (ts.isTypeOperatorNode(t) && t.operator === ts.SyntaxKind.ReadonlyKeyword) return unwrapReadonlyType(ts, t.type)
  return t
}

const getArrayRefElemType = (ts: TsModule, t: TsTypeNode): TsTypeNode | undefined => {
  const id = ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) ? t.typeName.text : undefined
  return id === "Array" || id === "ReadonlyArray" ? (t as import("../../lang/ts").TypeReferenceNode).typeArguments?.[0] : undefined
}

export const isSafeKeyArrayType = (ts: TsModule, t: TsTypeNode | undefined, safeKeyTypes: ReadonlySet<string>, constSets: ReadonlyMap<string, ReadonlySet<string>>): boolean => {
  if (t === undefined) return false
  const inner = unwrapReadonlyType(ts, t)
  const elem = ts.isArrayTypeNode(inner) ? inner.elementType : getArrayRefElemType(ts, inner)
  return isSafeKeyTypeNode(ts, elem, safeKeyTypes, constSets)
}

const isKeyOfTypeParam = (ts: TsModule, tp: import("../../lang/ts").TypeParameterDeclaration): boolean => tp.constraint !== undefined && isKeyOfType(ts, tp.constraint)

export const getTypeParamSafeKeys = (ts: TsModule, fn: import("../../lang/ts").FunctionLikeDeclarationBase): string[] =>
  fn.typeParameters === undefined ? [] : fn.typeParameters.filter((tp) => isKeyOfTypeParam(ts, tp)).map((tp) => tp.name.text)

const isSafeStringArrayLiteral = (ts: TsModule, expr: TsExpr): boolean => {
  const inner = unwrapExpr(ts, expr)
  if (!ts.isArrayLiteralExpression(inner) || inner.elements.length === 0) return false
  return inner.elements.every((el) => ts.isStringLiteral(el) && !DANGEROUS_KEY_SET.has(el.text))
}

const isSafeConstId = (name: string, constSets: ReadonlyMap<string, ReadonlySet<string>>, safeKeyArrays: ReadonlySet<string>): boolean => {
  if (safeKeyArrays.has(name)) return true
  const set = constSets.get(name)
  return set !== undefined && isSafeConstStringSet(set)
}

const isSafeKeyIterableExpr = (
  ts: TsModule,
  expr: TsExpr,
  constSets: ReadonlyMap<string, ReadonlySet<string>>,
  safeKeyArrays: ReadonlySet<string>,
  safeKeyTypes: ReadonlySet<string>
): boolean => {
  if (ts.isAsExpression(expr) && isSafeKeyArrayType(ts, expr.type, safeKeyTypes, constSets)) return true
  const inner = unwrapExpr(ts, expr)
  return ts.isIdentifier(inner) ? isSafeConstId(inner.text, constSets, safeKeyArrays) : isSafeStringArrayLiteral(ts, inner)
}

const getSingleForOfDecl = (ts: TsModule, stmt: import("../../lang/ts").ForOfStatement): import("../../lang/ts").VariableDeclaration | undefined =>
  ts.isVariableDeclarationList(stmt.initializer) ? stmt.initializer.declarations[0] : undefined

export const getSafeForOfKeyVar = (
  ts: TsModule,
  stmt: import("../../lang/ts").ForOfStatement,
  constSets: ReadonlyMap<string, ReadonlySet<string>>,
  safeKeyArrays: ReadonlySet<string>,
  safeKeyTypes: ReadonlySet<string>
): string | undefined => {
  const decl = getSingleForOfDecl(ts, stmt)
  if (decl === undefined || !ts.isIdentifier(decl.name)) return undefined
  return isSafeKeyIterableExpr(ts, stmt.expression, constSets, safeKeyArrays, safeKeyTypes) ? decl.name.text : undefined
}

const isEntriesCall = (ts: TsModule, expr: TsExpr): boolean =>
  ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression) && expr.expression.name.text === "entries"

const getFirstBindingId = (ts: TsModule, first: import("../../lang/ts").ArrayBindingElement | undefined): string | undefined =>
  first !== undefined && ts.isBindingElement(first) && ts.isIdentifier(first.name!) ? first.name!.text : undefined

const getFirstTupleBindingId = (ts: TsModule, name: import("../../lang/ts").BindingName): string | undefined =>
  ts.isArrayBindingPattern(name) ? getFirstBindingId(ts, name.elements[0]) : undefined

export const getEntriesIndexVar = (ts: TsModule, stmt: import("../../lang/ts").ForOfStatement): string | undefined => {
  if (!isEntriesCall(ts, stmt.expression)) return undefined
  const decl = getSingleForOfDecl(ts, stmt)
  return decl !== undefined ? getFirstTupleBindingId(ts, decl.name) : undefined
}

const ARRAY_ITER_METHODS = new Set(["forEach", "map", "filter", "some", "every", "find", "flatMap", "findIndex"])
const ARRAY_REDUCE_METHODS = new Set(["reduce", "reduceRight"])

const isFirstArgOfCall = (ts: TsModule, fn: TsNode): import("../../lang/ts").CallExpression | undefined => {
  const p = fn.parent
  return p !== undefined && ts.isCallExpression(p) && p.arguments[0] === fn ? p : undefined
}

const getEnclosingArrayIterCall = (ts: TsModule, fn: TsNode): { method: string; recv: TsExpr } | undefined => {
  const call = isFirstArgOfCall(ts, fn)
  return call !== undefined && ts.isPropertyAccessExpression(call.expression) ? { method: call.expression.name.text, recv: call.expression.expression } : undefined
}

const getIterIndexPos = (method: string): number => (ARRAY_ITER_METHODS.has(method) ? 1 : ARRAY_REDUCE_METHODS.has(method) ? 2 : -1)

const getParamIdAt = (ts: TsModule, fn: import("../../lang/ts").FunctionLikeDeclarationBase, idx: number): string | undefined => {
  const param = idx >= 0 ? fn.parameters[idx] : undefined
  return param !== undefined && ts.isIdentifier(param.name) ? param.name.text : undefined
}

export const getArrayIterIndexParam = (ts: TsModule, fn: import("../../lang/ts").FunctionLikeDeclarationBase): string | undefined => {
  const call = getEnclosingArrayIterCall(ts, fn)
  return call !== undefined ? getParamIdAt(ts, fn, getIterIndexPos(call.method)) : undefined
}

const isSafeIterCall = (
  ts: TsModule,
  call: { method: string; recv: TsExpr } | undefined,
  constSets: ReadonlyMap<string, ReadonlySet<string>>,
  safeKeyArrays: ReadonlySet<string>,
  safeKeyTypes: ReadonlySet<string>
): boolean => call !== undefined && ARRAY_ITER_METHODS.has(call.method) && isSafeKeyIterableExpr(ts, call.recv, constSets, safeKeyArrays, safeKeyTypes)

export const getArrayIterSafeKeyParam = (
  ts: TsModule,
  fn: import("../../lang/ts").FunctionLikeDeclarationBase,
  constSets: ReadonlyMap<string, ReadonlySet<string>>,
  safeKeyArrays: ReadonlySet<string>,
  safeKeyTypes: ReadonlySet<string>
): string | undefined => (isSafeIterCall(ts, getEnclosingArrayIterCall(ts, fn), constSets, safeKeyArrays, safeKeyTypes) ? getParamIdAt(ts, fn, 0) : undefined)

const getParentObjLiteral = (ts: TsModule, node: TsNode): import("../../lang/ts").ObjectLiteralExpression | undefined => {
  const prop = node.parent
  const obj = prop !== undefined && ts.isPropertyAssignment(prop) ? prop.parent : undefined
  return obj !== undefined && ts.isObjectLiteralExpression(obj) ? obj : undefined
}

const findEnclosingVarType = (ts: TsModule, node: TsNode): TsTypeNode | undefined => {
  const decl = getParentObjLiteral(ts, node)?.parent
  return decl !== undefined && ts.isVariableDeclaration(decl) ? decl.type : undefined
}

const getRecordSecondTypeArg = (ts: TsModule, t: TsTypeNode | undefined): TsTypeNode | undefined =>
  t !== undefined && ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && t.typeName.text === "Record" ? t.typeArguments?.[1] : undefined

const extractRecordValueFnType = (ts: TsModule, t: TsTypeNode | undefined): import("../../lang/ts").FunctionTypeNode | undefined => {
  const valType = getRecordSecondTypeArg(ts, t)
  return valType !== undefined && ts.isFunctionTypeNode(valType) ? valType : undefined
}

const isNumberParamPair = (ts: TsModule, p: import("../../lang/ts").ParameterDeclaration, cp: import("../../lang/ts").ParameterDeclaration | undefined): boolean =>
  ts.isIdentifier(p.name) && cp?.type?.kind === ts.SyntaxKind.NumberKeyword

export const getContextualNumericParams = (ts: TsModule, fn: import("../../lang/ts").FunctionLikeDeclarationBase): string[] => {
  const fnType = extractRecordValueFnType(ts, findEnclosingVarType(ts, fn))
  if (fnType === undefined) return []
  return fn.parameters.filter((p, i) => isNumberParamPair(ts, p, fnType.parameters[i])).map((p) => (p.name as import("../../lang/ts").Identifier).text)
}

const isBitwiseOrArithCompound = (ts: TsModule, kind: import("../../lang/ts").SyntaxKind): boolean =>
  kind >= ts.SyntaxKind.MinusEqualsToken && kind <= ts.SyntaxKind.CaretEqualsToken

export const isNumericMutationOp = (ts: TsModule, kind: import("../../lang/ts").SyntaxKind, lhsNum: boolean, rhsNum: boolean): boolean =>
  isBitwiseOrArithCompound(ts, kind) || (kind === ts.SyntaxKind.PlusEqualsToken && lhsNum && rhsNum)

const isSafeShorthandProp = (ts: TsModule, prop: import("../../lang/ts").ObjectLiteralElementLike, constSets: ReadonlyMap<string, ReadonlySet<string>>): boolean => {
  if (!ts.isShorthandPropertyAssignment(prop)) return false
  const set = constSets.get(prop.name.text)
  return set !== undefined && isSafeConstStringSet(set)
}

const collectShorthandZodProps = (
  ts: TsModule,
  obj: import("../../lang/ts").ObjectLiteralExpression,
  constSets: ReadonlyMap<string, ReadonlySet<string>>,
  out: Set<string>
): void => {
  for (const prop of obj.properties) {
    if (isSafeShorthandProp(ts, prop, constSets)) out.add((prop as import("../../lang/ts").ShorthandPropertyAssignment).name.text)
  }
}

const walkZodCallChain = (ts: TsModule, call: import("../../lang/ts").CallExpression, constSets: ReadonlyMap<string, ReadonlySet<string>>, out: Set<string>): void => {
  if (ts.isPropertyAccessExpression(call.expression)) extractZodEnumSchemaProps(ts, call.expression.expression, constSets, out)
}

export const extractZodEnumSchemaProps = (ts: TsModule, expr: TsExpr, constSets: ReadonlyMap<string, ReadonlySet<string>>, out: Set<string>): void => {
  const inner = unwrapExpr(ts, expr)
  if (!ts.isCallExpression(inner)) return
  walkZodCallChain(ts, inner, constSets, out)
  for (const arg of inner.arguments) {
    if (ts.isObjectLiteralExpression(arg)) collectShorthandZodProps(ts, arg, constSets, out)
  }
}

const getBindingPropName = (ts: TsModule, el: import("../../lang/ts").BindingElement): string =>
  el.propertyName !== undefined && ts.isIdentifier(el.propertyName) ? el.propertyName.text : (el.name! as import("../../lang/ts").Identifier).text

export const getZodDestructuredSafeKeys = (ts: TsModule, decl: import("../../lang/ts").VariableDeclaration, zodSafeProps: ReadonlySet<string>): string[] => {
  if (!ts.isObjectBindingPattern(decl.name) || zodSafeProps.size === 0) return []
  return decl.name.elements
    .filter((el) => ts.isIdentifier(el.name!) && zodSafeProps.has(getBindingPropName(ts, el as import("../../lang/ts").BindingElement)))
    .map((el) => (el.name! as import("../../lang/ts").Identifier).text)
}

export const isZodSafePropExpr = (ts: TsModule, expr: TsExpr, zodSafeProps: ReadonlySet<string>): boolean => {
  const inner = unwrapExpr(ts, expr)
  return ts.isPropertyAccessExpression(inner) && zodSafeProps.has(inner.name.text)
}

const isSafeEnumMember = (ts: TsModule, m: import("../../lang/ts").EnumMember): boolean =>
  m.initializer === undefined || !ts.isStringLiteral(m.initializer) || !DANGEROUS_KEY_SET.has(m.initializer.text)

export const isSafeEnumDecl = (ts: TsModule, node: import("../../lang/ts").EnumDeclaration): boolean =>
  node.members.length > 0 && node.members.every((m) => isSafeEnumMember(ts, m))
