// AST helpers for ping-pong verification: fresh-allocation and identity-helper tracking.
import { unwrapExpr } from "../../ast-utils"
import { fastCalleeName } from "./index"
import {
  isBailout,
  negateGuards,
  parseBailoutFields,
  parseGuards,
  parseStateUpdates,
  stmtAlwaysExits,
  type Guard,
  type GuardRhs,
  type GuardTransform,
  type LiteralVal,
  type Op,
  type StateUpd,
  type TsExpr,
  type TsMod,
  type TsNode,
  type TsSf,
} from "./ping-pong-guards"

export {
  isBailout,
  negateGuards,
  parseBailoutFields,
  parseGuards,
  parseStateUpdates,
  stmtAlwaysExits,
  unwrapExpr,
  type Guard,
  type GuardRhs,
  type GuardTransform,
  type LiteralVal,
  type Op,
  type StateUpd,
  type TsExpr,
  type TsMod,
  type TsNode,
  type TsSf,
}

const FRESH_NEW_CTORS = new Set(["Map", "Set", "Date", "RegExp", "Array", "Object", "WeakMap", "WeakSet", "URL", "URLSearchParams", "Headers", "FormData"])
const PASSTHROUGH_OBJECT_METHODS = new Set(["assign", "freeze", "seal", "preventExtensions"])
const PRIMITIVE_GLOBAL_FNS = new Set([
  "Number",
  "String",
  "Boolean",
  "BigInt",
  "Symbol",
  "parseInt",
  "parseFloat",
  "isNaN",
  "isFinite",
  "encodeURI",
  "encodeURIComponent",
  "decodeURI",
  "decodeURIComponent",
  "btoa",
  "atob",
  "t",
  "clsx",
  "cn",
  "twMerge",
  "classNames",
])
const NON_FRESH_HOOKS = new Set([
  "useMemo",
  "useCallback",
  "useContext",
  "useRef",
  "useId",
  "useDeferredValue",
  "useTransition",
  "useSyncExternalStore",
  "useReducer",
  "useState",
  "useSelector",
])
const PRIMITIVE_METHODS = new Set([
  "length",
  "includes",
  "indexOf",
  "lastIndexOf",
  "toString",
  "valueOf",
  "toFixed",
  "toPrecision",
  "toExponential",
  "toLocaleString",
  "toLocaleDateString",
  "toLocaleTimeString",
  "toISOString",
  "toDateString",
  "toTimeString",
  "toUTCString",
  "toJSON",
  "trim",
  "trimStart",
  "trimEnd",
  "toLowerCase",
  "toUpperCase",
  "toLocaleLowerCase",
  "toLocaleUpperCase",
  "charAt",
  "charCodeAt",
  "codePointAt",
  "substring",
  "substr",
  "padStart",
  "padEnd",
  "repeat",
  "replace",
  "replaceAll",
  "join",
  "localeCompare",
  "startsWith",
  "endsWith",
  "search",
  "test",
  "getTime",
  "getFullYear",
  "getMonth",
  "getDate",
  "getDay",
  "getHours",
  "getMinutes",
  "getSeconds",
  "getMilliseconds",
  "getTimezoneOffset",
  "getUTCFullYear",
  "getUTCMonth",
  "getUTCDate",
  "getUTCDay",
  "getUTCHours",
  "getUTCMinutes",
  "getUTCSeconds",
  "getUTCMilliseconds",
  "has",
  "hasOwnProperty",
  "some",
  "every",
  "findIndex",
  "findLastIndex",
  "keyFor",
])
const PRIMITIVE_STATIC_METHODS: Readonly<Record<string, ReadonlySet<string>>> = {
  Number: new Set(["isFinite", "isInteger", "isNaN", "isSafeInteger", "parseFloat", "parseInt"]),
  Array: new Set(["isArray"]),
  Object: new Set(["is", "hasOwn"]),
  Date: new Set(["now", "parse", "UTC"]),
  performance: new Set(["now"]),
  JSON: new Set(["stringify"]),
  String: new Set(["fromCharCode", "fromCodePoint", "raw"]),
  Reflect: new Set(["has", "deleteProperty"]),
  i18n: new Set(["t"]),
}

const isPrimitiveReturnType = (ts: TsMod, typeNode: import("../../../lang/ts").TypeNode | undefined): boolean => {
  if (!typeNode) return false
  const k = typeNode.kind
  return (
    k === ts.SyntaxKind.NumberKeyword ||
    k === ts.SyntaxKind.StringKeyword ||
    k === ts.SyntaxKind.BooleanKeyword ||
    k === ts.SyntaxKind.BigIntKeyword ||
    k === ts.SyntaxKind.SymbolKeyword ||
    k === ts.SyntaxKind.VoidKeyword ||
    k === ts.SyntaxKind.UndefinedKeyword ||
    k === ts.SyntaxKind.NullKeyword
  )
}

/** Check whether a call expression is provably primitive-valued or reference-preserving. */
export const isNonFreshCall = (ts: TsMod, e: import("../../../lang/ts").CallExpression, stores?: ReadonlySet<string>): boolean => {
  if (ts.isIdentifier(e.expression)) {
    const name = e.expression.text
    if (PRIMITIVE_GLOBAL_FNS.has(name) || NON_FRESH_HOOKS.has(name)) return true
    if (stores?.has(name) || /^use[A-Z]\w*Store$/.test(name)) return true
    return false
  }
  if (ts.isPropertyAccessExpression(e.expression)) {
    const method = e.expression.name.text
    const recv = ts.isIdentifier(e.expression.expression) ? e.expression.expression.text : undefined
    if (recv === "React" && NON_FRESH_HOOKS.has(method)) return true
    if (recv === "Math") return true
    if (recv !== undefined && PRIMITIVE_STATIC_METHODS[recv]?.has(method)) return true
    if (method === "t" && recv !== undefined && /(?:i18n|intl|translator)/i.test(recv)) return true
    if (PRIMITIVE_METHODS.has(method)) return true
    return false
  }
  return false
}

/** Check whether an expression may create a fresh allocation directly or via a call/helper/variable. */
export const isFresh = (
  ts: TsMod,
  expr: TsExpr,
  memos: ReadonlySet<string>,
  freshHelpers?: ReadonlySet<string>,
  varAllocs?: ReadonlyMap<string, string>,
  stores?: ReadonlySet<string>,
  identityHelpers?: ReadonlyMap<string, number>,
  nonFreshCalls?: ReadonlySet<string>
): boolean => {
  const e = unwrapExpr(ts, expr)
  if (ts.isIdentifier(e)) return !memos.has(e.text) && varAllocs !== undefined && varAllocs.has(e.text)
  if (ts.isObjectLiteralExpression(e) || ts.isArrayLiteralExpression(e) || ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return true
  if (ts.isNewExpression(e)) return ts.isIdentifier(e.expression) && FRESH_NEW_CTORS.has(e.expression.text)
  if (ts.isCallExpression(e)) {
    if (ts.isIdentifier(e.expression)) {
      const fn = e.expression.text
      if (freshHelpers !== undefined && freshHelpers.has(fn)) return true
      if (nonFreshCalls !== undefined && nonFreshCalls.has(fn)) return false
      const idIdx = identityHelpers?.get(fn)
      if (idIdx !== undefined) {
        const target = e.arguments[idIdx]
        return target !== undefined && isFresh(ts, target, memos, freshHelpers, varAllocs, stores, identityHelpers, nonFreshCalls)
      }
    }
    if (ts.isPropertyAccessExpression(e.expression)) {
      const method = e.expression.name.text
      const recv = ts.isIdentifier(e.expression.expression) ? e.expression.expression.text : undefined
      if (recv === "Object" && PASSTHROUGH_OBJECT_METHODS.has(method)) {
        const target = e.arguments[0]
        return target !== undefined && isFresh(ts, target, memos, freshHelpers, varAllocs, stores, identityHelpers, nonFreshCalls)
      }
    }
    return !isNonFreshCall(ts, e, stores)
  }
  return false
}

const collectReturnExprs = (ts: TsMod, body: import("../../../lang/ts").ConciseBody): TsExpr[] => {
  if (!ts.isBlock(body)) return [body]
  const out: TsExpr[] = []
  const visit = (n: TsNode): void => {
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) return
    if (ts.isReturnStatement(n) && n.expression !== undefined) out.push(n.expression)
    ts.forEachChild(n, visit)
  }
  visit(body)
  return out
}

export const isFreshInBody = (
  ts: TsMod,
  body: import("../../../lang/ts").ConciseBody,
  freshHelpers: ReadonlySet<string>,
  identityHelpers?: ReadonlyMap<string, number>,
  nonFreshCalls?: ReadonlySet<string>
): boolean => {
  const localFresh = new Set<string>()
  const scanLocals = (n: TsNode): void => {
    if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) return
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined) {
      if (isFresh(ts, n.initializer, new Set(), freshHelpers, undefined, undefined, identityHelpers, nonFreshCalls)) localFresh.add(n.name.text)
      else {
        const u = unwrapExpr(ts, n.initializer)
        if (ts.isIdentifier(u) && localFresh.has(u.text)) localFresh.add(n.name.text)
      }
    }
    ts.forEachChild(n, scanLocals)
  }
  if (ts.isBlock(body)) scanLocals(body)
  for (const ret of collectReturnExprs(ts, body)) {
    const u = unwrapExpr(ts, ret)
    if (isFresh(ts, u, new Set(), freshHelpers, undefined, undefined, identityHelpers, nonFreshCalls)) return true
    if (ts.isIdentifier(u) && localFresh.has(u.text)) return true
  }
  return false
}

type FnEntry = {
  readonly name: string
  readonly params: readonly string[]
  readonly body: import("../../../lang/ts").ConciseBody
  readonly returnType?: import("../../../lang/ts").TypeNode
}

const paramNames = (ts: TsMod, params: readonly import("../../../lang/ts").ParameterDeclaration[]): string[] =>
  params.map((p) => (!p.dotDotDotToken && !p.initializer && ts.isIdentifier(p.name) ? p.name.text : ""))

const collectFnEntries = (ts: TsMod, root: TsNode, shallowOnly: boolean): FnEntry[] => {
  const out: FnEntry[] = []
  const record = (n: TsNode): void => {
    if (ts.isFunctionDeclaration(n) && n.name && n.body)
      out.push({ name: n.name.text, params: paramNames(ts, n.parameters), body: n.body, ...(n.type ? { returnType: n.type } : {}) })
    else if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) {
      const init = unwrapExpr(ts, n.initializer)
      if (ts.isArrowFunction(init) || ts.isFunctionExpression(init))
        out.push({ name: n.name.text, params: paramNames(ts, init.parameters), body: init.body, ...(init.type ? { returnType: init.type } : {}) })
    }
  }
  if (shallowOnly && ts.isSourceFile(root)) {
    for (const st of root.statements) {
      if (ts.isFunctionDeclaration(st)) record(st)
      else if (ts.isVariableStatement(st)) for (const d of st.declarationList.declarations) record(d)
    }
  } else {
    const visit = (n: TsNode): void => {
      if (ts.isTypeNode(n) || ts.isJsxElement(n) || ts.isJsxSelfClosingElement(n) || ts.isJsxFragment(n)) return
      record(n)
      if (!shallowOnly || (!ts.isArrowFunction(n) && !ts.isFunctionExpression(n) && !ts.isFunctionDeclaration(n))) ts.forEachChild(n, visit)
    }
    visit(root)
  }
  return out
}

const resolveIdParam = (
  ts: TsMod,
  expr: TsExpr,
  pMap: ReadonlyMap<string, number>,
  aliases: ReadonlyMap<string, number | undefined>,
  ids: ReadonlyMap<string, number>
): number | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return aliases.has(u.text) ? aliases.get(u.text) : pMap.get(u.text)
  if (ts.isCallExpression(u) && ts.isIdentifier(u.expression)) {
    const idx = ids.get(u.expression.text)
    const arg = idx !== undefined ? u.arguments[idx] : undefined
    return arg !== undefined ? resolveIdParam(ts, arg, pMap, aliases, ids) : undefined
  }
  return undefined
}

const hasParamAssign = (ts: TsMod, n: TsNode, names: ReadonlySet<string>): boolean => {
  if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) return false
  if (
    ts.isBinaryExpression(n) &&
    n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
    n.operatorToken.kind <= ts.SyntaxKind.LastAssignment &&
    ts.isIdentifier(n.left) &&
    names.has(n.left.text)
  )
    return true
  return ts.forEachChild(n, (c) => hasParamAssign(ts, c, names)) === true
}

const hasBareReturn = (ts: TsMod, n: TsNode): boolean => {
  if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) return false
  if (ts.isReturnStatement(n) && n.expression === undefined) return true
  return ts.forEachChild(n, (c) => hasBareReturn(ts, c)) === true
}

/** Collect 0-to-2 hop pure identity helpers mapping function name to returned parameter index. */
export const collectIdentityHelpers = (ts: TsMod, roots: readonly TsNode[], seed?: ReadonlyMap<string, number>, shallowOnly = true): Map<string, number> => {
  const entries = roots.flatMap((r) => collectFnEntries(ts, r, shallowOnly))
  const ids = new Map<string, number>(seed)
  const counts = new Map<string, number>()
  for (const e of entries) {
    ids.delete(e.name)
    counts.set(e.name, (counts.get(e.name) ?? 0) + 1)
  }
  for (let hop = 0; hop < 3; hop += 1) {
    let added = false
    for (const e of entries) {
      if (ids.has(e.name) || (counts.get(e.name) ?? 0) > 1 || e.params.length === 0) continue
      const pMap = new Map<string, number>()
      e.params.forEach((p, i) => {
        if (p.length > 0) pMap.set(p, i)
      })
      if (pMap.size === 0 || hasParamAssign(ts, e.body, new Set(pMap.keys())) || (ts.isBlock(e.body) && hasBareReturn(ts, e.body))) continue
      const aliases = new Map<string, number | undefined>()
      if (ts.isBlock(e.body)) {
        const markNested = (n: TsNode): void => {
          if (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n)) return
          if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) aliases.set(n.name.text, undefined)
          ts.forEachChild(n, markNested)
        }
        for (const st of e.body.statements) {
          if (ts.isVariableStatement(st)) {
            const isConst = (st.declarationList.flags & ts.NodeFlags.Const) !== 0
            for (const d of st.declarationList.declarations) {
              if (!ts.isIdentifier(d.name)) continue
              aliases.set(d.name.text, isConst && d.initializer ? resolveIdParam(ts, d.initializer, pMap, aliases, ids) : undefined)
            }
          } else markNested(st)
        }
      }
      const rets = collectReturnExprs(ts, e.body)
      if (rets.length === 0) continue
      let chosen: number | undefined
      let ok = true
      for (const r of rets) {
        const idx = resolveIdParam(ts, r, pMap, aliases, ids)
        if (idx === undefined || (chosen !== undefined && chosen !== idx)) {
          ok = false
          break
        }
        chosen = idx
      }
      if (ok && chosen !== undefined) {
        ids.set(e.name, chosen)
        added = true
      }
    }
    if (!added) break
  }
  return ids
}

/** Collect 0-to-2 hop helper functions that return fresh object/array/closure allocations. */
export const collectFreshHelpers = (
  ts: TsMod,
  roots: readonly TsNode[],
  seed?: ReadonlySet<string>,
  shallowOnly = true,
  identityHelpers?: ReadonlyMap<string, number>
): Set<string> => {
  const entries = roots.flatMap((r) => collectFnEntries(ts, r, shallowOnly))
  const fresh = new Set<string>(seed)
  for (let hop = 0; hop < 3; hop += 1) {
    let added = false
    for (const entry of entries) {
      if (fresh.has(entry.name) || isPrimitiveReturnType(ts, entry.returnType)) continue
      if (isFreshInBody(ts, entry.body, fresh, identityHelpers)) {
        fresh.add(entry.name)
        added = true
      }
    }
    if (!added) break
  }
  return fresh
}

export const extractFn = (ts: TsMod, init: TsExpr) => {
  if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) return init
  const a0 = ts.isCallExpression(init) ? init.arguments[0] : undefined
  return a0 && (ts.isArrowFunction(a0) || ts.isFunctionExpression(a0)) ? a0 : undefined
}

export const isStoreCall = (ts: TsMod, n: TsNode): boolean =>
  ts.isVariableDeclaration(n) &&
  ts.isIdentifier(n.name) &&
  n.initializer !== undefined &&
  ts.isCallExpression(n.initializer) &&
  (fastCalleeName(ts, n.initializer.expression).startsWith("create") || /^use[A-Z]\w*Store$/.test(n.name.text))

/** Return true when a nested function inside useEffect is an event/cleanup/named handler rather than an inline sync step. */
export const isEffectHandlerFn = (
  ts: TsMod,
  n: import("../../../lang/ts").ArrowFunction | import("../../../lang/ts").FunctionExpression | import("../../../lang/ts").FunctionDeclaration
): boolean => {
  const p = n.parent
  if (p === undefined) return false
  if (ts.isCallExpression(p)) {
    if (p.expression === n) return false
    if (/(?:^|\.)(?:addEventListener|addListener|subscribe|on|once|then|catch|finally|setTimeout|setInterval|requestAnimationFrame)$/.test(fastCalleeName(ts, p.expression)))
      return true
  }
  if (ts.isParenthesizedExpression(p) && p.parent && ts.isCallExpression(p.parent) && p.parent.expression === p) return false
  if (ts.isReturnStatement(p) || ts.isPropertyAssignment(p)) return true
  if (ts.isFunctionDeclaration(n)) return true
  if (ts.isVariableDeclaration(p) && p.initializer === n && ts.isIdentifier(p.name)) return true
  return false
}
