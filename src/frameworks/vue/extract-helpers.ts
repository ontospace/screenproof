// Shared types, constants, import resolution, and reactive read/write helpers for Vue 3 extraction.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import type { VueSymbolicMeta } from "./extract-cycles"

export type VueRuleId =
  | "vue/reactive-destructure-loss"
  | "vue/watch-effect-async-tracking-loss"
  | "vue/watch-async-stale-race"
  | "vue/watch-cycle-divergence"
  | "vue/computed-impure-write"

export const VUE_RULE_IDS: readonly VueRuleId[] = [
  "vue/reactive-destructure-loss",
  "vue/watch-effect-async-tracking-loss",
  "vue/watch-async-stale-race",
  "vue/watch-cycle-divergence",
  "vue/computed-impure-write",
]

export interface VueObligation {
  readonly ruleId: VueRuleId
  readonly file: string
  readonly line: number
  readonly subject: string
  readonly safe: boolean
  readonly message: string
  readonly counterexample?: string
  readonly symbolic?: VueSymbolicMeta
}

export interface VueCtx {
  readonly ts: TsModule
  readonly sf: TsSourceFile
  readonly file: string
  readonly lineOffset: number
  readonly isSfc: boolean
  readonly isSetup: boolean
  readonly aliases: Map<string, string>
  readonly shadowed: Set<string>
  readonly reactiveVars: Set<string>
  readonly storeVars: Set<string>
  readonly refVars: Set<string>
  readonly propVars: Set<string>
  readonly obs: VueObligation[]
}

export interface WriteHit {
  readonly target: string
  readonly node: TsNode
}

export type FnNode = import("../../lang/ts").FunctionLikeDeclaration
export type CallNode = import("../../lang/ts").CallExpression
export type BinNode = import("../../lang/ts").BinaryExpression
export type UnaryNode = import("../../lang/ts").PrefixUnaryExpression | import("../../lang/ts").PostfixUnaryExpression
export type VarDecl = import("../../lang/ts").VariableDeclaration
export type ObjPat = import("../../lang/ts").ObjectBindingPattern

export const VUE_PKGS = new Set(["vue", "@vue/reactivity", "@vue/runtime-core", "pinia"])
export const REF_FACTORIES = new Set(["ref", "shallowRef", "customRef", "computed", "toRef"])
export const REF_HELPERS = new Set(["toRefs", "storeToRefs"])
export const EFFECT_NAMES = new Set(["watchEffect", "watchPostEffect", "watchSyncEffect"])
export const HOOKS = new Set([
  "onMounted",
  "onBeforeMount",
  "onUpdated",
  "onBeforeUpdate",
  "onUnmounted",
  "onBeforeUnmount",
  "onActivated",
  "onDeactivated",
  "onErrorCaptured",
  "onWatcherCleanup",
  "provide",
  "inject",
])
export const MUT_METHODS = new Set(["push", "pop", "shift", "unshift", "splice", "sort", "reverse", "set", "delete", "clear"])
export const AUTO_NAMES = new Set(["reactive", "watch", ...REF_FACTORIES, ...REF_HELPERS, ...EFFECT_NAMES, ...HOOKS])
export const STORE_RE = /^use[A-Z]\w*Store$/
export const CANCEL_RE = /^(?:is)?(?:cancel(?:l?ed)?|stale|aborted|active|disposed)$/i

export const isFn = (ts: TsModule, n: TsNode): n is FnNode => ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n) || ts.isMethodDeclaration(n)
export const isAssign = (ts: TsModule, kind: import("../../lang/ts").SyntaxKind): boolean => kind >= ts.SyntaxKind.FirstAssignment && kind <= ts.SyntaxKind.LastAssignment
export const isTrackedVar = (ctx: VueCtx, name: string): boolean => ctx.reactiveVars.has(name) || ctx.storeVars.has(name)
export const isAnyStateVar = (ctx: VueCtx, name: string): boolean => ctx.refVars.has(name) || isTrackedVar(ctx, name)
export const isAccess = (ts: TsModule, n: TsNode): n is import("../../lang/ts").PropertyAccessExpression | import("../../lang/ts").ElementAccessExpression =>
  ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)
export const isUnaryNode = (ts: TsModule, n: TsNode): n is UnaryNode => ts.isPrefixUnaryExpression(n) || ts.isPostfixUnaryExpression(n)
export const isStepUnary = (ts: TsModule, n: UnaryNode): boolean => n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken
export const mappedLine = (ctx: VueCtx, n: TsNode): number => lineOf(ctx.sf, n) + ctx.lineOffset
export const firstArg = (ts: TsModule, e: TsExpression): TsExpression | undefined => {
  const inner = unwrapExpr(ts, e)
  return ts.isCallExpression(inner) ? inner.arguments[0] : undefined
}
export const paramAt = (ts: TsModule, fn: FnNode, i: number): string | undefined => {
  const name = fn.parameters[i]?.name
  return name !== undefined && ts.isIdentifier(name) ? name.text : undefined
}
export const unwrapFnArg = (ts: TsModule, arg: TsExpression | undefined): FnNode | undefined => {
  const n = arg === undefined ? undefined : unwrapExpr(ts, arg)
  return n !== undefined && isFn(ts, n) ? n : undefined
}

export const walkLocal = (ts: TsModule, root: TsNode, visit: (n: TsNode) => void): void => {
  const step = (n: TsNode): void => {
    if (n !== root && isFn(ts, n)) return
    visit(n)
    ts.forEachChild(n, step)
  }
  step(root)
}

export const pushOb = (
  ctx: VueCtx,
  ruleId: VueRuleId,
  node: TsNode,
  subject: string,
  safe: boolean,
  message: string,
  counterexample?: string,
  symbolic?: VueSymbolicMeta
): void => {
  ctx.obs.push({
    ruleId,
    file: ctx.file,
    line: mappedLine(ctx, node),
    subject,
    safe,
    message,
    ...(counterexample !== undefined ? { counterexample } : {}),
    ...(symbolic !== undefined ? { symbolic } : {}),
  })
}

const recordNamedEl = (el: import("../../lang/ts").ImportSpecifier, isVue: boolean, aliases: Map<string, string>, shadowed: Set<string>): void => {
  const local = el.name.text
  if (isVue) aliases.set(local, el.propertyName?.text ?? local)
  else shadowed.add(local)
}

const recordImportDecl = (ts: TsModule, d: import("../../lang/ts").ImportDeclaration, aliases: Map<string, string>, shadowed: Set<string>): boolean => {
  const isVue = ts.isStringLiteral(d.moduleSpecifier) && VUE_PKGS.has(d.moduleSpecifier.text)
  const named = d.importClause?.namedBindings
  if (named === undefined || !ts.isNamedImports(named)) return isVue
  named.elements.forEach((el) => recordNamedEl(el, isVue, aliases, shadowed))
  return isVue
}

export const scanImports = (ts: TsModule, sf: TsSourceFile) => {
  const aliases = new Map<string, string>()
  const shadowed = new Set<string>()
  let hasVue = false
  for (const s of sf.statements) {
    if (ts.isImportDeclaration(s) && recordImportDecl(ts, s, aliases, shadowed)) hasVue = true
  }
  return { hasVue, aliases, shadowed }
}

const isAutoEligible = (ctx: VueCtx, name: string): boolean => ctx.isSfc && !ctx.shadowed.has(name)
export const resolveSym = (ctx: VueCtx, name: string): string | undefined => {
  const aliased = ctx.aliases.get(name)
  if (aliased !== undefined) return aliased
  return isAutoEligible(ctx, name) && AUTO_NAMES.has(name) ? name : undefined
}
export const calleeSym = (ctx: VueCtx, e: TsExpression): string | undefined => {
  const inner = unwrapExpr(ctx.ts, e)
  return ctx.ts.isIdentifier(inner) ? resolveSym(ctx, inner.text) : undefined
}
export const isStoreCall = (ts: TsModule, e: TsExpression): boolean => {
  const inner = unwrapExpr(ts, e)
  return ts.isCallExpression(inner) && ts.isIdentifier(inner.expression) && STORE_RE.test(inner.expression.text)
}
const isCallNamed = (ctx: VueCtx, e: TsExpression, pred: (sym: string) => boolean): boolean => {
  const inner = unwrapExpr(ctx.ts, e)
  const sym = ctx.ts.isCallExpression(inner) ? calleeSym(ctx, inner.expression) : undefined
  return sym !== undefined && pred(sym)
}
export const isReactiveCall = (ctx: VueCtx, e: TsExpression): boolean => isCallNamed(ctx, e, (s) => s === "reactive")
export const isRefFactory = (ctx: VueCtx, e: TsExpression): boolean => isCallNamed(ctx, e, (s) => REF_FACTORIES.has(s))
export const isRefHelper = (ctx: VueCtx, e: TsExpression): boolean => isCallNamed(ctx, e, (s) => REF_HELPERS.has(s))
const isIdentIn = (ctx: VueCtx, e: TsExpression, set: ReadonlySet<string>): boolean => {
  const inner = unwrapExpr(ctx.ts, e)
  return ctx.ts.isIdentifier(inner) && set.has(inner.text)
}
const isReactiveExpr = (ctx: VueCtx, e: TsExpression): boolean => isReactiveCall(ctx, e) || isIdentIn(ctx, e, ctx.reactiveVars)
export const isStoreExpr = (ctx: VueCtx, e: TsExpression): boolean => isStoreCall(ctx.ts, e) || isIdentIn(ctx, e, ctx.storeVars)
export const isSourceExpr = (ctx: VueCtx, e: TsExpression): boolean => isReactiveExpr(ctx, e) || isStoreExpr(ctx, e)
export const patNames = (pat: ObjPat, sf: TsSourceFile): string => pat.elements.map((el) => el.name!.getText(sf)).join(", ")

const isValueAccess = (ts: TsModule, n: TsNode): boolean => ts.isPropertyAccessExpression(n) && n.name.text === "value"
const memberInfo = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): { readonly root: string; readonly path: string; readonly hasValue: boolean } | undefined => {
  const segs: string[] = []
  let cur = unwrapExpr(ts, expr)
  let hasValue = false
  while (isAccess(ts, cur)) {
    if (isValueAccess(ts, cur)) hasValue = true
    if (ts.isPropertyAccessExpression(cur)) segs.push(cur.name.text)
    else segs.push(`[${cur.argumentExpression.getText(sf).trim()}]`)
    cur = unwrapExpr(ts, cur.expression)
  }
  if (!ts.isIdentifier(cur)) return undefined
  const path = segs.length > 0 ? `${cur.text}.${segs.reverse().join(".")}` : cur.text
  return { root: cur.text, path, hasValue }
}

const memberPath = (ts: TsModule, sf: TsSourceFile, expr: TsExpression): string | undefined => {
  const info = memberInfo(ts, sf, expr)
  return info?.path
}

const isMutatedInScope = (ctx: VueCtx, propName: string): boolean => ctx.propVars.has(propName)

export const isPropPath = (ctx: VueCtx, name: string): boolean => {
  const dot = name.indexOf(".")
  return dot > 0 && isMutatedInScope(ctx, name.slice(0, dot))
}

const reactiveTarget = (ctx: VueCtx, expr: TsExpression): string | undefined => {
  const info = memberInfo(ctx.ts, ctx.sf, expr)
  if (info === undefined) return undefined
  if (info.hasValue) return info.root
  if (isTrackedVar(ctx, info.root)) return info.root
  return ctx.propVars.has(info.root) && info.path.includes(".") ? info.path : undefined
}

const binWrite = (ctx: VueCtx, n: BinNode): WriteHit | undefined => {
  if (!isAssign(ctx.ts, n.operatorToken.kind)) return undefined
  const target = reactiveTarget(ctx, n.left)
  return target === undefined ? undefined : { target, node: n }
}
const unaryWrite = (ctx: VueCtx, n: UnaryNode): WriteHit | undefined => {
  const target = isStepUnary(ctx.ts, n) ? reactiveTarget(ctx, n.operand) : undefined
  return target === undefined ? undefined : { target, node: n }
}
const assignCallWrites = (ctx: VueCtx, n: CallNode): readonly WriteHit[] => {
  const tgtExpr = n.arguments[0]
  if (tgtExpr === undefined) return []
  const base = reactiveTarget(ctx, tgtExpr)
  if (base === undefined) return []
  const basePath = memberPath(ctx.ts, ctx.sf, tgtExpr)
  const hits: WriteHit[] = []
  if (basePath !== undefined && isPropPath(ctx, `${basePath}._`)) {
    for (const arg of n.arguments.slice(1)) {
      const u = unwrapExpr(ctx.ts, arg)
      if (!ctx.ts.isObjectLiteralExpression(u)) return [{ target: base, node: n }]
      for (const p of u.properties) {
        if (ctx.ts.isPropertyAssignment(p) || ctx.ts.isShorthandPropertyAssignment(p)) {
          hits.push({ target: `${basePath}.${p.name.getText(ctx.sf).trim()}`, node: n })
        }
      }
    }
  }
  return hits.length > 0 ? hits : [{ target: base, node: n }]
}
const detectWrites = (ctx: VueCtx, n: TsNode): readonly WriteHit[] => {
  if (ctx.ts.isBinaryExpression(n)) {
    const w = binWrite(ctx, n)
    return w !== undefined ? [w] : []
  }
  if (isUnaryNode(ctx.ts, n)) {
    const w = unaryWrite(ctx, n)
    return w !== undefined ? [w] : []
  }
  if (!ctx.ts.isCallExpression(n)) return []
  const callee = unwrapExpr(ctx.ts, n.expression)
  if (ctx.ts.isPropertyAccessExpression(callee) && ctx.ts.isIdentifier(callee.expression) && callee.expression.text === "Object" && callee.name.text === "assign") {
    return assignCallWrites(ctx, n)
  }
  const mut = ctx.ts.isPropertyAccessExpression(callee) && MUT_METHODS.has(callee.name.text)
  const target = mut ? reactiveTarget(ctx, callee.expression) : undefined
  return target === undefined ? [] : [{ target, node: n }]
}

const isPlainAssignLhs = (ts: TsModule, n: TsNode): boolean => {
  const p = n.parent
  return ts.isBinaryExpression(p) && p.left === n && p.operatorToken.kind === ts.SyntaxKind.EqualsToken
}
const isInnerAccess = (ts: TsModule, n: TsNode): boolean => {
  const p = n.parent
  return p !== undefined && isAccess(ts, p) && p.expression === n
}
const readNameOf = (ctx: VueCtx, n: import("../../lang/ts").PropertyAccessExpression): string | undefined => {
  const info = memberInfo(ctx.ts, ctx.sf, n)
  if (info === undefined) return undefined
  if (n.name.text === "value") return info.root
  if (isTrackedVar(ctx, info.root)) return info.root
  if (ctx.propVars.has(info.root) && !isInnerAccess(ctx.ts, n)) return info.path
  return undefined
}
export const reactiveRead = (ctx: VueCtx, n: TsNode): string | undefined => (!ctx.ts.isPropertyAccessExpression(n) || isPlainAssignLhs(ctx.ts, n) ? undefined : readNameOf(ctx, n))
export const collectWrites = (ctx: VueCtx, root: TsNode): WriteHit[] => {
  const out: WriteHit[] = []
  walkLocal(ctx.ts, root, (n) => {
    for (const w of detectWrites(ctx, n)) out.push(w)
  })
  return out
}

export const isDefinePropsCall = (ts: TsModule, e: TsExpression): boolean => {
  const u = unwrapExpr(ts, e)
  if (!ts.isCallExpression(u)) return false
  if (ts.isIdentifier(u.expression) && u.expression.text === "defineProps") return true
  return ts.isIdentifier(u.expression) && u.expression.text === "withDefaults" && u.arguments[0] !== undefined && isDefinePropsCall(ts, u.arguments[0])
}

const isEarlier = (cur: number | undefined, next: number): boolean => cur === undefined || next < cur
export const firstAwaitEnd = (ts: TsModule, root: TsNode): number | undefined => {
  let earliest: number | undefined
  walkLocal(ts, root, (n) => {
    if (ts.isAwaitExpression(n) && isEarlier(earliest, n.getEnd())) earliest = n.getEnd()
  })
  return earliest
}
