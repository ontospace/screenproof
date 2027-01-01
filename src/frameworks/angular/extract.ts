// Browser-safe TypeScript AST extractor for Angular Signals, OnPush, and RxJS proof obligations.
import { lineOf, unwrapExpr, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import {
  classifyExtendedCleanup,
  collectAngularComputedBranches,
  collectAngularSubscriptionBranches,
  collectNonSignalNames,
  collectSignalAliases,
  extractAngularFlattenObligations,
  getCalleeName,
  getReceiverExpr,
  hasEffectConvergingGuard,
  isProbableSignalWrite,
  leafIdent as rootIdentName,
  walk,
  type OnPushOp,
} from "./guards"
import { extractOnPushObligationsWithHelpers, type OnPushAstHelpers } from "./extract-onpush"
import type { CleanupBranchSpec, RxFlattenOp } from "../../verify/symbolic-reactive"

export type AngularRuleId =
  | "angular/subscription-lifecycle-leak"
  | "angular/computed-impure-write"
  | "angular/effect-signal-cycle"
  | "angular/onpush-inplace-mutation-bailout"
  | "angular/unbounded-mergemap-state-race"

export type AngularObligationKind = "subscription" | "computed" | "effect" | "onpush" | "flatten"

export interface AngularObligation {
  readonly ruleId: AngularRuleId
  readonly kind: AngularObligationKind
  readonly file: string
  readonly line: number
  readonly symbol: string
  readonly safe: boolean
  readonly detail: string
  readonly counterexample?: string
  readonly strategy?: string
  readonly signalName?: string
  readonly flattenOp?: RxFlattenOp
  readonly branches?: readonly { readonly label: string; readonly reads: number; readonly writes: number }[]
  readonly cleanupBranches?: readonly CleanupBranchSpec[]
  readonly onPushOps?: readonly OnPushOp[]
}
export interface AngularExtractionResult {
  readonly hasAngularImport: boolean
  readonly obligations: readonly AngularObligation[]
}
interface EffectAccess {
  readonly line: number
  readonly reads: ReadonlySet<string>
  readonly trackedWrites: ReadonlySet<string>
  readonly protectedWrites: ReadonlySet<string>
}

const ANGULAR_COMPONENT_DECORATORS = new Set(["Component", "Directive", "Injectable"])
const SIGNAL_WRITERS = new Set(["set", "update", "mutate"])

/** Fast substring cue checking whether source imports Angular (`@angular/core` or `@angular/`). */
export const hasAngularImportCue = (code: string): boolean => code.includes("@angular/core") || code.includes("@angular/")

const collectCalls = (ts: TsModule, root: TsNode): readonly import("typescript").CallExpression[] => {
  const out: import("typescript").CallExpression[] = []
  walk(ts, root, (n) => {
    if (ts.isCallExpression(n)) out.push(n)
  })
  return out
}

const receiverName = (ts: TsModule, call: import("typescript").CallExpression): string | undefined => {
  const recv = getReceiverExpr(ts, call)
  return recv !== undefined ? rootIdentName(ts, recv) : undefined
}

const getDecoratorName = (ts: TsModule, dec: import("typescript").Decorator): string | undefined => {
  const expr = unwrapExpr(ts, dec.expression)
  return ts.isCallExpression(expr) ? rootIdentName(ts, expr.expression) : rootIdentName(ts, expr)
}

const getDecorators = (ts: TsModule, cls: import("typescript").ClassDeclaration): readonly import("typescript").Decorator[] =>
  ts.canHaveDecorators(cls) ? (ts.getDecorators(cls) ?? []) : []

const hasDecorator = (ts: TsModule, cls: import("typescript").ClassDeclaration, names: ReadonlySet<string>): boolean =>
  getDecorators(ts, cls).some((d) => names.has(getDecoratorName(ts, d) ?? ""))

const isOnPushComponent = (ts: TsModule, cls: import("typescript").ClassDeclaration): boolean =>
  getDecorators(ts, cls).some((d) => getDecoratorName(ts, d) === "Component" && d.getText().includes("OnPush"))

const classNameOf = (cls: import("typescript").ClassDeclaration): string => cls.name?.text ?? "AnonymousClass"

const isNgOnDestroy = (ts: TsModule, m: import("typescript").ClassElement): boolean => ts.isMethodDeclaration(m) && ts.isIdentifier(m.name) && m.name.text === "ngOnDestroy"

const collectUnsubscribedTargets = (ts: TsModule, cls: import("typescript").ClassDeclaration): ReadonlySet<string> => {
  const method = cls.members.find((m) => isNgOnDestroy(ts, m))
  if (method === undefined) return new Set()
  const names = collectCalls(ts, method)
    .filter((call) => getCalleeName(ts, call) === "unsubscribe")
    .map((call) => receiverName(ts, call))
    .filter((n): n is string => n !== undefined)
  return new Set(names)
}

const isEqualsAssign = (ts: TsModule, node: TsNode): node is import("typescript").BinaryExpression =>
  ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken

const isAddCall = (ts: TsModule, node: TsNode): node is import("typescript").CallExpression => ts.isCallExpression(node) && getCalleeName(ts, node) === "add"
const isVarDeclIdent = (ts: TsModule, node: TsNode): node is import("typescript").VariableDeclaration => ts.isVariableDeclaration(node) && ts.isIdentifier(node.name)

const findAssignedSubName = (ts: TsModule, call: import("typescript").CallExpression): string | undefined => {
  const parent = call.parent
  if (isVarDeclIdent(ts, parent)) return (parent.name as import("typescript").Identifier).text
  if (isEqualsAssign(ts, parent)) return rootIdentName(ts, parent.left)
  return isAddCall(ts, parent) ? receiverName(ts, parent) : undefined
}

const hasDestroyRefCleanup = (clsText: string, assignedName: string | undefined): boolean => {
  if (!clsText.includes("onDestroy")) return false
  return assignedName !== undefined ? clsText.includes(`${assignedName}.unsubscribe`) : /onDestroy\s*\([\s\S]*unsubscribe/.test(clsText)
}

const isUnsubscribedInDestroy = (assigned: string | undefined, unsubTargets: ReadonlySet<string>): boolean => assigned !== undefined && unsubTargets.has(assigned)

const classifySubscription = (
  ts: TsModule,
  sf: TsSourceFile,
  cls: import("typescript").ClassDeclaration,
  call: import("typescript").CallExpression,
  unsubTargets: ReadonlySet<string>,
  clsText: string
): string | undefined => {
  const extended = classifyExtendedCleanup(ts, sf, cls, call, clsText)
  if (extended !== undefined) return extended
  const assigned = findAssignedSubName(ts, call)
  if (isUnsubscribedInDestroy(assigned, unsubTargets)) return "ngOnDestroy"
  return hasDestroyRefCleanup(clsText, assigned) ? "destroyRef" : undefined
}

const makeSubscriptionObligation = (file: string, line: number, symbol: string, strategy: string | undefined, cleanupBranches: readonly CleanupBranchSpec[]): AngularObligation =>
  strategy !== undefined
    ? {
        ruleId: "angular/subscription-lifecycle-leak",
        kind: "subscription",
        file,
        line,
        symbol,
        safe: true,
        strategy,
        cleanupBranches,
        detail: `Subscription in ${symbol} cleans up via ${strategy}.`,
      }
    : {
        ruleId: "angular/subscription-lifecycle-leak",
        kind: "subscription",
        file,
        line,
        symbol,
        safe: false,
        cleanupBranches,
        detail: `Subscription in ${symbol} lacks takeUntilDestroyed(), takeUntil(destroy$), DestroyRef.onDestroy, or ngOnDestroy unsubscribe().`,
        counterexample: `Mount ${symbol} -> subscribe() opens live listener -> destroy ${symbol} -> observer keeps firing on destroyed instance.`,
      }

const extractSubscriptionObligations = (ts: TsModule, sf: TsSourceFile, cls: import("typescript").ClassDeclaration, file: string): readonly AngularObligation[] => {
  if (!hasDecorator(ts, cls, ANGULAR_COMPONENT_DECORATORS)) return []
  const unsubTargets = collectUnsubscribedTargets(ts, cls)
  const clsText = cls.getText(sf)
  const symbol = classNameOf(cls)
  return collectCalls(ts, cls)
    .filter((call) => getCalleeName(ts, call) === "subscribe")
    .map((call) => {
      const strategy = classifySubscription(ts, sf, cls, call, unsubTargets, clsText)
      const cleanupBranches = collectAngularSubscriptionBranches(ts, sf, call, strategy !== undefined, strategy)
      return makeSubscriptionObligation(file, lineOf(sf, call), symbol, strategy, cleanupBranches)
    })
}

const findFirstSignalWrite = (
  ts: TsModule,
  body: TsNode,
  nonSignalNames: ReadonlySet<string>
): { readonly name: string; readonly call: import("typescript").CallExpression } | undefined => {
  const hit = collectCalls(ts, body).find((call) => isProbableSignalWrite(ts, call, SIGNAL_WRITERS, nonSignalNames))
  return hit === undefined ? undefined : { name: receiverName(ts, hit) ?? "signal", call: hit }
}

const makeComputedObligation = (
  ts: TsModule,
  sf: TsSourceFile,
  call: import("typescript").CallExpression,
  write: { readonly name: string; readonly call: import("typescript").CallExpression } | undefined,
  file: string
): AngularObligation => {
  if (write === undefined) {
    return {
      ruleId: "angular/computed-impure-write",
      kind: "computed",
      file,
      line: lineOf(sf, call),
      symbol: "computed",
      safe: true,
      detail: "computed() reads signals without mutating any signal (NG0600-safe).",
    }
  }
  const op = getCalleeName(ts, write.call) ?? "set"
  return {
    ruleId: "angular/computed-impure-write",
    kind: "computed",
    file,
    line: lineOf(sf, write.call),
    symbol: write.name,
    signalName: write.name,
    safe: false,
    detail: `computed() mutates signal "${write.name}" via .${op}() during evaluation (NG0600).`,
    counterexample: `Evaluate computed() -> calls ${write.name}.${op}() -> throws NG0600 / corrupts reactive graph.`,
  }
}

const toComputedObligation = (
  ts: TsModule,
  sf: TsSourceFile,
  call: import("typescript").CallExpression,
  file: string,
  nonSignalNames: ReadonlySet<string>
): AngularObligation | undefined => {
  const arg = call.arguments[0]
  if (arg === undefined) return undefined
  const ob = makeComputedObligation(ts, sf, call, findFirstSignalWrite(ts, arg, nonSignalNames), file)
  return { ...ob, branches: collectAngularComputedBranches(ts, sf, arg, nonSignalNames, collectCalls, SIGNAL_WRITERS) }
}

const extractComputedObligations = (ts: TsModule, sf: TsSourceFile, file: string, nonSignalNames: ReadonlySet<string>): readonly AngularObligation[] =>
  collectCalls(ts, sf)
    .filter((call) => getCalleeName(ts, call) === "computed")
    .map((call) => toComputedObligation(ts, sf, call, file, nonSignalNames))
    .filter((ob): ob is AngularObligation => ob !== undefined)

const isUntrackedCall = (ts: TsModule, node: TsNode): boolean => ts.isCallExpression(node) && getCalleeName(ts, node) === "untracked"

const isInsideUntracked = (ts: TsModule, node: TsNode, stopAt: TsNode): boolean => {
  let cur: TsNode | undefined = node.parent
  while (cur !== undefined && cur !== stopAt) {
    if (isUntrackedCall(ts, cur)) return true
    cur = cur.parent
  }
  return false
}

const isSignalReadCall = (ts: TsModule, call: import("typescript").CallExpression): boolean => call.arguments.length === 0 && rootIdentName(ts, call.expression) !== undefined

const recordEffectWrite = (
  ts: TsModule,
  call: import("typescript").CallExpression,
  arg: TsNode,
  aliases: ReadonlyMap<string, string>,
  tracked: Set<string>,
  guarded: Set<string>
): void => {
  const name = receiverName(ts, call)
  if (name === undefined) return
  const target = isInsideUntracked(ts, call, arg) || hasEffectConvergingGuard(ts, call, name, arg, aliases) ? guarded : tracked
  target.add(name)
}

const recordTrackedRead = (ts: TsModule, inner: import("typescript").CallExpression, arg: TsNode, reads: Set<string>): void => {
  if (!isSignalReadCall(ts, inner) || isInsideUntracked(ts, inner, arg)) return
  const name = rootIdentName(ts, inner.expression)
  if (name !== undefined) reads.add(name)
}

const recordEffectInnerCall = (
  ts: TsModule,
  inner: import("typescript").CallExpression,
  arg: TsNode,
  aliases: ReadonlyMap<string, string>,
  nonSignalNames: ReadonlySet<string>,
  reads: Set<string>,
  tracked: Set<string>,
  guarded: Set<string>
): void => {
  if (isProbableSignalWrite(ts, inner, SIGNAL_WRITERS, nonSignalNames)) {
    recordEffectWrite(ts, inner, arg, aliases, tracked, guarded)
    return
  }
  recordTrackedRead(ts, inner, arg, reads)
}

const analyzeEffectCall = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression, nonSignalNames: ReadonlySet<string>): EffectAccess | undefined => {
  const arg = call.arguments[0]
  if (arg === undefined) return undefined
  const reads = new Set<string>()
  const trackedWrites = new Set<string>()
  const protectedWrites = new Set<string>()
  const aliases = collectSignalAliases(ts, arg)
  for (const inner of collectCalls(ts, arg)) recordEffectInnerCall(ts, inner, arg, aliases, nonSignalNames, reads, trackedWrites, protectedWrites)
  return { line: lineOf(sf, call), reads, trackedWrites, protectedWrites }
}

const isMutualCycle = (self: EffectAccess, other: EffectAccess, w: string): boolean =>
  other !== self && other.reads.has(w) && [...other.trackedWrites].some((ow) => self.reads.has(ow))

const findSccPeers = (effects: readonly EffectAccess[], self: EffectAccess): string | undefined =>
  [...self.trackedWrites].find((w) => self.reads.has(w) || effects.some((other) => isMutualCycle(self, other, w)))

const toEffectObligation = (file: string, eff: EffectAccess, cycleSig: string | undefined): AngularObligation => {
  if (cycleSig !== undefined) {
    return {
      ruleId: "angular/effect-signal-cycle",
      kind: "effect",
      file,
      line: eff.line,
      symbol: cycleSig,
      signalName: cycleSig,
      safe: false,
      detail: `effect() reads and writes signal "${cycleSig}" without untracked() or a converging guard, risking an infinite reactive loop.`,
      counterexample: `Signal "${cycleSig}" changes -> effect() runs -> writes "${cycleSig}" -> re-schedules effect() indefinitely.`,
    }
  }
  const strategy = eff.protectedWrites.size > 0 ? "guarded" : "acyclic"
  return {
    ruleId: "angular/effect-signal-cycle",
    kind: "effect",
    file,
    line: eff.line,
    symbol: [...eff.protectedWrites][0] ?? "effect",
    strategy,
    safe: true,
    detail: `effect() writes are ${strategy} and do not form an unguarded signal cycle.`,
  }
}

const extractEffectObligations = (ts: TsModule, sf: TsSourceFile, file: string, nonSignalNames: ReadonlySet<string>): readonly AngularObligation[] => {
  const accesses = collectCalls(ts, sf)
    .filter((call) => getCalleeName(ts, call) === "effect")
    .map((call) => analyzeEffectCall(ts, sf, call, nonSignalNames))
    .filter((acc): acc is EffectAccess => acc !== undefined)
  return accesses.map((eff) => toEffectObligation(file, eff, findSccPeers(accesses, eff)))
}

const ONPUSH_AST_HELPERS: OnPushAstHelpers = {
  walk,
  collectCalls,
  getCalleeName,
  getReceiverExpr,
  rootIdentName,
  isEqualsAssign,
  classNameOf,
  isOnPushComponent,
}

const extractOnPushObligations = (ts: TsModule, sf: TsSourceFile, cls: import("typescript").ClassDeclaration, file: string): readonly AngularObligation[] =>
  extractOnPushObligationsWithHelpers(ts, sf, cls, file, ONPUSH_AST_HELPERS)

const extractFlattenObligations = (ts: TsModule, sf: TsSourceFile, file: string): readonly AngularObligation[] =>
  extractAngularFlattenObligations(ts, sf, file, collectCalls(ts, sf), getCalleeName, lineOf)

const collectClassObligations = (ts: TsModule, sf: TsSourceFile, filePath: string): AngularObligation[] => {
  const out: AngularObligation[] = []
  walk(ts, sf, (node) => {
    if (ts.isClassDeclaration(node)) out.push(...extractSubscriptionObligations(ts, sf, node, filePath), ...extractOnPushObligations(ts, sf, node, filePath))
  })
  return out
}

/** Extract formal Angular Signals, OnPush, and RxJS obligations from a parsed TypeScript/JS source file. */
export const extractAngularObligationsFromAst = (ts: TsModule, sf: TsSourceFile, filePath: string): AngularExtractionResult => {
  if (!hasAngularImportCue(sf.text)) return { hasAngularImport: false, obligations: [] }
  const nonSignalNames = collectNonSignalNames(ts, sf)
  return {
    hasAngularImport: true,
    obligations: [
      ...collectClassObligations(ts, sf, filePath),
      ...extractComputedObligations(ts, sf, filePath, nonSignalNames),
      ...extractEffectObligations(ts, sf, filePath, nonSignalNames),
      ...extractFlattenObligations(ts, sf, filePath),
    ],
  }
}
