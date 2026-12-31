// lemmascript-exempt(io-adapter): Browser-safe TypeScript AST extractor for Angular Signals, OnPush, and RxJS proof obligations.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { classifyExtendedCleanup, collectNonSignalNames, collectSignalAliases, extractAngularFlattenObligations, hasEffectConvergingGuard, isProbableSignalWrite } from "./guards"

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
interface MutationHit {
  readonly field: string
  readonly line: number
  readonly op: string
}

const ANGULAR_COMPONENT_DECORATORS = new Set(["Component", "Directive", "Injectable"])
const ARRAY_MUTATORS = new Set(["push", "pop", "splice", "shift", "unshift", "sort", "reverse"])
const SIGNAL_WRITERS = new Set(["set", "update", "mutate"])

/** Fast substring cue checking whether source imports Angular (`@angular/core` or `@angular/`). */
export const hasAngularImportCue = (code: string): boolean => code.includes("@angular/core") || code.includes("@angular/")

const walk = (ts: TsModule, node: TsNode, visit: (n: TsNode) => void): void => {
  visit(node)
  ts.forEachChild(node, (child) => walk(ts, child, visit))
}

const collectCalls = (ts: TsModule, root: TsNode): readonly import("typescript").CallExpression[] => {
  const out: import("typescript").CallExpression[] = []
  walk(ts, root, (n) => {
    if (ts.isCallExpression(n)) out.push(n)
  })
  return out
}

const getCalleeName = (ts: TsModule, call: import("typescript").CallExpression): string | undefined => {
  const expr = unwrapExpr(ts, call.expression)
  if (ts.isIdentifier(expr)) return expr.text
  return ts.isPropertyAccessExpression(expr) ? expr.name.text : undefined
}

const getReceiverExpr = (ts: TsModule, call: import("typescript").CallExpression): TsExpression | undefined => {
  const expr = unwrapExpr(ts, call.expression)
  return ts.isPropertyAccessExpression(expr) ? unwrapExpr(ts, expr.expression) : undefined
}

const rootIdentName = (ts: TsModule, expr: TsExpression): string | undefined => {
  const cur = unwrapExpr(ts, expr)
  if (ts.isIdentifier(cur)) return cur.text
  return ts.isPropertyAccessExpression(cur) ? cur.name.text : undefined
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

const makeSubscriptionObligation = (file: string, line: number, symbol: string, strategy: string | undefined): AngularObligation =>
  strategy !== undefined
    ? {
        ruleId: "angular/subscription-lifecycle-leak",
        kind: "subscription",
        file,
        line,
        symbol,
        safe: true,
        strategy,
        detail: `Subscription in ${symbol} cleans up via ${strategy}.`,
      }
    : {
        ruleId: "angular/subscription-lifecycle-leak",
        kind: "subscription",
        file,
        line,
        symbol,
        safe: false,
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
    .map((call) => makeSubscriptionObligation(file, lineOf(sf, call), symbol, classifySubscription(ts, sf, cls, call, unsubTargets, clsText)))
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
  return arg === undefined ? undefined : makeComputedObligation(ts, sf, call, findFirstSignalWrite(ts, arg, nonSignalNames), file)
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

const isReactiveFieldText = (txt: string): boolean => txt.includes("@Input") || /\b(?:input|signal)\s*[<(.]/.test(txt)

const collectOnPushFields = (ts: TsModule, cls: import("typescript").ClassDeclaration): ReadonlySet<string> => {
  const names = cls.members
    .filter((m): m is import("typescript").PropertyDeclaration => ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name))
    .filter((m) => isReactiveFieldText(m.getText()))
    .map((m) => (m.name as import("typescript").Identifier).text)
  return new Set(names)
}

const targetFromMutationExpr = (ts: TsModule, expr: TsExpression, fields: ReadonlySet<string>): string | undefined => {
  const cur = unwrapExpr(ts, expr)
  const name = ts.isCallExpression(cur) ? rootIdentName(ts, cur.expression) : rootIdentName(ts, cur)
  return name !== undefined && fields.has(name) ? name : undefined
}

const MUTATE_IN_UPDATE_RE = /\.update\s*\(\s*(?:\([^)]*\)|\w+)\s*=>\s*\{[^}]*\.(?:push|pop|splice|shift|unshift|sort|reverse)\s*\(/

const isArrayMutatorCall = (ts: TsModule, call: import("typescript").CallExpression): boolean => ARRAY_MUTATORS.has(getCalleeName(ts, call) ?? "")
const mutTarget = (ts: TsModule, call: import("typescript").CallExpression, fields: ReadonlySet<string>, fallback: boolean): string | undefined =>
  receiverTarget(ts, call, fields) ?? (fallback ? ([...fields][0] ?? "signal") : undefined)
const receiverTarget = (ts: TsModule, call: import("typescript").CallExpression, fields: ReadonlySet<string>): string | undefined => {
  const recv = getReceiverExpr(ts, call)
  return recv !== undefined ? targetFromMutationExpr(ts, recv, fields) : undefined
}
const toMutatingArrayHit = (ts: TsModule, sf: TsSourceFile, call: import("typescript").CallExpression, fields: ReadonlySet<string>, fb: boolean): MutationHit | undefined => {
  const field = mutTarget(ts, call, fields, fb)
  return field !== undefined ? { field, line: lineOf(sf, call), op: `.${getCalleeName(ts, call) ?? ""}()` } : undefined
}
const mutatingArrayHit = (ts: TsModule, sf: TsSourceFile, method: TsNode, fields: ReadonlySet<string>): MutationHit | undefined => {
  const fb = MUTATE_IN_UPDATE_RE.test(method.getText(sf))
  return collectCalls(ts, method)
    .filter((c) => isArrayMutatorCall(ts, c))
    .map((c) => toMutatingArrayHit(ts, sf, c, fields, fb))
    .find((h) => h !== undefined)
}

const assignmentBaseOf = (ts: TsModule, lhs: TsExpression): TsExpression | undefined => {
  const unwrapped = unwrapExpr(ts, lhs)
  return ts.isPropertyAccessExpression(unwrapped) || ts.isElementAccessExpression(unwrapped) ? unwrapped.expression : undefined
}

const toFieldAssignHit = (ts: TsModule, sf: TsSourceFile, n: TsNode, fields: ReadonlySet<string>): MutationHit | undefined => {
  if (!isEqualsAssign(ts, n)) return undefined
  const base = assignmentBaseOf(ts, n.left)
  const field = base !== undefined ? targetFromMutationExpr(ts, base, fields) : undefined
  return field !== undefined ? { field, line: lineOf(sf, n), op: "property assignment" } : undefined
}

const fieldAssignHit = (ts: TsModule, sf: TsSourceFile, method: TsNode, fields: ReadonlySet<string>): MutationHit | undefined => {
  let hit: MutationHit | undefined
  walk(ts, method, (n) => {
    if (hit === undefined) hit = toFieldAssignHit(ts, sf, n, fields)
  })
  return hit
}

const findInPlaceMutation = (ts: TsModule, sf: TsSourceFile, method: TsNode, fields: ReadonlySet<string>): MutationHit | undefined =>
  mutatingArrayHit(ts, sf, method, fields) ?? fieldAssignHit(ts, sf, method, fields)

const replacesReference = (methodText: string, field: string): boolean =>
  new RegExp(`(?:${field}\\.set\\s*\\(\\s*[\\[{]|${field}\\s*=\\s*[\\[{]|${field}\\.update\\s*\\([^=]*=>\\s*(?:\\[|\\(\\s*\\{))`).test(methodText)

const toOnPushObligation = (
  sf: TsSourceFile,
  member: import("typescript").ClassElement,
  file: string,
  symbol: string,
  fields: ReadonlySet<string>,
  ts: TsModule
): AngularObligation | undefined => {
  const mText = member.getText(sf)
  const mut = findInPlaceMutation(ts, sf, member, fields)
  if (mut !== undefined && !replacesReference(mText, mut.field)) {
    return {
      ruleId: "angular/onpush-inplace-mutation-bailout",
      kind: "onpush",
      file,
      line: mut.line,
      symbol,
      signalName: mut.field,
      safe: false,
      detail: `OnPush component ${symbol} mutates "${mut.field}" in place (${mut.op}) without assigning a new reference.`,
      counterexample: `prevRef === nextRef after ${mut.field} ${mut.op} -> OnPush skips view check -> stale UI rendered.`,
    }
  }
  const updatedField = [...fields].find((f) => replacesReference(mText, f))
  return updatedField !== undefined
    ? {
        ruleId: "angular/onpush-inplace-mutation-bailout",
        kind: "onpush",
        file,
        line: lineOf(sf, member),
        symbol,
        signalName: updatedField,
        strategy: "new-ref",
        safe: true,
        detail: `OnPush component ${symbol} updates "${updatedField}" with a new reference.`,
      }
    : undefined
}

const extractOnPushObligations = (ts: TsModule, sf: TsSourceFile, cls: import("typescript").ClassDeclaration, file: string): readonly AngularObligation[] => {
  if (!isOnPushComponent(ts, cls)) return []
  const fields = collectOnPushFields(ts, cls)
  if (fields.size === 0) return []
  const symbol = classNameOf(cls)
  return cls.members
    .filter((m) => ts.isMethodDeclaration(m))
    .map((m) => toOnPushObligation(sf, m, file, symbol, fields, ts))
    .filter((ob): ob is AngularObligation => ob !== undefined)
}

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
