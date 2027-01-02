// OnPush in-place mutation extraction helpers for Angular component classes.
import { lineOf, unwrapExpr, type TsExpression, type TsModule, type TsNode, type TsSourceFile } from "../../verify/ast-utils"
import { extractOnPushOps, type OnPushOp } from "./guards"

interface MutationHit {
  readonly field: string
  readonly line: number
  readonly op: string
}

export interface OnPushAstHelpers {
  readonly walk: (ts: TsModule, node: TsNode, visit: (n: TsNode) => void) => void
  readonly collectCalls: (ts: TsModule, root: TsNode) => readonly import("../../lang/ts").CallExpression[]
  readonly getCalleeName: (ts: TsModule, call: import("../../lang/ts").CallExpression) => string | undefined
  readonly getReceiverExpr: (ts: TsModule, call: import("../../lang/ts").CallExpression) => TsExpression | undefined
  readonly rootIdentName: (ts: TsModule, expr: TsExpression) => string | undefined
  readonly isEqualsAssign: (ts: TsModule, node: TsNode) => node is import("../../lang/ts").BinaryExpression
  readonly classNameOf: (cls: import("../../lang/ts").ClassDeclaration) => string
  readonly isOnPushComponent: (ts: TsModule, cls: import("../../lang/ts").ClassDeclaration) => boolean
}

export interface OnPushObligationItem {
  readonly ruleId: "angular/onpush-inplace-mutation-bailout"
  readonly kind: "onpush"
  readonly file: string
  readonly line: number
  readonly symbol: string
  readonly signalName: string
  readonly safe: boolean
  readonly onPushOps: readonly OnPushOp[]
  readonly detail: string
  readonly counterexample?: string
  readonly strategy?: string
}

const ARRAY_MUTATORS = new Set(["push", "pop", "splice", "shift", "unshift", "sort", "reverse"])
const MUTATE_IN_UPDATE_RE = /\.update\s*\(\s*(?:\([^)]*\)|\w+)\s*=>\s*\{[^}]*\.(?:push|pop|splice|shift|unshift|sort|reverse)\s*\(/

const isReactiveFieldText = (txt: string): boolean => txt.includes("@Input") || /\b(?:input|signal)\s*[<(.]/.test(txt)

const collectOnPushFields = (ts: TsModule, cls: import("../../lang/ts").ClassDeclaration): ReadonlySet<string> => {
  const names = cls.members
    .filter((m): m is import("../../lang/ts").PropertyDeclaration => ts.isPropertyDeclaration(m) && ts.isIdentifier(m.name))
    .filter((m) => isReactiveFieldText(m.getText()))
    .map((m) => (m.name as import("../../lang/ts").Identifier).text)
  return new Set(names)
}

const targetFromMutationExpr = (ts: TsModule, expr: TsExpression, fields: ReadonlySet<string>, helpers: OnPushAstHelpers): string | undefined => {
  const cur = unwrapExpr(ts, expr)
  const name = ts.isCallExpression(cur) ? helpers.rootIdentName(ts, cur.expression) : helpers.rootIdentName(ts, cur)
  return name !== undefined && fields.has(name) ? name : undefined
}

const isArrayMutatorCall = (ts: TsModule, call: import("../../lang/ts").CallExpression, helpers: OnPushAstHelpers): boolean =>
  ARRAY_MUTATORS.has(helpers.getCalleeName(ts, call) ?? "")

const receiverTarget = (ts: TsModule, call: import("../../lang/ts").CallExpression, fields: ReadonlySet<string>, helpers: OnPushAstHelpers): string | undefined => {
  const recv = helpers.getReceiverExpr(ts, call)
  return recv !== undefined ? targetFromMutationExpr(ts, recv, fields, helpers) : undefined
}

const mutTarget = (ts: TsModule, call: import("../../lang/ts").CallExpression, fields: ReadonlySet<string>, fallback: boolean, helpers: OnPushAstHelpers): string | undefined =>
  receiverTarget(ts, call, fields, helpers) ?? (fallback ? ([...fields][0] ?? "signal") : undefined)

const toMutatingArrayHit = (
  ts: TsModule,
  sf: TsSourceFile,
  call: import("../../lang/ts").CallExpression,
  fields: ReadonlySet<string>,
  fb: boolean,
  helpers: OnPushAstHelpers
): MutationHit | undefined => {
  const field = mutTarget(ts, call, fields, fb, helpers)
  return field !== undefined ? { field, line: lineOf(sf, call), op: `.${helpers.getCalleeName(ts, call) ?? ""}()` } : undefined
}

const mutatingArrayHit = (ts: TsModule, sf: TsSourceFile, method: TsNode, fields: ReadonlySet<string>, helpers: OnPushAstHelpers): MutationHit | undefined => {
  const fb = MUTATE_IN_UPDATE_RE.test(method.getText(sf))
  return helpers
    .collectCalls(ts, method)
    .filter((c) => isArrayMutatorCall(ts, c, helpers))
    .map((c) => toMutatingArrayHit(ts, sf, c, fields, fb, helpers))
    .find((h) => h !== undefined)
}

const assignmentBaseOf = (ts: TsModule, lhs: TsExpression): TsExpression | undefined => {
  const unwrapped = unwrapExpr(ts, lhs)
  return ts.isPropertyAccessExpression(unwrapped) || ts.isElementAccessExpression(unwrapped) ? unwrapped.expression : undefined
}

const toFieldAssignHit = (ts: TsModule, sf: TsSourceFile, n: TsNode, fields: ReadonlySet<string>, helpers: OnPushAstHelpers): MutationHit | undefined => {
  if (!helpers.isEqualsAssign(ts, n)) return undefined
  const base = assignmentBaseOf(ts, n.left)
  const field = base !== undefined ? targetFromMutationExpr(ts, base, fields, helpers) : undefined
  return field !== undefined ? { field, line: lineOf(sf, n), op: "property assignment" } : undefined
}

const fieldAssignHit = (ts: TsModule, sf: TsSourceFile, method: TsNode, fields: ReadonlySet<string>, helpers: OnPushAstHelpers): MutationHit | undefined => {
  let hit: MutationHit | undefined
  helpers.walk(ts, method, (n) => {
    if (hit === undefined) hit = toFieldAssignHit(ts, sf, n, fields, helpers)
  })
  return hit
}

const findInPlaceMutation = (ts: TsModule, sf: TsSourceFile, method: TsNode, fields: ReadonlySet<string>, helpers: OnPushAstHelpers): MutationHit | undefined =>
  mutatingArrayHit(ts, sf, method, fields, helpers) ?? fieldAssignHit(ts, sf, method, fields, helpers)

const replacesReference = (methodText: string, field: string): boolean =>
  new RegExp(`(?:${field}\\.set\\s*\\(\\s*[\\[{]|${field}\\s*=\\s*[\\[{]|${field}\\.update\\s*\\([^=]*=>\\s*(?:\\[|\\(\\s*\\{))`).test(methodText)

const toOnPushObligation = (
  ts: TsModule,
  sf: TsSourceFile,
  member: import("../../lang/ts").ClassElement,
  file: string,
  symbol: string,
  fields: ReadonlySet<string>,
  helpers: OnPushAstHelpers
): OnPushObligationItem | undefined => {
  const mText = member.getText(sf)
  const mut = findInPlaceMutation(ts, sf, member, fields, helpers)
  if (mut !== undefined && !replacesReference(mText, mut.field)) {
    return {
      ruleId: "angular/onpush-inplace-mutation-bailout",
      kind: "onpush",
      file,
      line: mut.line,
      symbol,
      signalName: mut.field,
      safe: false,
      onPushOps: extractOnPushOps(true, false),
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
        onPushOps: extractOnPushOps(mut !== undefined, true),
        detail: `OnPush component ${symbol} updates "${updatedField}" with a new reference.`,
      }
    : undefined
}

/** Extract OnPush in-place mutation bailout obligations from an Angular class declaration. */
export const extractOnPushObligationsWithHelpers = (
  ts: TsModule,
  sf: TsSourceFile,
  cls: import("../../lang/ts").ClassDeclaration,
  file: string,
  helpers: OnPushAstHelpers
): readonly OnPushObligationItem[] => {
  if (!helpers.isOnPushComponent(ts, cls)) return []
  const fields = collectOnPushFields(ts, cls)
  if (fields.size === 0) return []
  const symbol = helpers.classNameOf(cls)
  return cls.members
    .filter((m) => ts.isMethodDeclaration(m))
    .map((m) => toOnPushObligation(ts, sf, m, file, symbol, fields, helpers))
    .filter((ob): ob is OnPushObligationItem => ob !== undefined)
}
