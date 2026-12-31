// lemmascript-exempt(io-adapter): Raw-state mutation and derived-purity obligation helpers for Svelte 5 rune extraction.
import type { SvelteObligation } from "./extract"

type TS = typeof import("typescript")
type N = import("typescript").Node

export interface SvelteCheckUnit {
  readonly file: string
  readonly ts: TS
  readonly stateVars: ReadonlySet<string>
  readonly rawStateVars: ReadonlySet<string>
  readonly getLine: (node: N) => number
  readonly isFn: (ts: TS, node: N) => node is import("typescript").FunctionLikeDeclarationBase
  readonly writeOrMutTarget: (ts: TS, node: N, vars: ReadonlySet<string>) => string | undefined
  readonly inPlaceTarget: (ts: TS, node: N, vars: ReadonlySet<string>) => string | undefined
  readonly pushOb: (unit: Omit<SvelteObligation, "id">) => void
}

const isPropAccessName = (ts: TS, node: N): boolean => ts.isPropertyAccessExpression(node.parent) && node.parent.name === node
const isPropKeyName = (ts: TS, node: N): boolean => ts.isPropertyAssignment(node.parent) && node.parent.name === node
const isMemberOrPropName = (ts: TS, node: N): boolean => isPropAccessName(ts, node) || isPropKeyName(ts, node)
const isVarOrParamName = (ts: TS, node: N): boolean => (ts.isVariableDeclaration(node.parent) || ts.isParameter(node.parent)) && node.parent.name === node
const isBindingName = (ts: TS, node: N): boolean => ts.isBindingElement(node.parent) && (node.parent.name === node || node.parent.propertyName === node)

/** Return true when an identifier is a property name or declaration name rather than a variable read. */
export const isNonReadIdentPosition = (ts: TS, node: N): boolean => isMemberOrPropName(ts, node) || isVarOrParamName(ts, node) || isBindingName(ts, node)

/** Return true when a node is an identifier in a variable-read position. */
export const isReadIdent = (ts: TS, node: N): node is import("typescript").Identifier => ts.isIdentifier(node) && !isNonReadIdentPosition(ts, node)

const collectDerivedWrites = (unit: SvelteCheckUnit, body: N): { readonly name: string; readonly line: number }[] => {
  const writes: { readonly name: string; readonly line: number }[] = []
  const visit = (node: N): void => {
    if (node !== body && unit.isFn(unit.ts, node)) return
    const written = unit.writeOrMutTarget(unit.ts, node, unit.stateVars)
    if (written !== undefined) writes.push({ name: written, line: unit.getLine(node) })
    unit.ts.forEachChild(node, visit)
  }
  visit(body)
  return writes
}

const reportDerivedWrites = (unit: SvelteCheckUnit, call: import("typescript").CallExpression, writes: readonly { readonly name: string; readonly line: number }[]): void => {
  const first = writes[0]
  if (first === undefined)
    return unit.pushOb({
      ruleId: "svelte/derived-impure-write",
      file: unit.file,
      line: unit.getLine(call),
      status: "safe",
      subject: "$derived.by",
      message: "$derived.by evaluation performs zero $state writes.",
      detail: { kind: "derived-purity", writesCount: 0 },
    })
  unit.pushOb({
    ruleId: "svelte/derived-impure-write",
    file: unit.file,
    line: first.line,
    status: "violation",
    subject: first.name,
    message: `$derived.by mutates $state "${first.name}" during evaluation, which throws state_unsafe_mutation at runtime.`,
    counterexample: `$derived.by writes "${first.name}" at line ${first.line} (${writes.length} write(s)) -> !PureDerived(EvalDerivedOp(0, 1, ${writes.length})).`,
    detail: { kind: "derived-purity", writesCount: writes.length },
  })
}

/** Check `$derived.by(...)` callback for impure `$state` mutations. */
export const checkSvelteDerivedCall = (unit: SvelteCheckUnit, call: import("typescript").CallExpression): void => {
  const arg = call.arguments[0]
  if (arg !== undefined && unit.isFn(unit.ts, arg) && arg.body !== undefined) {
    reportDerivedWrites(unit, call, collectDerivedWrites(unit, arg.body))
  }
}

const isRawEqAssign = (ts: TS, node: N, rawVars: ReadonlySet<string>): node is import("typescript").BinaryExpression & { left: import("typescript").Identifier } =>
  ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(node.left) && rawVars.has(node.left.text)

const isFreshReassign = (ts: TS, node: N, rawVars: ReadonlySet<string>): string | undefined => {
  if (!isRawEqAssign(ts, node, rawVars)) return undefined
  return ts.isIdentifier(node.right) && node.right.text === node.left.text ? undefined : node.left.text
}

const pushRawOb = (unit: SvelteCheckUnit, name: string, line: number, isReassigned: boolean): void => {
  if (isReassigned)
    return unit.pushOb({
      ruleId: "svelte/state-raw-inplace-mutation",
      file: unit.file,
      line,
      status: "safe",
      subject: name,
      message: `$state.raw "${name}" is reassigned with a fresh reference.`,
      detail: { kind: "raw-mutation", freshRef: true },
    })
  unit.pushOb({
    ruleId: "svelte/state-raw-inplace-mutation",
    file: unit.file,
    line,
    status: "violation",
    subject: name,
    message: `$state.raw "${name}" is mutated in place without assigning a fresh reference, so Svelte 5 silently bails out of reactivity updates.`,
    counterexample: `$state.raw "${name}" mutated at line ${line} with same refId -> ShouldBailout(Ref(0), Ref(0)) == true.`,
    detail: { kind: "raw-mutation", freshRef: false },
  })
}

const recordRawNode = (unit: SvelteCheckUnit, node: N, mutations: Map<string, number>, reassigned: Set<string>): void => {
  const mut = unit.inPlaceTarget(unit.ts, node, unit.rawStateVars)
  if (mut !== undefined && !mutations.has(mut)) mutations.set(mut, unit.getLine(node))
  const fresh = isFreshReassign(unit.ts, node, unit.rawStateVars)
  if (fresh !== undefined) reassigned.add(fresh)
}

/** Check a block for in-place `$state.raw(...)` mutations lacking fresh-reference reassignment. */
export const checkSvelteRawBlock = (unit: SvelteCheckUnit, block: N): void => {
  if (unit.rawStateVars.size === 0) return
  const mutations = new Map<string, number>()
  const reassigned = new Set<string>()
  const visit = (node: N): void => {
    if (node !== block && unit.isFn(unit.ts, node)) return
    recordRawNode(unit, node, mutations, reassigned)
    unit.ts.forEachChild(node, visit)
  }
  visit(block)
  for (const [name, line] of mutations) pushRawOb(unit, name, line, reassigned.has(name))
}
