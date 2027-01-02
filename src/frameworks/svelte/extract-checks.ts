// Raw-state mutation and derived-purity obligation helpers for Svelte 5 rune extraction.
import type { AsyncBoundaryBranchSpec, AsyncBoundaryOp, CleanupBranchSpec, CleanupOp, PurityBranchSpec, PurityOp } from "../../verify/symbolic-reactive"
import type { SvelteObligation } from "./extract"

type TS = typeof import("../../lang/ts")
type N = import("../../lang/ts").Node

export interface SvelteCheckUnit {
  readonly file: string
  readonly ts: TS
  readonly stateVars: ReadonlySet<string>
  readonly rawStateVars: ReadonlySet<string>
  readonly getLine: (node: N) => number
  readonly isFn: (ts: TS, node: N) => node is import("../../lang/ts").FunctionLikeDeclarationBase
  readonly writeOrMutTarget: (ts: TS, node: N, vars: ReadonlySet<string>) => string | undefined
  readonly inPlaceTarget: (ts: TS, node: N, vars: ReadonlySet<string>) => string | undefined
  readonly pushOb: (unit: Omit<SvelteObligation, "id">) => void
}

const isPropAccessName = (ts: TS, node: N): boolean => ts.isPropertyAccessExpression(node.parent) && node.parent.name === node
const isPropKeyName = (ts: TS, node: N): boolean => ts.isPropertyAssignment(node.parent) && node.parent.name === node
const isMemberOrPropName = (ts: TS, node: N): boolean => isPropAccessName(ts, node) || isPropKeyName(ts, node)
const isVarOrParamName = (ts: TS, node: N): boolean => (ts.isVariableDeclaration(node.parent) || ts.isParameter(node.parent)) && node.parent.name === node
const isBindingName = (ts: TS, node: N): boolean => ts.isBindingElement(node.parent) && (node.parent.name! === node || node.parent.propertyName === node)

/** Return true when an identifier is a property name or declaration name rather than a variable read. */
export const isNonReadIdentPosition = (ts: TS, node: N): boolean => isMemberOrPropName(ts, node) || isVarOrParamName(ts, node) || isBindingName(ts, node)

/** Return true when a node is an identifier in a variable-read position. */
export const isReadIdent = (ts: TS, node: N): node is import("../../lang/ts").Identifier => ts.isIdentifier(node) && !isNonReadIdentPosition(ts, node)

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

const puritySpec = (label: string, ws: readonly { readonly name: string; readonly line: number }[]): PurityBranchSpec => ({
  label,
  reads: 1,
  writes: ws.length,
  ...(ws[0] !== undefined ? { writeTarget: ws[0].name } : {}),
  ops: [{ kind: "read" }, ...ws.map((w): PurityOp => ({ kind: "write", target: w.name }))],
})

const collectDerivedBranches = (unit: SvelteCheckUnit, body: N): readonly PurityBranchSpec[] => {
  const out: PurityBranchSpec[] = []
  const visit = (node: N): void => {
    if (node !== body && unit.isFn(unit.ts, node)) return
    if (unit.ts.isIfStatement(node)) {
      const lbl = node.expression.getText().trim() || "if"
      out.push(puritySpec(lbl, collectDerivedWrites(unit, node.thenStatement)))
      out.push(
        node.elseStatement !== undefined
          ? puritySpec(`else (${lbl})`, collectDerivedWrites(unit, node.elseStatement))
          : { label: `fallthrough (${lbl})`, reads: 1, writes: 0, ops: [{ kind: "read" }] }
      )
      return
    }
    if (unit.ts.isSwitchStatement(node)) {
      for (const cl of node.caseBlock.clauses) {
        const lbl = unit.ts.isCaseClause(cl) ? `case ${cl.expression.getText().trim()}` : "default"
        out.push(
          puritySpec(
            lbl,
            cl.statements.flatMap((st) => collectDerivedWrites(unit, st))
          )
        )
      }
      return
    }
    if (unit.ts.isTryStatement(node)) {
      out.push(puritySpec("try", collectDerivedWrites(unit, node.tryBlock)))
      if (node.catchClause !== undefined) out.push(puritySpec("catch", collectDerivedWrites(unit, node.catchClause.block)))
      if (node.finallyBlock !== undefined) out.push(puritySpec("finally", collectDerivedWrites(unit, node.finallyBlock)))
      return
    }
    unit.ts.forEachChild(node, visit)
  }
  visit(body)
  if (out.length === 0) out.push(puritySpec("$derived.by", collectDerivedWrites(unit, body)))
  return out
}

const reportDerivedWrites = (
  unit: SvelteCheckUnit,
  call: import("../../lang/ts").CallExpression,
  writes: readonly { readonly name: string; readonly line: number }[],
  branches: readonly PurityBranchSpec[]
): void => {
  const first = writes[0]
  if (first === undefined)
    return unit.pushOb({
      ruleId: "svelte/derived-impure-write",
      file: unit.file,
      line: unit.getLine(call),
      status: "safe",
      subject: "$derived.by",
      message: "$derived.by evaluation performs zero $state writes.",
      detail: { kind: "derived-purity", writesCount: 0, branches },
    })
  unit.pushOb({
    ruleId: "svelte/derived-impure-write",
    file: unit.file,
    line: first.line,
    status: "violation",
    subject: first.name,
    message: `$derived.by mutates $state "${first.name}" during evaluation, which throws state_unsafe_mutation at runtime.`,
    counterexample: `$derived.by writes "${first.name}" at line ${first.line} (${writes.length} write(s)) during evaluation, which throws state_unsafe_mutation.`,
    detail: { kind: "derived-purity", writesCount: writes.length, branches },
  })
}

/** Check `$derived.by(...)` callback for impure `$state` mutations. */
export const checkSvelteDerivedCall = (unit: SvelteCheckUnit, call: import("../../lang/ts").CallExpression): void => {
  const arg = call.arguments[0]
  if (arg !== undefined && unit.isFn(unit.ts, arg) && arg.body !== undefined) {
    reportDerivedWrites(unit, call, collectDerivedWrites(unit, arg.body), collectDerivedBranches(unit, arg.body))
  }
}

const isRawEqAssign = (ts: TS, node: N, rawVars: ReadonlySet<string>): node is import("../../lang/ts").BinaryExpression & { left: import("../../lang/ts").Identifier } =>
  ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(node.left) && rawVars.has(node.left.text)

const isFreshReassign = (ts: TS, node: N, rawVars: ReadonlySet<string>): string | undefined => {
  if (!isRawEqAssign(ts, node, rawVars)) return undefined
  return ts.isIdentifier(node.right) && node.right.text === node.left.text ? undefined : node.left.text
}

export type RawWriteOp = "in-place" | "fresh-ref"

const pushRawOb = (unit: SvelteCheckUnit, name: string, line: number, ops: readonly RawWriteOp[]): void => {
  const isReassigned = ops.includes("fresh-ref")
  if (isReassigned)
    return unit.pushOb({
      ruleId: "svelte/state-raw-inplace-mutation",
      file: unit.file,
      line,
      status: "safe",
      subject: name,
      message: `$state.raw "${name}" is reassigned with a fresh reference.`,
      detail: { kind: "raw-mutation", freshRef: true, ops },
    })
  unit.pushOb({
    ruleId: "svelte/state-raw-inplace-mutation",
    file: unit.file,
    line,
    status: "violation",
    subject: name,
    message: `$state.raw "${name}" is mutated in place without assigning a fresh reference, so Svelte 5 silently bails out of reactivity updates.`,
    counterexample: `$state.raw "${name}" is mutated in place at line ${line} keeping the same object reference, so Svelte 5 skips reactivity updates.`,
    detail: { kind: "raw-mutation", freshRef: false, ops },
  })
}

const pushOp = (map: Map<string, RawWriteOp[]>, name: string, op: RawWriteOp): void => {
  const list = map.get(name)
  if (list !== undefined) list.push(op)
  else map.set(name, [op])
}

const recordRawNode = (unit: SvelteCheckUnit, node: N, mutations: Map<string, number>, opsByVar: Map<string, RawWriteOp[]>): void => {
  const mut = unit.inPlaceTarget(unit.ts, node, unit.rawStateVars)
  if (mut !== undefined) {
    if (!mutations.has(mut)) mutations.set(mut, unit.getLine(node))
    pushOp(opsByVar, mut, "in-place")
  }
  const fresh = isFreshReassign(unit.ts, node, unit.rawStateVars)
  if (fresh !== undefined) pushOp(opsByVar, fresh, "fresh-ref")
}

/** Check a block for in-place `$state.raw(...)` mutations lacking fresh-reference reassignment. */
export const checkSvelteRawBlock = (unit: SvelteCheckUnit, block: N): void => {
  if (unit.rawStateVars.size === 0) return
  const mutations = new Map<string, number>()
  const opsByVar = new Map<string, RawWriteOp[]>()
  const visit = (node: N): void => {
    if (node !== block && unit.isFn(unit.ts, node)) return
    recordRawNode(unit, node, mutations, opsByVar)
    unit.ts.forEachChild(node, visit)
  }
  visit(block)
  for (const [name, line] of mutations) pushRawOb(unit, name, line, opsByVar.get(name) ?? ["in-place"])
}

const hasLocalNode = (ts: TS, root: N, pred: (n: N) => boolean): boolean => {
  let found = false
  const visit = (n: N): void => {
    if (found) return
    if (pred(n)) {
      found = true
      return
    }
    if (n !== root && (ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isFunctionDeclaration(n))) return
    ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}

const cleanupOpsFor = (acquires: boolean, disposes: boolean, isAsync: boolean): readonly CleanupOp[] => {
  const ops: CleanupOp[] = []
  if (acquires) ops.push("acquire")
  if (isAsync) ops.push("await")
  if (disposes) ops.push("dispose")
  return ops
}

/** Extract real acquire/dispose branches across if, try/catch/finally, and early return inside `$effect`. */
export const collectSvelteCleanupBranches = (ts: TS, body: N, isAsync: boolean, hasResource: (n: N) => boolean, hasReturnExpr: (n: N) => boolean): readonly CleanupBranchSpec[] => {
  const out: CleanupBranchSpec[] = []
  const stmts: readonly N[] = ts.isBlock(body) ? body.statements : [body]
  let priorAcq = false
  const push = (label: string, n: N): void => {
    const acquires = priorAcq || hasResource(n)
    const disposes = hasReturnExpr(n)
    const disp = disposes || isAsync
    out.push({ label, acquires, disposes: disp, afterAwait: isAsync, ops: cleanupOpsFor(acquires, disp, isAsync) })
  }
  for (const st of stmts) {
    if (ts.isIfStatement(st)) {
      const lbl = st.expression.getText().trim() || "if"
      push(lbl, st.thenStatement)
      if (st.elseStatement !== undefined) push(`else (${lbl})`, st.elseStatement)
      else if (hasLocalNode(ts, st.thenStatement, (n) => ts.isReturnStatement(n))) {
        const acquires = priorAcq || hasResource(body)
        const disposes = hasReturnExpr(body)
        out.push({ label: `fallthrough (${lbl})`, acquires, disposes, afterAwait: isAsync, ops: cleanupOpsFor(acquires, disposes, isAsync) })
      }
    } else if (ts.isTryStatement(st)) {
      push("try", st.tryBlock)
      if (st.catchClause !== undefined) push("catch", st.catchClause.block)
      if (st.finallyBlock !== undefined) push("finally", st.finallyBlock)
    } else if (hasResource(st)) {
      priorAcq = true
    }
  }
  if (out.length === 0) {
    const acquires = hasResource(body)
    const disposes = hasReturnExpr(body)
    out.push({ label: "effect", acquires, disposes, afterAwait: isAsync, ops: cleanupOpsFor(acquires, disposes, isAsync) })
  }
  return out
}

/** Extract real pre/post-await branches across if, try/catch/finally, and early return inside async `$effect`. */
export const collectSvelteAsyncBranches = (
  ts: TS,
  body: N,
  label: string,
  scanBranch: (n: N, afterAwait: boolean) => { readonly pre: number; readonly post: number; readonly postCleanup: boolean; readonly ops: readonly AsyncBoundaryOp[] }
): readonly AsyncBoundaryBranchSpec[] => {
  const out: AsyncBoundaryBranchSpec[] = []
  const stmts: readonly N[] = ts.isBlock(body) ? body.statements : [body]
  let seenAwait = false
  const push = (lbl: string, n: N, after: boolean): void => {
    const r = scanBranch(n, after)
    out.push({ label: lbl, preAwaitReads: r.pre, postAwaitReads: r.post, postAwaitCleanup: r.postCleanup, ops: r.ops })
  }
  for (const st of stmts) {
    if (ts.isIfStatement(st)) {
      const lbl = st.expression.getText().trim() || "if"
      push(lbl, st.thenStatement, seenAwait)
      if (st.elseStatement !== undefined) push(`else (${lbl})`, st.elseStatement, seenAwait)
      else if (hasLocalNode(ts, st.thenStatement, (n) => ts.isReturnStatement(n)) && !seenAwait) {
        out.push({ label: `fallthrough (${lbl})`, preAwaitReads: 0, postAwaitReads: 0, postAwaitCleanup: false, ops: [] })
      }
      if (hasLocalNode(ts, st, (n) => ts.isAwaitExpression(n))) seenAwait = true
    } else if (ts.isTryStatement(st)) {
      push("try", st.tryBlock, seenAwait)
      if (st.catchClause !== undefined) push("catch", st.catchClause.block, seenAwait || hasLocalNode(ts, st.tryBlock, (n) => ts.isAwaitExpression(n)))
      if (st.finallyBlock !== undefined) push("finally", st.finallyBlock, seenAwait || hasLocalNode(ts, st.tryBlock, (n) => ts.isAwaitExpression(n)))
      if (hasLocalNode(ts, st.tryBlock, (n) => ts.isAwaitExpression(n))) seenAwait = true
    } else {
      if (seenAwait) {
        const r = scanBranch(st, true)
        if (r.post > 0 || r.postCleanup) push(`${label} (post-await)`, st, true)
      }
      if (hasLocalNode(ts, st, (n) => ts.isAwaitExpression(n))) seenAwait = true
    }
  }
  if (out.length === 0) push(label, body, false)
  return out
}
