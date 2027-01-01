import type { TsStatement } from "../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import type { IrExpr, IrStmt } from "./types"

type Jump = "break" | "continue"
type Region = "loop" | "switch" | "label"
type Loop = Extract<IrStmt, { kind: "while" }>

export interface Transfer {
  readonly target: TransferTarget
  readonly jump: Jump
  readonly flag: string
}

export interface TransferTarget {
  readonly region: Region
  readonly labels: readonly string[]
  readonly parent: TransferTarget | undefined
  readonly flags: Map<Jump, Transfer>
}

export interface FlowScope {
  readonly target?: TransferTarget
  readonly deferred?: ReadonlySet<TransferTarget>
  readonly pending: Set<Transfer>
}

export const forkFlow = (scope: FlowScope): FlowScope => ({ ...scope, pending: new Set() })

export const enterRegion = (scope: FlowScope, region: Region, labels: readonly string[]): FlowScope & { readonly target: TransferTarget } => ({
  ...forkFlow(scope),
  target: { region, labels, parent: scope.target, flags: new Map() },
})

export const deferTransfers = (scope: FlowScope): FlowScope => {
  const deferred = new Set(scope.deferred)
  for (let target = scope.target; target; target = target.parent) deferred.add(target)
  return { ...forkFlow(scope), deferred }
}

const flagValue = (flag: string): IrExpr => ({ kind: "var", name: flag })
const bool = (value: boolean): IrExpr => ({ kind: "bool", value })
const not = (expr: IrExpr): IrExpr => ({ kind: "unop", op: "!", expr })
const setFlag = (target: string, value: boolean): IrStmt => ({ kind: "assign", target, value: bool(value) })

export const pendingCondition = (transfers: ReadonlySet<Transfer>): IrExpr | undefined => {
  const flags = [...transfers].map(({ flag }) => flagValue(flag))
  return flags.length === 0 ? undefined : flags.reduce((left, right) => ({ kind: "binop", op: "||", left, right }))
}

export const onNormalFlow = (transfers: ReadonlySet<Transfer>, body: readonly IrStmt[]): readonly IrStmt[] => {
  const pending = pendingCondition(transfers)
  return pending && body.length ? [{ kind: "if", cond: not(pending), thenBranch: body }] : body
}

export const unsupportedStatement = (stmt: TsStatement, ctx: ExprLowerCtx, reason: string): IrStmt => {
  ctx.addTrustNote({
    name: ctx.ts.SyntaxKind[stmt.kind],
    reason,
    line: ctx.lineOfPos(stmt.getStart()),
    filePath: ctx.filePath,
    kind: "unsupported-stmt",
  })
  return { kind: "expr", expr: { kind: "raw", code: "/* unsupported statement */ __Unlowerable__" } }
}

export const lowerTransfer = (
  stmt: import("../../lang/ts").BreakStatement | import("../../lang/ts").ContinueStatement,
  ctx: ExprLowerCtx,
  scope: FlowScope,
  fresh: (prefix: string) => string
): IrStmt => {
  const jump = ctx.ts.isBreakStatement(stmt) ? "break" : "continue"
  let nearestLoop: TransferTarget | undefined
  const label = stmt.label?.text
  for (let target = scope.target; target; target = target.parent) {
    if (target.region === "loop") nearestLoop ??= target
    if (label !== undefined ? !target.labels.includes(label) : target.region === "label" || (jump === "continue" && target.region !== "loop")) continue
    if (jump === "continue" && target.region !== "loop") break
    // Only a jump to the current loop can use the backend's native edge. A
    // crossing jump carries its destination until that region consumes it.
    if (target === nearestLoop && !scope.deferred?.has(target)) return { kind: jump }
    let transfer = target.flags.get(jump)
    if (transfer === undefined) {
      transfer = { target, jump, flag: fresh(jump === "break" ? "spBreak" : "spContinue") }
      target.flags.set(jump, transfer)
    }
    scope.pending.add(transfer)
    return setFlag(transfer.flag, true)
  }
  return unsupportedStatement(stmt, ctx, `${jump} has no valid ${label === undefined ? "enclosing target" : `target named "${label}"`}.`)
}

export const leaveRegion = (outer: FlowScope, inner: FlowScope & { readonly target: TransferTarget }, body: readonly IrStmt[]): readonly IrStmt[] => {
  const { target, pending } = inner
  for (const transfer of pending) if (transfer.target !== target) outer.pending.add(transfer)
  if (target.flags.size === 0 && (target.region !== "loop" || pending.size === 0)) return body

  const declarations: IrStmt[] = [...target.flags.values()].map(({ flag }) => ({
    kind: "varDecl",
    name: flag,
    type: { kind: "prim", name: "bool" },
    init: bool(false),
    mutable: true,
  }))
  if (target.region !== "loop") return [{ kind: "block", stmts: [...declarations, ...body] }]

  const loop = body.at(-1)
  if (loop?.kind !== "while") throw new Error("A loop transfer must end in a typed loop.")
  const backEdge = pendingCondition(pending)
  const exits = pendingCondition(new Set([...pending].filter((transfer) => transfer.target !== target || transfer.jump === "break")))
  const continued = target.flags.get("continue")
  // A crossing jump leaves each intermediate loop without taking its step.
  // At the destination, clear continue and take exactly its normal back edge.
  const lowered: Loop = {
    ...loop,
    invariants: [...(backEdge ? [not(backEdge)] : []), ...loop.invariants],
    body: [
      ...loop.body,
      ...(exits ? [{ kind: "if" as const, cond: exits, thenBranch: [{ kind: "break" as const }] }] : []),
      ...(continued ? [setFlag(continued.flag, false)] : []),
    ],
  }
  return [...declarations, ...body.slice(0, -1), lowered]
}
