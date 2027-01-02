import { mapAsync } from "../../lang/ts/async"
import { mapOperands, renameCallBody } from "./reference-call-ir"
import type { IrType, IrStmt, IrExpr, IrCallFrame } from "./types"

export interface FrameCapture {
  readonly reads: Map<string, IrType>
  readonly writes: Set<string>
  readonly locals: Set<string>
}

// Give corresponding parameters and local bindings the same lexical names.
// Fresh object IDs must NOT become the same ID at different call sites. Pass
// every allocation as a mathematical integer argument. The frame method is
// then checked under the stronger obligation of arbitrary identity values.
export const bindFrame = async (frame: IrCallFrame, stmts: readonly IrStmt[], captured: FrameCapture, reserved: ReadonlySet<string>, bigint: boolean) => {
  const { reads, writes } = captured
  let serial = 0
  const fresh = () => {
    let name: string
    do name = "spFrameLocal" + ++serial
    while (reserved.has(name))
    return name
  }
  const names = new Map([...reads.keys()].map((key) => [key, fresh()]))
  const param = (name: string) => names.get(name)!
  const alias = frame.mapAlias
  const mapAlias = alias && {
    ...alias,
    owner: param(alias.owner),
    ownerId: param(alias.ownerId),
    input: param(alias.input),
    inputId: param(alias.inputId),
    resultId: param(alias.resultId),
  }
  const rename: IrCallFrame = { ...frame, args: frame.args.map(param), slot: param(frame.slot), ready: param(frame.ready), ...(mapAlias ? { mapAlias } : {}) }
  const mapped: FrameCapture = { reads: new Map([...reads].map(([k, t]) => [param(k), t])), writes: new Set([...writes].map(param)), locals: new Set() }
  const ids = new Map<number, string>()
  const lift = async (expr: IrExpr): Promise<IrExpr> => {
    if (expr.kind === "int" && expr.allocationTag) {
      let name = ids.get(expr.value)
      if (!name) {
        name = fresh()
        ids.set(expr.value, name)
        mapped.reads.set(name, { kind: "prim", name: "int", mathematical: true })
      }
      return { kind: "var", name }
    }
    return await mapOperands(expr, lift)
  }
  const replace = async (s: IrStmt): Promise<IrStmt> => {
    switch (s.kind) {
      case "block":
        return { ...s, stmts: await mapAsync(s.stmts, replace) }
      case "expr":
      case "assert":
        return { ...s, expr: await lift(s.expr) }
      case "varDecl":
        return s.init ? { ...s, init: await lift(s.init) } : s
      case "assign":
        return { ...s, value: await lift(s.value), ...(s.index ? { index: await lift(s.index) } : {}) }
      case "if":
        return { ...s, cond: await lift(s.cond), thenBranch: await mapAsync(s.thenBranch, replace), ...(s.elseBranch ? { elseBranch: await mapAsync(s.elseBranch, replace) } : {}) }
      default:
        return s
    }
  }
  const code = await mapAsync(await renameCallBody(stmts, names, fresh, bigint ? "bigint" : "number"), replace)
  return { code, mapped, frame: rename, args: [...reads.keys(), ...ids.keys()].join(", "), lhs: [...writes].join(", ") }
}
