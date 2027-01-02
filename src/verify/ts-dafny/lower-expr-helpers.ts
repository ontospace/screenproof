import { callbackContext, presentSlot, slotPayload } from "./lower-array-presence"
import { ownSlot } from "./slot-layout"
// Helper functions for emitting compact IR snippets, variable substitution, and sound filter lowering.
import type { TsExpression } from "./../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { substExprDeep } from "./lower-soundness"
import type { IrExpr, IrFunction, IrParam, IrType, TrustBoundaryNote } from "./types"

const ALLOWED_FILTER_CALLS = new Set([
  "SpUtf16MaybeStringEq",
  "SpUtf16StringEq",
  "SpUtf16StringOrder",
  "MathMin",
  "MathMax",
  "MathAbs",
  "MathFloor",
  "MathCeil",
  "MathTrunc",
  "MathRound",
  "MathSign",
  "MathSignReal",
  "IntPow",
  "JsMod",
  "StrStartsWith",
  "StrStartsWithAt",
  "StrEndsWith",
  "StrEndsWithAt",
  "StrIncludes",
  "StrIndexOf",
  "StrIndexOfClamp",
  "StrTrim",
  "StrTrimLeft",
  "StrTrimRight",
  "StrSlice",
  "StrSubstring",
  "StrCharAt",
  "StrPadStart",
  "StrPadEnd",
  "StrJoin",
  "StrJoinSlots",
  "SpReadSlot",
  "SpReadSlots",
  "IntToString",
  "BoolToString",
  "SeqIncludes",
  "SeqIndexOf",
  "SeqIndexOfClamp",
  "SeqLastIndexOf",
  "SeqSlice",
  "SeqReverse",
  "SeqAt",
  "SeqAtOption",
  "MapGet",
  "MapGetOption",
  "Some",
  "OptionIsSome",
  "OptionGetOr",
  "IsSafeInt",
])

export const isSafeFilterBody = (e: IrExpr, isPureCall?: (name: string) => unknown): boolean => {
  switch (e.kind) {
    case "int":
    case "real":
    case "bool":
    case "string":
    case "null":
    case "var":
      return true
    case "unop":
      return isSafeFilterBody(e.expr, isPureCall)
    case "binop":
      return isSafeFilterBody(e.left, isPureCall) && isSafeFilterBody(e.right, isPureCall)
    case "ternary":
      return isSafeFilterBody(e.cond, isPureCall) && isSafeFilterBody(e.thenExpr, isPureCall) && isSafeFilterBody(e.elseExpr, isPureCall)
    case "field":
    case "isVariant":
    case "len":
      return isSafeFilterBody(e.target, isPureCall)
    case "index":
      return isSafeFilterBody(e.target, isPureCall) && isSafeFilterBody(e.index, isPureCall)
    case "call":
      return (ALLOWED_FILTER_CALLS.has(e.name) || isPureCall?.(e.name) !== undefined) && e.args.every((a) => isSafeFilterBody(a, isPureCall))
    case "seq":
    case "set":
    case "tuple":
      return e.elems.every((el) => isSafeFilterBody(el, isPureCall))
    case "quant":
      return isSafeFilterBody(e.body, isPureCall)
    default:
      return false
  }
}

export const collectFreeVars = (e: IrExpr, bound: ReadonlySet<string>, out: Set<string>): void => {
  switch (e.kind) {
    case "var":
      if (!bound.has(e.name)) out.add(e.name)
      return
    case "unop":
      collectFreeVars(e.expr, bound, out)
      return
    case "binop":
      collectFreeVars(e.left, bound, out)
      collectFreeVars(e.right, bound, out)
      return
    case "ternary":
      collectFreeVars(e.cond, bound, out)
      collectFreeVars(e.thenExpr, bound, out)
      collectFreeVars(e.elseExpr, bound, out)
      return
    case "field":
    case "isVariant":
    case "len":
      collectFreeVars(e.target, bound, out)
      return
    case "index":
      collectFreeVars(e.target, bound, out)
      collectFreeVars(e.index, bound, out)
      return
    case "call":
      for (const a of e.args) collectFreeVars(a, bound, out)
      return
    case "seq":
    case "set":
    case "tuple":
      for (const el of e.elems) collectFreeVars(el, bound, out)
      return
    case "quant": {
      const next = new Set(bound)
      for (const v of e.vars) next.add(v.name)
      collectFreeVars(e.body, next, out)
      return
    }
    default:
      return
  }
}

export const inferSeqElemType = (target: IrExpr, ctx: ExprLowerCtx): IrType | undefined => {
  if (target.kind === "var") {
    const t = ctx.irVarTypes?.get(target.name)
    return t?.kind === "seq" ? t.elem : undefined
  }
  if (target.kind === "field" && target.target.kind === "var") {
    const owner = ctx.irVarTypes?.get(target.target.name)
    if (owner?.kind === "named") {
      const decl = ctx.typeDecls?.get(owner.name)
      if (decl?.kind === "record") {
        const f = decl.fields.find((fl) => fl.name === target.field)
        return f?.type.kind === "seq" ? f.type.elem : undefined
      }
    }
  }
  if (target.kind === "seq" && target.elems.length > 0) {
    const k0 = target.elems[0]!.kind
    if ((k0 === "int" || k0 === "real" || k0 === "bool" || k0 === "string") && target.elems.every((el) => el.kind === k0)) {
      return { kind: "prim", name: k0 }
    }
  }
  if (
    target.kind === "call" &&
    (target.name === "SeqSlice" ||
      target.name === "SeqTake" ||
      target.name === "SeqDrop" ||
      target.name === "SeqReverse" ||
      target.name === "SeqConcat" ||
      target.name.startsWith("spFilter_"))
  ) {
    return target.args[0] !== undefined ? inferSeqElemType(target.args[0], ctx) : undefined
  }
  if (target.kind === "binop" && target.op === "+") {
    return inferSeqElemType(target.left, ctx) ?? inferSeqElemType(target.right, ctx)
  }
  return undefined
}

/** Lower a pure `arr.filter(x => cond)` call to a verified recursive Dafny helper function. */
export const lowerFilterCall = async (
  node: import("../../lang/ts").CallExpression,
  target: IrExpr,
  ctx: ExprLowerCtx,
  lowerExpr: (expr: TsExpression, c: ExprLowerCtx) => IrExpr | Promise<IrExpr>
): Promise<IrExpr | undefined> => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 1) return undefined
  const cb = node.arguments[0]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (cb.parameters.length !== 1) return undefined
  const param = cb.parameters[0]!
  if (!ts.isIdentifier(param.name) || param.dotDotDotToken !== undefined) return undefined
  const bodyNode = ts.isBlock(cb.body) ? (cb.body.statements.length === 1 && ts.isReturnStatement(cb.body.statements[0]!) ? cb.body.statements[0]!.expression : undefined) : cb.body
  if (bodyNode === undefined) return undefined
  const elemType = inferSeqElemType(target, ctx)
  if (elemType === undefined || elemType.kind === "unknown" || (elemType.kind === "prim" && elemType.name === "unit")) return undefined

  const paramName = param.name.text
  const predTrust: TrustBoundaryNote[] = []
  const guarded = ctx.typeEnv?.slotValues === true
  if (guarded && (elemType.kind !== "option" || !elemType.holeOnly)) return
  const valueType = elemType.kind === "option" && elemType.holeOnly ? elemType.inner : elemType
  const predCtx: ExprLowerCtx = {
    ...callbackContext(ctx, paramName, valueType),
    addTrustNote: (n) => {
      predTrust.push(n)
    },
  }
  const bodyIr = await lowerExpr(bodyNode, predCtx)
  if (predTrust.length > 0 || !isSafeFilterBody(bodyIr, ctx.isPureCall)) return undefined

  const freeSet = new Set<string>()
  collectFreeVars(bodyIr, new Set([paramName]), freeSet)
  const capturedParams: IrParam[] = []
  const capturedArgs: IrExpr[] = []
  for (const fv of freeSet) {
    if (ctx.constNames.has(fv)) continue
    const fType = ctx.irVarTypes?.get(fv)
    if (fType === undefined || fType.kind === "unknown" || (fType.kind === "prim" && fType.name === "unit")) return undefined
    capturedParams.push({ name: fv, type: fType })
    capturedArgs.push({ kind: "var", name: fv })
  }

  const fnName = ctx.freshTemp ? ctx.freshTemp("spFilter") : "spFilter_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const kName = ctx.freshTemp ? ctx.freshTemp("spK") : "spK"
  const seqType: IrType = { kind: "seq", elem: elemType }
  const sVar: IrExpr = { kind: "var", name: sName }
  const headExpr: IrExpr = { kind: "index", target: sVar, index: { kind: "int", value: 0 } }
  const predicate = (slot: IrExpr): IrExpr => {
    const value = guarded ? slotPayload(slot) : slot
    const test = substExprDeep(bodyIr, new Map([[paramName, value]]))
    if (slot.kind !== "index") return test
    return { kind: "binop", op: "&&", left: guarded ? presentSlot(slot) : ownSlot(slot.target, slot.index, false), right: test }
  }
  const predHead = predicate(headExpr)
  const predResultAtK = predicate({ kind: "index", target: { kind: "result" }, index: { kind: "var", name: kName } })
  ctx.usePrelude("SeqDrop")
  const recArgs: IrExpr[] = [{ kind: "call", name: "SeqDrop", args: [sVar, { kind: "int", value: 1 }] }, ...capturedArgs]
  const recCall: IrExpr = { kind: "call", name: fnName, args: recArgs }

  const helperRequires: IrExpr[] = []
  const resultElemGuards: IrExpr[] = []
  const reqK = ctx.freshTemp ? ctx.freshTemp("spReqK") : "spReqK"
  const collectCalleeRequires = (e: IrExpr, guard?: IrExpr): void => {
    if (e.kind === "call" && ctx.isPureCall) {
      const callee = ctx.isPureCall(e.name)
      if (callee && callee.requires.length > 0 && callee.params.length === e.args.length) {
        const argMap = new Map(callee.params.map((p, idx) => [p.name, e.args[idx]!]))
        const slotAtReq: IrExpr = { kind: "index", target: sVar, index: { kind: "var", name: reqK } }
        const valueAtReq = guarded ? slotPayload(slotAtReq) : slotAtReq
        const slotAtRes: IrExpr = { kind: "index", target: { kind: "result" }, index: { kind: "var", name: kName } }
        const valueAtRes = guarded ? slotPayload(slotAtRes) : slotAtRes
        for (const req of callee.requires) {
          const inst = substExprDeep(req, argMap)
          const free = new Set<string>()
          collectFreeVars(inst, new Set(), free)
          const body = free.has(paramName) ? substExprDeep(inst, new Map([[paramName, valueAtReq]])) : inst
          const guardedBody = guard ? { kind: "binop" as const, op: "==>" as const, left: guard, right: body } : body
          if (free.has(paramName)) {
            const elemGuard = guarded ? presentSlot(slotAtReq) : ownSlot(sVar, { kind: "var", name: reqK }, false)
            const resBody = substExprDeep(inst, new Map([[paramName, valueAtRes]]))
            resultElemGuards.push(guard ? { kind: "binop", op: "==>", left: substExprDeep(guard, new Map([[paramName, valueAtRes]])), right: resBody } : resBody)
            helperRequires.push({
              kind: "quant",
              quantifier: "forall",
              vars: [{ name: reqK, type: { kind: "prim", name: "nat" } }],
              body: {
                kind: "binop",
                op: "==>",
                left: { kind: "binop", op: "&&", left: { kind: "binop", op: "<", left: { kind: "var", name: reqK }, right: { kind: "len", target: sVar } }, right: elemGuard },
                right: guardedBody,
              },
            })
          } else {
            helperRequires.push(guardedBody)
          }
        }
      }
      for (const a of e.args) collectCalleeRequires(a, guard)
    } else if (e.kind === "binop" && e.op === "&&") {
      collectCalleeRequires(e.left, guard)
      collectCalleeRequires(e.right, guard ? { kind: "binop", op: "&&", left: guard, right: e.left } : e.left)
    } else if (e.kind === "binop" && e.op === "||") {
      collectCalleeRequires(e.left, guard)
      const notLeft: IrExpr = { kind: "unop", op: "!", expr: e.left }
      collectCalleeRequires(e.right, guard ? { kind: "binop", op: "&&", left: guard, right: notLeft } : notLeft)
    } else if (e.kind === "unop") collectCalleeRequires(e.expr, guard)
    else if (e.kind === "ternary") {
      collectCalleeRequires(e.cond, guard)
      collectCalleeRequires(e.thenExpr, guard ? { kind: "binop", op: "&&", left: guard, right: e.cond } : e.cond)
      const notCond: IrExpr = { kind: "unop", op: "!", expr: e.cond }
      collectCalleeRequires(e.elseExpr, guard ? { kind: "binop", op: "&&", left: guard, right: notCond } : notCond)
    } else if (e.kind === "field" || e.kind === "isVariant" || e.kind === "len") collectCalleeRequires(e.target, guard)
    else if (e.kind === "index") {
      collectCalleeRequires(e.target, guard)
      collectCalleeRequires(e.index, guard)
    }
  }
  collectCalleeRequires(bodyIr)
  const resGuard = resultElemGuards.reduce<IrExpr | undefined>((acc, cur) => (acc ? { kind: "binop", op: "&&", left: acc, right: cur } : cur), undefined)
  const predPost = resGuard
    ? {
        kind: "binop" as const,
        op: "&&" as const,
        left: predResultAtK.kind === "binop" && predResultAtK.op === "&&" ? { kind: "binop" as const, op: "&&" as const, left: predResultAtK.left, right: resGuard } : resGuard,
        right: predResultAtK.kind === "binop" && predResultAtK.op === "&&" ? predResultAtK.right : predResultAtK,
      }
    : predResultAtK
  const helper: IrFunction = {
    name: fnName,
    dafnyName: fnName,
    params: [{ name: sName, type: seqType }, ...capturedParams],
    returnType: seqType,
    typeParams: [],
    isMethod: false,
    isPure: true,
    isExtern: false,
    isRecursive: true,
    requires: helperRequires,
    ensures: [
      { kind: "binop", op: "<=", left: { kind: "len", target: { kind: "result" } }, right: { kind: "len", target: sVar } },
      {
        kind: "quant",
        quantifier: "forall",
        vars: [{ name: kName, type: { kind: "prim", name: "nat" } }],
        body: {
          kind: "binop",
          op: "==>",
          left: { kind: "binop", op: "<", left: { kind: "var", name: kName }, right: { kind: "len", target: { kind: "result" } } },
          right: predPost,
        },
      },
    ],
    decreases: [{ kind: "len", target: sVar }],
    body: [],
    bodyExpr: {
      kind: "ternary",
      cond: { kind: "binop", op: "==", left: { kind: "len", target: sVar }, right: { kind: "int", value: 0 } },
      thenExpr: { kind: "seq", elems: [] },
      elseExpr: {
        kind: "ternary",
        cond: predHead,
        thenExpr: { kind: "binop", op: "+", left: { kind: "seq", elems: [headExpr] }, right: recCall },
        elseExpr: recCall,
      },
    },
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    hasContracts: false,
    trustNotes: [],
    usesPrelude: false,
  }
  ctx.registerHelper(helper)
  return { kind: "call", name: fnName, args: [target, ...capturedArgs] }
}

export const replaceVarInExpr = (expr: IrExpr, name: string, replacement: IrExpr): IrExpr => {
  switch (expr.kind) {
    case "var":
      return expr.name === name ? replacement : expr
    case "binop":
      return { ...expr, left: replaceVarInExpr(expr.left, name, replacement), right: replaceVarInExpr(expr.right, name, replacement) }
    case "unop":
      return { ...expr, expr: replaceVarInExpr(expr.expr, name, replacement) }
    case "ternary":
      return {
        ...expr,
        cond: replaceVarInExpr(expr.cond, name, replacement),
        thenExpr: replaceVarInExpr(expr.thenExpr, name, replacement),
        elseExpr: replaceVarInExpr(expr.elseExpr, name, replacement),
      }
    case "call":
      return { ...expr, args: expr.args.map((a) => replaceVarInExpr(a, name, replacement)) }
    case "index":
      return { ...expr, target: replaceVarInExpr(expr.target, name, replacement), index: replaceVarInExpr(expr.index, name, replacement) }
    case "field":
      return { ...expr, target: replaceVarInExpr(expr.target, name, replacement) }
    case "isVariant":
    case "len":
      return { ...expr, target: replaceVarInExpr(expr.target, name, replacement) }
    case "quant":
      return expr.vars.some((v) => v.name === name) ? expr : { ...expr, body: replaceVarInExpr(expr.body, name, replacement) }
    default:
      return expr
  }
}

export const emitMiniExpr = (e: IrExpr): string => {
  switch (e.kind) {
    case "var":
      return e.name
    case "int":
      return e.raw ?? String(e.value)
    case "real":
      return e.raw ?? (Number.isInteger(e.value) ? `${e.value}.0` : String(e.value))
    case "bool":
      return e.value ? "true" : "false"
    case "string":
      return JSON.stringify(e.value)
    case "len":
      return `|${emitMiniExpr(e.target)}|`
    case "index":
      return `${emitMiniExpr(e.target)}[${emitMiniExpr(e.index)}]`
    case "field":
      return `${emitMiniExpr(e.target)}.${e.field}`
    case "call":
      return `${e.name}(${e.args.map(emitMiniExpr).join(", ")})`
    case "binop":
      return `(${emitMiniExpr(e.left)} ${e.op} ${emitMiniExpr(e.right)})`
    case "unop":
      return `${e.op}(${emitMiniExpr(e.expr)})`
    case "raw":
      return e.code
    default:
      return "__Unlowerable__"
  }
}
