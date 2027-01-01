// Sound recursive helper lowering for array higher-order methods: reduce, find, findIndex, flatMap.
import type { TsExpression } from "./../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { collectFreeVars, inferSeqElemType, isSafeFilterBody } from "./lower-expr-helpers"
import { inferExprType } from "./lower-expr-types"
import { substExprDeep } from "./lower-soundness"
import { irTypeToClass } from "./lower-types"
import type { IrExpr, IrFunction, IrParam, IrType, TrustBoundaryNote } from "./types"

type LowerExprFn = (expr: TsExpression, c: ExprLowerCtx) => IrExpr

const extractSingleExprBody = (ctx: ExprLowerCtx, cb: import("typescript").ArrowFunction | import("typescript").FunctionExpression): TsExpression | undefined => {
  const { ts } = ctx
  if (!ts.isBlock(cb.body)) return cb.body
  return cb.body.statements.length === 1 && ts.isReturnStatement(cb.body.statements[0]!) ? cb.body.statements[0]!.expression : undefined
}

const isConcreteType = (t: IrType | undefined): t is IrType => t !== undefined && t.kind !== "unknown" && !(t.kind === "prim" && t.name === "unit")

const captureFreeVars = (bodyIr: IrExpr, boundNames: readonly string[], ctx: ExprLowerCtx): { readonly params: IrParam[]; readonly args: IrExpr[] } | undefined => {
  const freeSet = new Set<string>()
  collectFreeVars(bodyIr, new Set(boundNames), freeSet)
  const params: IrParam[] = []
  const args: IrExpr[] = []
  for (const fv of freeSet) {
    if (ctx.constNames.has(fv)) continue
    const fType = ctx.irVarTypes?.get(fv)
    if (!isConcreteType(fType)) return undefined
    params.push({ name: fv, type: fType })
    args.push({ kind: "var", name: fv })
  }
  return { params, args }
}

const makePredCtx = (ctx: ExprLowerCtx, bindings: readonly { readonly name: string; readonly type: IrType }[], trustOut: TrustBoundaryNote[]): ExprLowerCtx => {
  const predNarrow = new Set(ctx.narrowedOptions)
  const predVarTypes = new Map(ctx.varTypes)
  const predIrTypes = new Map(ctx.irVarTypes)
  for (const b of bindings) {
    predNarrow.delete(b.name)
    predVarTypes.set(b.name, irTypeToClass(b.type))
    predIrTypes.set(b.name, b.type)
  }
  return {
    ...ctx,
    varTypes: predVarTypes,
    irVarTypes: predIrTypes,
    narrowedOptions: predNarrow,
    addTrustNote: (n) => {
      trustOut.push(n)
    },
  }
}

/** Lower a pure `arr.reduce((acc, x) => expr, init)` call to a verified left-fold recursive helper. */
export const lowerReduceCall = (node: import("typescript").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): IrExpr | undefined => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 2) return undefined
  const cb = node.arguments[0]!
  const initNode = node.arguments[1]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (cb.parameters.length !== 2) return undefined
  const accParam = cb.parameters[0]!
  const elemParam = cb.parameters[1]!
  if (!ts.isIdentifier(accParam.name) || !ts.isIdentifier(elemParam.name) || accParam.dotDotDotToken !== undefined || elemParam.dotDotDotToken !== undefined) return undefined
  const bodyNode = extractSingleExprBody(ctx, cb)
  if (bodyNode === undefined) return undefined

  const elemType = inferSeqElemType(target, ctx)
  const initIr = lowerExpr(initNode, ctx)
  const accType = inferExprType(initIr, ctx)
  if (!isConcreteType(elemType) || !isConcreteType(accType)) return undefined

  const accName = accParam.name.text
  const elemName = elemParam.name.text
  const trustOut: TrustBoundaryNote[] = []
  const predCtx = makePredCtx(
    ctx,
    [
      { name: accName, type: accType },
      { name: elemName, type: elemType },
    ],
    trustOut
  )
  const bodyIr = lowerExpr(bodyNode, predCtx)
  if (trustOut.length > 0 || !isSafeFilterBody(bodyIr)) return undefined

  const captured = captureFreeVars(bodyIr, [accName, elemName], ctx)
  if (captured === undefined) return undefined

  const fnName = ctx.freshTemp ? ctx.freshTemp("spReduce") : "spReduce_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const aName = ctx.freshTemp ? ctx.freshTemp("spAcc") : "spAcc"
  const seqType: IrType = { kind: "seq", elem: elemType }
  const sVar: IrExpr = { kind: "var", name: sName }
  const aVar: IrExpr = { kind: "var", name: aName }
  const headExpr: IrExpr = { kind: "index", target: sVar, index: { kind: "int", value: 0 } }
  const stepExpr = substExprDeep(
    bodyIr,
    new Map<string, IrExpr>([
      [accName, aVar],
      [elemName, headExpr],
    ])
  )

  const helper: IrFunction = {
    name: fnName,
    dafnyName: fnName,
    params: [{ name: sName, type: seqType }, { name: aName, type: accType }, ...captured.params],
    returnType: accType,
    typeParams: [],
    isMethod: false,
    isPure: true,
    isExtern: false,
    isRecursive: true,
    requires: [],
    ensures: [],
    decreases: [{ kind: "len", target: sVar }],
    body: [],
    bodyExpr: {
      kind: "ternary",
      cond: { kind: "binop", op: "==", left: { kind: "len", target: sVar }, right: { kind: "int", value: 0 } },
      thenExpr: aVar,
      elseExpr: { kind: "call", name: fnName, args: [{ kind: "raw", code: `${sName}[1..]` }, stepExpr, ...captured.args] },
    },
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    hasContracts: false,
    trustNotes: [],
    usesPrelude: false,
  }
  ctx.registerHelper(helper)
  return { kind: "call", name: fnName, args: [target, initIr, ...captured.args] }
}

/** Lower a pure `arr.find(x => pred)` call to a verified recursive helper returning `Option<T>`. */
export const lowerFindCall = (node: import("typescript").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): IrExpr | undefined => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 1) return undefined
  const cb = node.arguments[0]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (cb.parameters.length !== 1) return undefined
  const param = cb.parameters[0]!
  if (!ts.isIdentifier(param.name) || param.dotDotDotToken !== undefined) return undefined
  const bodyNode = extractSingleExprBody(ctx, cb)
  if (bodyNode === undefined) return undefined

  const elemType = inferSeqElemType(target, ctx)
  if (!isConcreteType(elemType)) return undefined

  const paramName = param.name.text
  const trustOut: TrustBoundaryNote[] = []
  const predCtx = makePredCtx(ctx, [{ name: paramName, type: elemType }], trustOut)
  const bodyIr = lowerExpr(bodyNode, predCtx)
  if (trustOut.length > 0 || !isSafeFilterBody(bodyIr)) return undefined

  const captured = captureFreeVars(bodyIr, [paramName], ctx)
  if (captured === undefined) return undefined

  ctx.usePrelude("Option")
  const fnName = ctx.freshTemp ? ctx.freshTemp("spFind") : "spFind_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const seqType: IrType = { kind: "seq", elem: elemType }
  const retType: IrType = { kind: "option", inner: elemType }
  const sVar: IrExpr = { kind: "var", name: sName }
  const headExpr: IrExpr = { kind: "index", target: sVar, index: { kind: "int", value: 0 } }
  const predHead = substExprDeep(bodyIr, new Map([[paramName, headExpr]]))
  const predRes = substExprDeep(bodyIr, new Map([[paramName, { kind: "field", target: { kind: "result" }, field: "value" }]]))

  const helper: IrFunction = {
    name: fnName,
    dafnyName: fnName,
    params: [{ name: sName, type: seqType }, ...captured.params],
    returnType: retType,
    typeParams: [],
    isMethod: false,
    isPure: true,
    isExtern: false,
    isRecursive: true,
    requires: [],
    ensures: [
      {
        kind: "binop",
        op: "==>",
        left: { kind: "isVariant", target: { kind: "result" }, ctorName: "Some" },
        right: {
          kind: "binop",
          op: "&&",
          left: predRes,
          right: { kind: "binop", op: "in", left: { kind: "field", target: { kind: "result" }, field: "value" }, right: sVar },
        },
      },
    ],
    decreases: [{ kind: "len", target: sVar }],
    body: [],
    bodyExpr: {
      kind: "ternary",
      cond: { kind: "binop", op: "==", left: { kind: "len", target: sVar }, right: { kind: "int", value: 0 } },
      thenExpr: { kind: "null" },
      elseExpr: {
        kind: "ternary",
        cond: predHead,
        thenExpr: { kind: "call", name: "Some", args: [headExpr] },
        elseExpr: { kind: "call", name: fnName, args: [{ kind: "raw", code: `${sName}[1..]` }, ...captured.args] },
      },
    },
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    hasContracts: false,
    trustNotes: [],
    usesPrelude: true,
  }
  ctx.registerHelper(helper)
  return { kind: "call", name: fnName, args: [target, ...captured.args] }
}

/** Lower a pure `arr.findIndex(x => pred)` call to a verified recursive helper returning `-1` or valid index. */
export const lowerFindIndexCall = (node: import("typescript").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): IrExpr | undefined => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 1) return undefined
  const cb = node.arguments[0]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (cb.parameters.length !== 1) return undefined
  const param = cb.parameters[0]!
  if (!ts.isIdentifier(param.name) || param.dotDotDotToken !== undefined) return undefined
  const bodyNode = extractSingleExprBody(ctx, cb)
  if (bodyNode === undefined) return undefined

  const elemType = inferSeqElemType(target, ctx)
  if (!isConcreteType(elemType)) return undefined

  const paramName = param.name.text
  const trustOut: TrustBoundaryNote[] = []
  const predCtx = makePredCtx(ctx, [{ name: paramName, type: elemType }], trustOut)
  const bodyIr = lowerExpr(bodyNode, predCtx)
  if (trustOut.length > 0 || !isSafeFilterBody(bodyIr)) return undefined

  const captured = captureFreeVars(bodyIr, [paramName], ctx)
  if (captured === undefined) return undefined

  const fnName = ctx.freshTemp ? ctx.freshTemp("spFindIndexFrom") : "spFindIndexFrom_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const fName = ctx.freshTemp ? ctx.freshTemp("spFrom") : "spFrom"
  const kName = ctx.freshTemp ? ctx.freshTemp("spK") : "spK"
  const seqType: IrType = { kind: "seq", elem: elemType }
  const sVar: IrExpr = { kind: "var", name: sName }
  const fVar: IrExpr = { kind: "var", name: fName }
  const predAtF = substExprDeep(bodyIr, new Map([[paramName, { kind: "index", target: sVar, index: fVar }]]))
  const predAtRes = substExprDeep(bodyIr, new Map([[paramName, { kind: "index", target: sVar, index: { kind: "result" } }]]))
  const predAtK = substExprDeep(bodyIr, new Map([[paramName, { kind: "index", target: sVar, index: { kind: "var", name: kName } }]]))

  const helper: IrFunction = {
    name: fnName,
    dafnyName: fnName,
    params: [{ name: sName, type: seqType }, { name: fName, type: { kind: "prim", name: "nat" } }, ...captured.params],
    returnType: { kind: "prim", name: "int" },
    typeParams: [],
    isMethod: false,
    isPure: true,
    isExtern: false,
    isRecursive: true,
    requires: [{ kind: "binop", op: "<=", left: fVar, right: { kind: "len", target: sVar } }],
    ensures: [
      {
        kind: "binop",
        op: "||",
        left: { kind: "binop", op: "==", left: { kind: "result" }, right: { kind: "int", value: -1 } },
        right: {
          kind: "binop",
          op: "&&",
          left: { kind: "binop", op: "<=", left: fVar, right: { kind: "result" } },
          right: { kind: "binop", op: "<", left: { kind: "result" }, right: { kind: "len", target: sVar } },
        },
      },
      { kind: "binop", op: "==>", left: { kind: "binop", op: ">=", left: { kind: "result" }, right: { kind: "int", value: 0 } }, right: predAtRes },
      {
        kind: "binop",
        op: "==>",
        left: { kind: "binop", op: "==", left: { kind: "result" }, right: { kind: "int", value: -1 } },
        right: {
          kind: "quant",
          quantifier: "forall",
          vars: [{ name: kName, type: { kind: "prim", name: "nat" } }],
          body: {
            kind: "binop",
            op: "==>",
            left: {
              kind: "binop",
              op: "&&",
              left: { kind: "binop", op: "<=", left: fVar, right: { kind: "var", name: kName } },
              right: { kind: "binop", op: "<", left: { kind: "var", name: kName }, right: { kind: "len", target: sVar } },
            },
            right: { kind: "unop", op: "!", expr: predAtK },
          },
        },
      },
    ],
    decreases: [{ kind: "binop", op: "-", left: { kind: "len", target: sVar }, right: fVar }],
    body: [],
    bodyExpr: {
      kind: "ternary",
      cond: { kind: "binop", op: "==", left: fVar, right: { kind: "len", target: sVar } },
      thenExpr: { kind: "int", value: -1 },
      elseExpr: {
        kind: "ternary",
        cond: predAtF,
        thenExpr: fVar,
        elseExpr: { kind: "call", name: fnName, args: [sVar, { kind: "binop", op: "+", left: fVar, right: { kind: "int", value: 1 } }, ...captured.args] },
      },
    },
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    hasContracts: false,
    trustNotes: [],
    usesPrelude: false,
  }
  ctx.registerHelper(helper)
  return { kind: "call", name: fnName, args: [target, { kind: "int", value: 0 }, ...captured.args] }
}

/** Lower a pure `arr.flatMap(x => expr)` call to a verified recursive helper returning `seq<U>`. */
export const lowerFlatMapCall = (node: import("typescript").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): IrExpr | undefined => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 1) return undefined
  const cb = node.arguments[0]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (cb.parameters.length !== 1) return undefined
  const param = cb.parameters[0]!
  if (!ts.isIdentifier(param.name) || param.dotDotDotToken !== undefined) return undefined
  const bodyNode = extractSingleExprBody(ctx, cb)
  if (bodyNode === undefined) return undefined

  const elemType = inferSeqElemType(target, ctx)
  if (!isConcreteType(elemType)) return undefined

  const paramName = param.name.text
  const trustOut: TrustBoundaryNote[] = []
  const predCtx = makePredCtx(ctx, [{ name: paramName, type: elemType }], trustOut)
  const rawBodyIr = lowerExpr(bodyNode, predCtx)
  if (trustOut.length > 0 || !isSafeFilterBody(rawBodyIr)) return undefined

  const rawBodyType = inferExprType(rawBodyIr, predCtx)
  if (!isConcreteType(rawBodyType)) return undefined
  const bodyIr: IrExpr = rawBodyType.kind === "seq" ? rawBodyIr : { kind: "seq", elems: [rawBodyIr] }
  const outSeqType: IrType = rawBodyType.kind === "seq" ? rawBodyType : { kind: "seq", elem: rawBodyType }
  if (outSeqType.kind === "seq" && !isConcreteType(outSeqType.elem)) return undefined

  const captured = captureFreeVars(bodyIr, [paramName], ctx)
  if (captured === undefined) return undefined

  const fnName = ctx.freshTemp ? ctx.freshTemp("spFlatMap") : "spFlatMap_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const seqType: IrType = { kind: "seq", elem: elemType }
  const sVar: IrExpr = { kind: "var", name: sName }
  const headExpr: IrExpr = { kind: "index", target: sVar, index: { kind: "int", value: 0 } }
  const mappedHead = substExprDeep(bodyIr, new Map([[paramName, headExpr]]))

  const helper: IrFunction = {
    name: fnName,
    dafnyName: fnName,
    params: [{ name: sName, type: seqType }, ...captured.params],
    returnType: outSeqType,
    typeParams: [],
    isMethod: false,
    isPure: true,
    isExtern: false,
    isRecursive: true,
    requires: [],
    ensures: [],
    decreases: [{ kind: "len", target: sVar }],
    body: [],
    bodyExpr: {
      kind: "ternary",
      cond: { kind: "binop", op: "==", left: { kind: "len", target: sVar }, right: { kind: "int", value: 0 } },
      thenExpr: { kind: "seq", elems: [] },
      elseExpr: { kind: "binop", op: "+", left: mappedHead, right: { kind: "call", name: fnName, args: [{ kind: "raw", code: `${sName}[1..]` }, ...captured.args] } },
    },
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    hasContracts: false,
    trustNotes: [],
    usesPrelude: false,
  }
  ctx.helperReturnTypes?.set(fnName, outSeqType)
  ctx.registerHelper(helper)
  return { kind: "call", name: fnName, args: [target, ...captured.args] }
}
