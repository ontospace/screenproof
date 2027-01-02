import { reduceBody, flatMapBody } from "./lower-array-chunks"
// Sound recursive helper lowering for array higher-order methods: reduce, find, findIndex, flatMap.
import type { TsExpression } from "./../ast-utils"
import type { ExprLowerCtx } from "./lower-expr"
import { collectFreeVars, inferSeqElemType, isSafeFilterBody } from "./lower-expr-helpers"
import { inferExprType } from "./lower-expr-types"
import { substExprDeep } from "./lower-soundness"
import { allowUndefined, irTypeToClass, resolveTypeAlias } from "./lower-types"
import { arraySlotType, hasSlotPayload, readSlot } from "./slot-layout"
import { liftReferenceOption } from "./reference-targets"
import { lowerJsCondition } from "./lower-js-condition"
import { referenceDefinedness } from "./reference-definedness"
import type { IrExpr, IrFunction, IrParam, IrType, TrustBoundaryNote } from "./types"

type LowerExprFn = (expr: TsExpression, c: ExprLowerCtx) => Promise<IrExpr>

const extractSingleExprBody = (ctx: ExprLowerCtx, cb: import("../../lang/ts").ArrowFunction | import("../../lang/ts").FunctionExpression): TsExpression | undefined => {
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
    if (ctx.constNames.has(fv) && !ctx.irVarTypes?.has(fv)) continue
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
  const lexical = new Map(ctx.localNameMap)
  for (const b of bindings) {
    lexical.delete(b.name)
    predNarrow.delete(b.name)
    predVarTypes.set(b.name, irTypeToClass(b.type))
    predIrTypes.set(b.name, b.type)
  }
  return {
    ...ctx,
    localNameMap: lexical,
    varTypes: predVarTypes,
    irVarTypes: predIrTypes,
    narrowedOptions: predNarrow,
    addTrustNote: (n) => {
      trustOut.push(n)
    },
  }
}

/** Lower a pure `arr.reduce((acc, x) => expr, init)` call to a verified left-fold recursive helper. */
export const lowerReduceCall = async (node: import("../../lang/ts").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): Promise<IrExpr | undefined> => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 2) return undefined
  const cb = node.arguments[0]!
  const initNode = node.arguments[1]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (
    !ctx.freshTemp ||
    cb.parameters.length !== 2 ||
    cb.asteriskToken ||
    cb.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) ||
    cb.parameters.some((p) => p.initializer)
  )
    return undefined
  const accParam = cb.parameters[0]!
  const elemParam = cb.parameters[1]!
  if (!ts.isIdentifier(accParam.name) || !ts.isIdentifier(elemParam.name) || accParam.dotDotDotToken !== undefined || elemParam.dotDotDotToken !== undefined) return undefined
  const bodyNode = extractSingleExprBody(ctx, cb)
  if (bodyNode === undefined) return undefined

  const elemType = inferSeqElemType(target, ctx)
  const initIr = await lowerExpr(initNode, ctx)
  const accType = inferExprType(initIr, ctx)
  if (!isConcreteType(elemType) || !isConcreteType(accType)) return undefined

  const sparse = ctx.typeEnv?.slotValues === true
  if (sparse && (elemType.kind !== "option" || !elemType.holeOnly)) return
  ctx.usePrelude("SeqDrop")
  const accName = accParam.name.text
  const elemName = elemParam.name.text
  const trustOut: TrustBoundaryNote[] = []
  const predCtx = makePredCtx(
    ctx,
    [
      { name: accName, type: accType },
      { name: elemName, type: elemType.kind === "option" && elemType.holeOnly ? elemType.inner : elemType },
    ],
    trustOut
  )
  const bodyIr = await lowerExpr(bodyNode, predCtx)
  if (trustOut.length > 0 || !isSafeFilterBody(bodyIr, ctx.isPureCall)) return undefined

  const captured = captureFreeVars(bodyIr, [accName, elemName], ctx)
  if (captured === undefined) return undefined

  const fnName = ctx.freshTemp ? ctx.freshTemp("spReduce") : "spReduce_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const aName = ctx.freshTemp ? ctx.freshTemp("spAcc") : "spAcc"
  const seqType: IrType = { kind: "seq", elem: elemType }
  const sVar: IrExpr = { kind: "var", name: sName }
  const aVar: IrExpr = { kind: "var", name: aName }
  const fresh = ctx.freshTemp
  const build = (mode: "dense" | "sparse" | "source") =>
    reduceBody({ source: sVar, mode, helper: fnName, captured: captured.args }, aVar, fresh, (acc, item) =>
      substExprDeep(
        bodyIr,
        new Map([
          [accName, acc],
          [elemName, item],
        ])
      )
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
    bodyExpr: build(sparse ? "sparse" : "dense"),
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    hasContracts: false,
    trustNotes: [],
    usesPrelude: false,
  }
  ctx.registerHelper(helper, build("source"))
  return { kind: "call", name: fnName, args: [target, initIr, ...captured.args] }
}

/** Find uses the same first-match proof as findIndex. The result is the
 * element at the selected index, or undefined if the search exhausted it. */
export const lowerFindCall = async (node: import("../../lang/ts").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): Promise<IrExpr | undefined> => {
  const index = await lowerFindIndexCall(node, target, ctx, lowerExpr)
  if (!index) return
  ctx.usePrelude("Option")
  const name = ctx.freshTemp?.("spMatchedIndex") ?? "spMatchedIndex"
  const ref: IrExpr = { kind: "var", name }
  const elem = inferSeqElemType(target, ctx)
  const value: IrExpr = { kind: "index", target, index: ref }
  return {
    kind: "let",
    name,
    value: index,
    body: {
      kind: "ternary",
      cond: { kind: "binop", op: ">=", left: ref, right: { kind: "int", value: 0 } },
      thenExpr: elem?.kind === "option" ? readSlot(value, elem, ctx) : { kind: "call", name: "Some", args: [value] },
      elseExpr: { kind: "null", isUndefined: true },
    },
  }
}

/** Recursive search with an inductive absence-of-earlier-matches invariant. */
export const lowerFindIndexCall = async (node: import("../../lang/ts").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): Promise<IrExpr | undefined> => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 1) return undefined
  const cb = node.arguments[0]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (cb.parameters.length > 3 || cb.asteriskToken || cb.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) return
  const names: string[] = []
  for (const p of cb.parameters) {
    if (!ts.isIdentifier(p.name) || p.dotDotDotToken || p.initializer) return
    names.push(p.name.text)
  }
  const bodyNode = extractSingleExprBody(ctx, cb)
  if (bodyNode === undefined) return undefined

  const elemType = inferSeqElemType(target, ctx)
  if (!isConcreteType(elemType)) return undefined

  const seqType: IrType = { kind: "seq", elem: elemType }
  // find and findIndex perform Get on every index, including holes. The
  // callback receives undefined for a missing key or an own undefined.
  // Its third argument still carries the array's true key membership.
  const payloadType = hasSlotPayload(elemType) ? allowUndefined(elemType.inner, ctx.typeDecls) : elemType
  const positions: IrType[] = [payloadType, { kind: "prim", name: "nat" }, seqType]
  const trustOut: TrustBoundaryNote[] = []
  const predCtx = makePredCtx(
    ctx,
    names.map((name, i) => ({ name, type: positions[i]! })),
    trustOut
  )
  const bodyIr = await lowerJsCondition(await lowerExpr(bodyNode, predCtx), predCtx)
  if (trustOut.length > 0 || !isSafeFilterBody(bodyIr, ctx.isPureCall)) return undefined
  const checks = referenceDefinedness(
    bodyIr,
    (e) => inferExprType(e, predCtx),
    (t) => resolveTypeAlias(t, ctx.typeDecls)
  )
  const defined = checks.reduce<IrExpr>((left, right) => ({ kind: "binop", op: "&&", left, right }), { kind: "bool", value: true })
  const captured = captureFreeVars(bodyIr, names, ctx)
  if (captured === undefined) return undefined

  const fnName = ctx.freshTemp ? ctx.freshTemp("spFindIndexFrom") : "spFindIndexFrom_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const fName = ctx.freshTemp ? ctx.freshTemp("spFrom") : "spFrom"
  const kName = ctx.freshTemp ? ctx.freshTemp("spK") : "spK"
  const sVar: IrExpr = { kind: "var", name: sName }
  const fVar: IrExpr = { kind: "var", name: fName }
  const instantiate = (index: IrExpr, expr: IrExpr): IrExpr => {
    const args: IrExpr[] = [readSlot({ kind: "index", target: sVar, index }, elemType, ctx), index, sVar]
    return substExprDeep(expr, new Map(names.map((name, i) => [name, args[i]!])))
  }
  // Partial callbacks must be defined only on the prefix actually visited.
  // Totalize individual occurrences in the result theorem and discharge the
  // original partial operation separately via the recursive domain below.
  const at = (index: IrExpr): IrExpr =>
    checks.length ? { kind: "binop", op: "&&", left: instantiate(index, defined), right: instantiate(index, bodyIr) } : instantiate(index, bodyIr)
  const predAtF = at(fVar)
  const predAtRes = at({ kind: "result" })
  const k: IrExpr = { kind: "var", name: kName }
  const noMatchesBefore = (limit: IrExpr): IrExpr => ({
    kind: "quant",
    quantifier: "forall",
    vars: [{ name: kName, type: { kind: "prim", name: "nat" } }],
    body: {
      kind: "binop",
      op: "==>",
      left: { kind: "binop", op: "&&", left: { kind: "binop", op: "<=", left: fVar, right: k }, right: { kind: "binop", op: "<", left: k, right: limit } },
      right: { kind: "unop", op: "!", expr: at(k) },
    },
  })

  // A caller comparing a position, rather than the payload, may never
  // read the sequence. Even a payload comparison can disappear after
  // substitution (the callback item and its indexed read are aliases).
  // Prove the final rejected position directly from the prefix theorem
  // for index-sensitive predicates, including a search that exhausted it.
  const predicateVars = new Set<string>()
  collectFreeVars(bodyIr, new Set(), predicateVars)
  const readsPayload = names[0] !== undefined && predicateVars.has(names[0])
  const readsIndex = names[1] !== undefined && predicateVars.has(names[1])
  const stop: IrExpr = {
    kind: "ternary",
    cond: { kind: "binop", op: ">=", left: { kind: "result" }, right: { kind: "int", value: 0 } },
    thenExpr: { kind: "result" },
    elseExpr: { kind: "len", target: sVar },
  }
  const lastMiss: IrExpr = {
    kind: "binop",
    op: "==>",
    left: { kind: "binop", op: "<", left: fVar, right: stop },
    right: { kind: "unop", op: "!", expr: at({ kind: "binop", op: "-", left: stop, right: { kind: "int", value: 1 } }) },
  }
  const helper: IrFunction = {
    name: fnName,
    dafnyName: fnName,
    params: [{ name: sName, type: seqType }, { name: fName, type: { kind: "prim", name: "nat", mathematical: true } }, ...captured.params],
    integerResult: true,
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
      noMatchesBefore({ kind: "result" }),
      {
        kind: "binop",
        op: "==>",
        left: { kind: "binop", op: "==", left: { kind: "result" }, right: { kind: "int", value: -1 } },
        right: noMatchesBefore({ kind: "len", target: sVar }),
      },
      ...(!readsPayload || readsIndex ? [lastMiss] : []),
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
  if (checks.length) {
    const domain = ctx.freshTemp?.("spSearchDefined") ?? "spSearchDefined"
    const recurse: IrExpr = { kind: "call", name: domain, args: [sVar, { kind: "binop", op: "+", left: fVar, right: { kind: "int", value: 1 } }, ...captured.args] }
    const bodyExpr: IrExpr = {
      kind: "binop",
      op: "||",
      left: { kind: "binop", op: "==", left: fVar, right: { kind: "len", target: sVar } },
      right: { kind: "binop", op: "&&", left: instantiate(fVar, defined), right: { kind: "binop", op: "||", left: instantiate(fVar, bodyIr), right: recurse } },
    }
    const { integerResult: _integer, ...common } = helper
    ctx.registerHelper({ ...common, bodyExpr, name: domain, dafnyName: domain, returnType: { kind: "prim", name: "bool" }, ensures: [] })
    ctx.registerHelper({ ...helper, requires: [...helper.requires, { kind: "call", name: domain, args: [sVar, fVar, ...captured.args] }] })
  } else ctx.registerHelper(helper)
  return { kind: "call", name: fnName, args: [target, { kind: "int", value: 0 }, ...captured.args] }
}

/** Lower a pure `arr.flatMap(x => expr)` call to a verified recursive helper returning `seq<U>`. */
export const lowerFlatMapCall = async (node: import("../../lang/ts").CallExpression, target: IrExpr, ctx: ExprLowerCtx, lowerExpr: LowerExprFn): Promise<IrExpr | undefined> => {
  const { ts } = ctx
  if (ctx.registerHelper === undefined || node.arguments.length !== 1) return undefined
  const cb = node.arguments[0]!
  if (!ts.isArrowFunction(cb) && !ts.isFunctionExpression(cb)) return undefined
  if (cb.parameters.length !== 1 || cb.asteriskToken || cb.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword) || cb.parameters[0]?.initializer) return undefined
  const param = cb.parameters[0]!
  if (!ts.isIdentifier(param.name) || param.dotDotDotToken !== undefined) return undefined
  const bodyNode = extractSingleExprBody(ctx, cb)
  if (bodyNode === undefined) return undefined

  const elemType = inferSeqElemType(target, ctx)
  if (!isConcreteType(elemType)) return undefined

  const sparse = ctx.typeEnv?.slotValues === true
  if (sparse && (elemType.kind !== "option" || !elemType.holeOnly)) return
  const paramName = param.name.text
  const trustOut: TrustBoundaryNote[] = []
  const predCtx = makePredCtx(ctx, [{ name: paramName, type: elemType.kind === "option" && elemType.holeOnly ? elemType.inner : elemType }], trustOut)
  const rawBodyIr = await lowerExpr(bodyNode, predCtx)
  if (trustOut.length > 0 || !isSafeFilterBody(rawBodyIr, ctx.isPureCall)) return undefined

  const rawBodyType = inferExprType(rawBodyIr, predCtx)
  if (!isConcreteType(rawBodyType)) return undefined
  // A nonliteral returned array can itself have holes. Its second traversal
  // needs a distinct presence check before flattening.
  if (sparse && rawBodyIr.kind !== "seq") return
  const elem = rawBodyType.kind === "seq" ? rawBodyType.elem : rawBodyType
  if (!isConcreteType(elem)) return
  const outSeqType: IrType = { kind: "seq", elem: sparse ? arraySlotType(elem, ctx.typeDecls, ctx.typeEnv?.materializeSlots) : elem }
  const bodyIr: IrExpr =
    sparse && rawBodyIr.kind === "seq"
      ? { kind: "seq", elems: rawBodyIr.elems.map((x) => liftReferenceOption(x, outSeqType.elem, predCtx)) }
      : rawBodyType.kind === "seq"
        ? rawBodyIr
        : { kind: "seq", elems: [rawBodyIr] }

  const captured = captureFreeVars(bodyIr, [paramName], ctx)
  if (captured === undefined) return undefined

  const fnName = ctx.freshTemp ? ctx.freshTemp("spFlatMap") : "spFlatMap_1"
  const sName = ctx.freshTemp ? ctx.freshTemp("spS") : "spS"
  const seqType: IrType = { kind: "seq", elem: elemType }
  const sVar: IrExpr = { kind: "var", name: sName }
  ctx.usePrelude("SeqDrop")
  const build = (mode: "dense" | "sparse" | "source") =>
    flatMapBody({ source: sVar, mode, helper: fnName, captured: captured.args }, (item) => substExprDeep(bodyIr, new Map([[paramName, item]])))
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
    bodyExpr: build(sparse ? "sparse" : "dense"),
    line: ctx.lineOfPos(node.getStart()),
    filePath: ctx.filePath,
    hasContracts: false,
    trustNotes: [],
    usesPrelude: false,
  }
  ctx.helperReturnTypes?.set(fnName, outSeqType)
  ctx.registerHelper(helper, build("source"))
  const call: IrExpr = { kind: "call", name: fnName, args: [target, ...captured.args] }
  if (!sparse && bodyIr.kind === "seq" && (elem.kind === "prim" || elem.kind === "literal")) {
    ctx.flatMaps?.set(call, { parameter: paramName, outputs: bodyIr.elems })
  }
  return call
}
