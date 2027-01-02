// Emits clean self-contained Dafny .dfy source from ts-dafny IR using TsPrelude definitions.
import { flatMapAsync, mapAsync } from "../../lang/ts/async"
import { escapeDafnyUtf16 as escapeDafnyString } from "./case-conversion"
import { memberMeta } from "./contract-findings"
import { emitTypeDecl, expandPrelude } from "./emit-declarations"
import { appendEmitHelpers } from "./emit-helpers"
import { frameProofParts } from "./emit-frames"
import { refinementPredicates } from "./emit-refinements"
import { isStringIrType, withEmitBindings, type EmitCtx, type EmitTypeEnv } from "./emit-scope"
import { modelFieldType, readDiscriminant } from "./lower-discriminant"
import { dafnySafeName } from "./lower-stmt-helpers"
import { formatIrType, PRIM_BIGINT, PRIM_BOOL, PRIM_INT, PRIM_REAL, PRIM_STRING, resolveTypeAlias, UNKNOWN_TYPE } from "./lower-types"
import { conditionalType } from "./lower-value-types"
import { renderBinary64, FP_TYPE } from "./native-float"
import { PRELUDE_SNIPPETS } from "./prelude-snippets"
import { treeShakeIrModule } from "./tree-shake"
import type { EmitDafnyResult, IrExpr, IrFunction, IrModule, IrStmt, IrType } from "./types"
import { UTF16_RETURN_TYPES } from "./utf16-model"

export interface EmitDafnyOptions {
  readonly treeShake?: boolean
  readonly isolateAssertions?: boolean
}
const STRING_PRELUDE_CALL_RE =
  /^(?:Str(?:Trim|TrimLeft|TrimRight|Slice|Substring|CharAt|Repeat|PadStart|PadEnd|Join|JoinSlots|ToLower|ToUpper)|IntToString|NatToString|DigitToString|BoolToString)$/
const inferIrType = (e: IrExpr, ctx: EmitCtx): IrType | undefined => {
  switch (e.kind) {
    case "string":
      return PRIM_STRING
    case "bool":
      return PRIM_BOOL
    case "real":
      return e.binary64 ? FP_TYPE : PRIM_REAL
    case "int":
      return e.raw === undefined ? PRIM_INT : PRIM_BIGINT
    case "null":
      return { kind: "option", inner: PRIM_BOOL, absence: e.isUndefined === false ? "null" : "undefined", absentOnly: true }
    case "var":
      return ctx.varTypes.get(e.name) ?? ctx.env.constTypes.get(e.name)
    case "result":
      return ctx.retType
    case "old":
      return inferIrType(e.expr, ctx)
    case "let": {
      const type = e.bindingType ?? inferIrType(e.value, ctx)
      return inferIrType(e.body, type ? { ...ctx, varTypes: new Map(ctx.varTypes).set(e.name, type) } : ctx)
    }
    case "ternary":
      return conditionalType(e, inferIrType(e.thenExpr, ctx) ?? UNKNOWN_TYPE, inferIrType(e.elseExpr, ctx) ?? UNKNOWN_TYPE, ctx.env.typeDecls)
    case "binop":
      if (e.op === "+") {
        const lt = inferIrType(e.left, ctx)
        if (isStringIrType(lt, ctx.env.typeDecls)) return lt
        const rt = inferIrType(e.right, ctx)
        if (isStringIrType(rt, ctx.env.typeDecls)) return rt
      }
      return undefined
    case "call":
      if (e.returnType !== undefined) return e.returnType
      if (e.name === "Some" && e.args[0] !== undefined) return { kind: "option", inner: inferIrType(e.args[0], ctx) ?? { kind: "unknown" } }
      if ((e.name === "SeqAt" || e.name === "MapGet") && e.args[0] !== undefined) {
        const source = resolveTypeAlias(inferIrType(e.args[0], ctx) ?? UNKNOWN_TYPE, ctx.env.typeDecls)
        if (e.name === "SeqAt" && source.kind === "seq") return { kind: "option", inner: source.elem }
        if (e.name === "MapGet" && source.kind === "map") return { kind: "option", inner: source.value }
      }
      if (UTF16_RETURN_TYPES[e.name] !== undefined) return UTF16_RETURN_TYPES[e.name]
      if (STRING_PRELUDE_CALL_RE.test(e.name)) return { kind: "prim", name: "string" }
      return ctx.env.fnReturnTypes.get(e.name)
    case "field": {
      const owner = resolveTypeAlias(inferIrType(e.target, ctx) ?? { kind: "unknown" }, ctx.env.typeDecls)
      if (e.field === "value" && owner?.kind === "option") return owner.inner
      return modelFieldType(owner, e.field, ctx.env.typeDecls)
    }
    case "index": {
      const targetT = inferIrType(e.target, ctx)
      if (targetT?.kind === "seq") return targetT.elem
      if (targetT?.kind === "map") return targetT.value
      if (isStringIrType(targetT, ctx.env.typeDecls)) return { kind: "prim", name: "string" }
      return undefined
    }
    case "indexUpdate":
      return inferIrType(e.target, ctx)
    case "tupleItem":
      return e.type
    case "seqInit":
      return { kind: "seq", elem: e.elemType }
    case "mapInit":
      return { kind: "map", key: e.keyType, value: e.valueType }
    default:
      return undefined
  }
}

/** Pattern matching placeholder tokens emitted for unlowered TS types, expressions, or records. */
export const UNLOWERED_DFY_RE = /__UnresolvedType__|__Unlowerable__|__UnlowerableRecord__|\/\*\s*(?:unlowerable|unsupported-)/
const isOptIr = (e: IrExpr, ctx: EmitCtx): boolean => resolveTypeAlias(inferIrType(e, ctx) ?? { kind: "unknown" }, ctx.env.typeDecls, true).kind === "option"
const wrapOpt = (e: IrExpr, ctx: EmitCtx): IrExpr => {
  if (e.kind === "null" || (e.kind === "call" && e.name === "Some") || isOptIr(e, ctx)) return e
  if (e.kind === "ternary") return { ...e, thenExpr: wrapOpt(e.thenExpr, ctx), elseExpr: wrapOpt(e.elseExpr, ctx) }
  if (e.kind === "let") return { ...e, body: wrapOpt(e.body, ctx) }
  return { kind: "call", name: "Some", args: [e] }
}

const isStringIrExpr = (e: IrExpr, ctx: EmitCtx): boolean => {
  if (e.kind === "var" && ctx.stringNames.has(e.name)) return true
  return isStringIrType(inferIrType(e, ctx), ctx.env.typeDecls)
}

const formatReal = (n: number, raw?: string): string => {
  if (raw !== undefined && raw.includes(".")) return raw
  return Number.isInteger(n) ? `${n}.0` : String(n)
}

const exprMentionsReal = (e: IrExpr, realNames: ReadonlySet<string>): boolean => {
  switch (e.kind) {
    case "real":
      return !e.binary64
    case "var":
      return realNames.has(e.name)
    case "unop":
      return exprMentionsReal(e.expr, realNames)
    case "binop":
      return exprMentionsReal(e.left, realNames) || exprMentionsReal(e.right, realNames)
    case "ternary":
      return exprMentionsReal(e.thenExpr, realNames) || exprMentionsReal(e.elseExpr, realNames)
    case "call":
      return e.args.some((a) => exprMentionsReal(a, realNames))
    default:
      return false
  }
}

const emitExpr = async (e: IrExpr, ctx: EmitCtx, coerceReal = false): Promise<string> => {
  const { realNames } = ctx
  switch (e.kind) {
    case "int":
      return coerceReal ? `${e.raw ?? e.value}.0` : (e.raw ?? String(e.value))
    case "real":
      return e.binary64 ? renderBinary64(e.value) : formatReal(e.value, e.raw)
    case "bool":
      return e.value ? "true" : "false"
    case "string":
      return escapeDafnyString(e.value)
    case "null":
      return e.isUndefined === false ? "Null" : "None"
    case "result":
      return "result"
    case "var":
      return e.name
    case "old":
      return `old(${await emitExpr(e.expr, ctx)})`
    case "field": {
      const owner = inferIrType(e.target, ctx)
      const tag = owner === undefined ? undefined : readDiscriminant(e.target, e.field, owner, ctx.env.typeDecls)
      return tag === undefined ? `${await emitExpr(e.target, ctx)}.${dafnySafeName(e.field)}` : await emitExpr(tag, ctx, coerceReal)
    }
    case "index": {
      const targetStr = await emitExpr(e.target, ctx)
      const idxStr = await emitExpr(e.index, ctx)
      if (isStringIrExpr(e.target, ctx)) {
        if (e.index.kind === "int" && e.index.raw === undefined) return `${targetStr}[${e.index.value}..${e.index.value + 1}]`
        if (e.index.kind === "var") return `${targetStr}[${e.index.name}..${e.index.name} + 1]`
        return `${targetStr}[${idxStr}..(${idxStr}) + 1]`
      }
      return `${targetStr}[${idxStr}]`
    }
    case "len":
      return `|${await emitExpr(e.target, ctx)}|`
    case "indexUpdate":
      return `${await emitExpr(e.target, ctx)}[${await emitExpr(e.index, ctx)} := ${await emitExpr(e.value, ctx)}]`
    case "tupleItem":
      return `${await emitExpr(e.target, ctx)}.${e.position}`
    case "seqInit":
      return `seq(${await emitExpr(e.len, ctx)}, ${e.name} requires ${await emitExpr(e.guard, ctx)} => ${await emitExpr(e.body, ctx)})`
    case "mapInit": {
      const bodyCtx = withEmitBindings(ctx, [{ name: e.name, type: e.keyType }])
      return `(map ${e.name}: ${formatIrType(e.keyType)} | ${e.name} in ${await emitExpr(e.target, ctx)} :: ${await emitExpr(e.body, bodyCtx)})`
    }
    case "unop":
      return e.op === "!" ? `!(${await emitExpr(e.expr, ctx)})` : `-(${await emitExpr(e.expr, ctx, coerceReal)})`
    case "binop": {
      if (e.op === "%" && !exprMentionsReal(e.left, realNames) && !exprMentionsReal(e.right, realNames)) {
        return `JsMod(${await emitExpr(e.left, ctx)}, ${await emitExpr(e.right, ctx)})`
      }
      if (e.op === "/" && !coerceReal && !exprMentionsReal(e.left, realNames) && !exprMentionsReal(e.right, realNames)) {
        if (e.division === "bigint" || (e.division === undefined && ctx.bigintArithmetic)) return `JsIntDiv(${await emitExpr(e.left, ctx)}, ${await emitExpr(e.right, ctx)})`
        // Exact JS integer division idiom: (a - (a % b)) / b == JsIntDiv(a, b).
        if (
          e.left.kind === "binop" &&
          e.left.op === "-" &&
          e.left.right.kind === "binop" &&
          e.left.right.op === "%" &&
          (await emitExpr(e.left.left, ctx)) === (await emitExpr(e.left.right.left, ctx)) &&
          (await emitExpr(e.right, ctx)) === (await emitExpr(e.left.right.right, ctx))
        ) {
          return `JsIntDiv(${await emitExpr(e.left.left, ctx)}, ${await emitExpr(e.right, ctx)})`
        }
        return `((${await emitExpr(e.left, ctx)} as real) / (${await emitExpr(e.right, ctx)} as real))`
      }
      const isCmpOrArith =
        e.op === "+" || e.op === "-" || e.op === "*" || e.op === "/" || e.op === "<" || e.op === "<=" || e.op === ">" || e.op === ">=" || e.op === "==" || e.op === "!="
      const lOpt = isOptIr(e.left, ctx)
      const rOpt = isOptIr(e.right, ctx)
      const leftExpr =
        (e.op === "==" || e.op === "!=") && rOpt && !lOpt && e.left.kind !== "null"
          ? wrapOpt(e.left, ctx)
          : isCmpOrArith && e.op !== "==" && e.op !== "!=" && lOpt && !rOpt
            ? ({ kind: "field", target: e.left, field: "value" } as IrExpr)
            : e.left
      const rightExpr =
        (e.op === "==" || e.op === "!=") && lOpt && !rOpt && e.right.kind !== "null"
          ? wrapOpt(e.right, ctx)
          : isCmpOrArith && e.op !== "==" && e.op !== "!=" && rOpt && !lOpt
            ? ({ kind: "field", target: e.right, field: "value" } as IrExpr)
            : e.right
      const needReal = isCmpOrArith && (exprMentionsReal(leftExpr, realNames) || exprMentionsReal(rightExpr, realNames))
      const l = await emitExpr(leftExpr, ctx, needReal)
      const r = await emitExpr(rightExpr, ctx, needReal)
      return `(${l} ${e.op} ${r})`
    }
    case "ternary": {
      const tOpt = e.thenExpr.kind === "null" || isOptIr(e.thenExpr, ctx)
      const fOpt = e.elseExpr.kind === "null" || isOptIr(e.elseExpr, ctx)
      const thenBranch = fOpt && !tOpt ? wrapOpt(e.thenExpr, ctx) : e.thenExpr
      const elseBranch = tOpt && !fOpt ? wrapOpt(e.elseExpr, ctx) : e.elseExpr
      const needReal = coerceReal || exprMentionsReal(thenBranch, realNames) || exprMentionsReal(elseBranch, realNames)
      return `(if ${await emitExpr(e.cond, ctx)} then ${await emitExpr(thenBranch, ctx, needReal)} else ${await emitExpr(elseBranch, ctx, needReal)})`
    }
    case "let": {
      const valType = e.bindingType ?? inferIrType(e.value, ctx)
      const bodyCtx = withEmitBindings(ctx, [{ name: e.name, type: valType }])
      const type = e.bindingType ? `: ${formatIrType(e.bindingType)}` : ""
      const checks = (await mapAsync(e.checks ?? [], async (check) => `assert ${await emitExpr(check, bodyCtx)}; `)).join("")
      return `(var ${e.name}${type} := ${await emitExpr(e.value, ctx)}; ${checks}${await emitExpr(e.body, bodyCtx, coerceReal)})`
    }
    case "call":
      if (e.ownSlotTest) {
        const key = await emitExpr(e.args[1]!, ctx)
        const base = await emitExpr(e.args[0]!, ctx)
        const present = e.name === "SpPresentSlot" ? ` && ${base}[${key}].Some?` : ""
        return `(0 <= ${key} && ${key} < |${base}|${present})`
      }
      if (e.integerToBinary64) return `(${await emitExpr(e.args[0]!, ctx)} as fp64)`
      if (e.name === "IsSafeInt" && e.args.length === 1 && exprMentionsReal(e.args[0]!, realNames)) {
        const a = await emitExpr(e.args[0]!, ctx, true)
        return `(var spSafe := ${a}; (spSafe == (spSafe.Floor as real)) && IsSafeInt(spSafe.Floor))`
      }
      if ((e.name === "MathFloor" || e.name === "MathCeil" || e.name === "MathTrunc" || e.name === "MathRound") && e.args.length === 1) {
        const arg0 = e.args[0]!
        if (arg0.kind === "binop" && arg0.op === "/") {
          const l = exprMentionsReal(arg0.left, realNames) ? await emitExpr(arg0.left, ctx, true) : `(${await emitExpr(arg0.left, ctx)} as real)`
          const r = exprMentionsReal(arg0.right, realNames) ? await emitExpr(arg0.right, ctx, true) : `(${await emitExpr(arg0.right, ctx)} as real)`
          return `${e.name}((${l} / ${r}))`
        }
        return `${e.name}((${await emitExpr(arg0, ctx, true)}) as real)`
      }
      return `${e.name}(${(await mapAsync(e.args, async (a) => await emitExpr(a, ctx))).join(", ")})`
    case "seq":
      return `[${(await mapAsync(e.elems, async (el) => await emitExpr(el, ctx, coerceReal))).join(", ")}]`
    case "set":
      return `{${(await mapAsync(e.elems, async (el) => await emitExpr(el, ctx))).join(", ")}}`
    case "map":
      return `map[${(await mapAsync(e.entries, async (en) => `${await emitExpr(en.key, ctx)} := ${await emitExpr(en.value, ctx)}`)).join(", ")}]`
    case "tuple":
      return `(${(await mapAsync(e.elems, async (el) => await emitExpr(el, ctx))).join(", ")})`
    case "record":
      return e.typeName.length > 0
        ? `${e.typeName}(${(await mapAsync(e.fields, async (f) => await emitExpr(f.value, ctx))).join(", ")})`
        : `/* unlowerable-record */ __UnlowerableRecord__`
    case "recordUpdate":
      return `${await emitExpr(e.base, ctx)}.(${(await mapAsync(e.updates, async (u) => `${dafnySafeName(u.name)} := ${await emitExpr(u.value, ctx)}`)).join(", ")})`
    case "datatypeCtor":
      return `${e.ctorName}(${(await mapAsync(e.args, async (a) => await emitExpr(a.value, ctx))).join(", ")})`
    case "isVariant":
      return `${await emitExpr(e.target, ctx)}.${e.ctorName}?`
    case "quant": {
      const factored = await ctx.env.refinements?.factor(e, ctx, inferIrType, emitExpr)
      if (factored) return factored
      const bodyCtx = withEmitBindings(ctx, e.vars)
      const vars = e.vars.map((v) => (v.type !== undefined ? `${v.name}: ${formatIrType(v.type)}` : v.name)).join(", ")
      return `(${e.quantifier} ${vars} :: ${await emitExpr(e.body, bodyCtx)})`
    }
    case "raw":
      return e.code
  }
}

const cloneEmitCtx = (ctx: EmitCtx): EmitCtx => ({ ...ctx, stringNames: new Set(ctx.stringNames), varTypes: new Map(ctx.varTypes) })

const emitStmt = async (s: IrStmt, indent: string, ctx: EmitCtx, retIsReal: boolean, isVoid: boolean, loopStep: readonly IrStmt[] = []): Promise<readonly string[]> => {
  switch (s.kind) {
    case "varDecl": {
      const ty = s.type !== undefined ? `: ${formatIrType(s.type)}` : ""
      const initExpr = s.init !== undefined && s.type?.kind === "option" ? wrapOpt(s.init, ctx) : s.init
      const effects = s.effects?.map((p) => `, ${p.name}: ${formatIrType(p.type)}`).join("") ?? ""
      const out =
        initExpr === undefined
          ? [`${indent}var ${s.name}${ty}${s.ready ? " :| true" : ""};`]
          : [`${indent}var ${s.name}${ty}${effects} := ${await emitExpr(initExpr, ctx, s.type?.kind === "prim" && s.type.name === "real")};`]
      const inferred = s.type ?? (s.init !== undefined ? inferIrType(s.init, ctx) : undefined)
      const strings = ctx.stringNames as Set<string>
      const varTypes = ctx.varTypes as Map<string, IrType>
      if (isStringIrType(inferred, ctx.env.typeDecls)) strings.add(s.name)
      else strings.delete(s.name)
      if (inferred !== undefined) varTypes.set(s.name, inferred)
      else varTypes.delete(s.name)
      for (const p of s.effects ?? []) varTypes.set(p.name, p.type)
      return out
    }
    case "assign": {
      if (s.index !== undefined) return [`${indent}${s.target} := ${s.target}[${await emitExpr(s.index, ctx)} := ${await emitExpr(s.value, ctx)}];`]
      const target = ctx.varTypes.get(s.target)
      const value = target && resolveTypeAlias(target, ctx.env.typeDecls, true).kind === "option" ? wrapOpt(s.value, ctx) : s.value
      return [`${indent}${s.target} := ${await emitExpr(value, ctx, ctx.realNames.has(s.target))};`]
    }
    case "return": {
      if (s.value === undefined || isVoid) return [`${indent}return;`]
      const val = ctx.retType.kind === "option" ? wrapOpt(s.value, ctx) : s.value
      const assignment =
        ctx.resultIdentity === undefined || s.identity === undefined
          ? `result := ${await emitExpr(val, ctx, retIsReal)};`
          : `result, ${ctx.resultIdentity} := ${await emitExpr(val, ctx, retIsReal)}, ${await emitExpr(s.identity, ctx)};`
      return [`${indent}${assignment}`, `${indent}return;`]
    }
    case "throw":
      return [`${indent}__Unlowerable__;`]
    case "break":
      return [`${indent}break;`]
    case "continue":
      return [...(await flatMapAsync(loopStep, async (st) => await emitStmt(st, indent, ctx, retIsReal, isVoid))), `${indent}continue;`]
    case "assert": {
      // Check the prefix through each completed outer frame independently.
      // Dafny carries all preceding path conditions into the next query.
      const split = ctx.env.refinements && s.frameDepth === (ctx.inFrame ? 2 : 1) ? "{:split_here} " : ""
      return [`${indent}assert ${split}${s.errorMessage ? `{:error ${escapeDafnyString(s.errorMessage)}} ` : ""}${await emitExpr(s.expr, ctx)};`]
    }
    case "ghost":
      return [`${indent}${s.declare ? "ghost var " : ""}${s.name} := ${await emitExpr(s.expr, ctx)};`]
    case "havoc": {
      const ty = s.type !== undefined ? `: ${formatIrType(s.type)}` : ""
      const strings = ctx.stringNames as Set<string>
      const varTypes = ctx.varTypes as Map<string, IrType>
      if (isStringIrType(s.type, ctx.env.typeDecls)) strings.add(s.target)
      else strings.delete(s.target)
      if (s.type !== undefined) varTypes.set(s.target, s.type)
      else varTypes.delete(s.target)
      return [`${indent}var ${s.target}${ty} :| true;`]
    }
    case "expr":
      return [`${indent}${await emitExpr(s.expr, ctx)};`]
    case "block": {
      const call = await ctx.env.refinements?.extract(s, ctx, emitExpr, emitStmt)
      if (call) return [indent + call]
      const blockCtx = cloneEmitCtx(ctx)
      return [`${indent}{`, ...(await flatMapAsync(s.stmts, async (st) => await emitStmt(st, `${indent}  `, blockCtx, retIsReal, isVoid, loopStep))), `${indent}}`]
    }
    case "if": {
      const lines = [`${indent}if ${await emitExpr(s.cond, ctx)} {`]
      const thenCtx = cloneEmitCtx(ctx)
      for (const st of s.thenBranch) lines.push(...(await emitStmt(st, `${indent}  `, thenCtx, retIsReal, isVoid, loopStep)))
      if (s.elseBranch !== undefined && s.elseBranch.length > 0) {
        lines.push(`${indent}} else {`)
        const elseCtx = cloneEmitCtx(ctx)
        for (const st of s.elseBranch) lines.push(...(await emitStmt(st, `${indent}  `, elseCtx, retIsReal, isVoid, loopStep)))
      }
      lines.push(`${indent}}`)
      return lines
    }
    case "while": {
      const lines = [`${indent}while ${await emitExpr(s.cond, ctx)}`]
      for (const inv of s.invariants) lines.push(`${indent}  invariant ${await emitExpr(inv, ctx)}`)
      if (s.decreases.length > 0) lines.push(`${indent}  decreases ${(await mapAsync(s.decreases, async (dec) => await emitExpr(dec, ctx))).join(", ")}`)
      lines.push(`${indent}{`)
      const bodyCtx = cloneEmitCtx(ctx)
      const step = s.step ?? []
      for (const st of s.body) lines.push(...(await emitStmt(st, `${indent}  `, bodyCtx, retIsReal, isVoid, step)))
      for (const st of step) lines.push(...(await emitStmt(st, `${indent}  `, bodyCtx, retIsReal, isVoid)))
      lines.push(`${indent}}`)
      return lines
    }
  }
}

const emitFunction = async (fn: IrFunction, env: EmitTypeEnv, isolateAssertions: boolean): Promise<readonly string[]> => {
  const tp = fn.typeParams.length > 0 ? `<${fn.typeParams.join(", ")}>` : ""
  const isolation = isolateAssertions ? "{:isolate_assertions} " : ""
  const params = fn.params.map((p) => `${p.name}: ${formatIrType(p.type)}`).join(", ")
  const isVoid = fn.returnType.kind === "prim" && fn.returnType.name === "unit"
  const retIsReal = fn.returnType.kind === "prim" && fn.returnType.name === "real"
  const realNames = new Set(fn.params.filter((p) => p.type.kind === "prim" && p.type.name === "real").map((p) => p.name))
  const stringNames = new Set(fn.params.filter((p) => isStringIrType(p.type, env.typeDecls)).map((p) => p.name))
  const varTypes = new Map([...fn.params, ...(fn.postStateOutputs ?? [])].map((p) => [p.name, p.type]))
  const ctx: EmitCtx = {
    bigintArithmetic: fn.bigintArithmetic === true,
    realNames,
    stringNames,
    varTypes,
    retType: fn.returnType,
    env,
    ...(fn.resultIdentity !== undefined ? { resultIdentity: fn.resultIdentity } : {}),
  }

  const lines: string[] = []
  if (fn.isLemma) {
    lines.push(`  lemma ${isolation}${fn.dafnyName}${tp}(${params})`)
    for (const req of fn.requires) lines.push(`    requires ${await emitExpr(req, ctx)}`)
    for (const ens of fn.ensures) lines.push(`    ensures ${await emitExpr(ens, ctx)}`)
    for (const dec of fn.decreases) lines.push(`    decreases ${await emitExpr(dec, ctx)}`)
    lines.push("  {}")
  } else if ((fn.isMethod && !fn.byMethod) || fn.bodyExpr === undefined) {
    const outputs = isVoid ? [] : [`result: ${formatIrType(fn.returnType)}`]
    if (fn.resultIdentity !== undefined) outputs.push(`${fn.resultIdentity}: ${formatIrType(fn.resultIdentityType ?? { kind: "prim", name: "int" })}`)
    for (const output of fn.postStateOutputs ?? []) outputs.push(`${output.name}: ${formatIrType(output.type)}`)
    const returnsClause = outputs.length ? ` returns (${outputs.join(", ")})` : ""
    lines.push(`  method ${isolation}${fn.dafnyName}${tp}(${params})${returnsClause}`)
    for (const req of fn.requires) lines.push(`    requires ${await emitExpr(req, ctx)}`)
    for (const ens of fn.ensures) lines.push(`    ensures ${await emitExpr(ens, ctx)}`)
    for (const dec of fn.decreases) lines.push(`    decreases ${await emitExpr(dec, ctx)}`)
    lines.push("  {")
    for (const st of fn.body) lines.push(...(await emitStmt(st, "    ", ctx, retIsReal, isVoid)))
    lines.push("  }")
  } else {
    lines.push(`  function ${isolation}${fn.dafnyName}${tp}(${params}): (result: ${formatIrType(fn.returnType)})`)
    for (const req of fn.requires) lines.push(`    requires ${await emitExpr(req, ctx)}`)
    for (const ens of fn.ensures) lines.push(`    ensures ${await emitExpr(ens, ctx)}`)
    for (const dec of fn.decreases) lines.push(`    decreases ${await emitExpr(dec, ctx)}`)
    lines.push("  {")
    const bodyExpr = fn.returnType.kind === "option" ? wrapOpt(fn.bodyExpr, ctx) : fn.bodyExpr
    lines.push(`    ${await emitExpr(bodyExpr, ctx, retIsReal)}`)
    if (fn.byMethod) {
      lines.push("  } by method {")
      for (const st of fn.body) lines.push(...(await emitStmt(st, "    ", ctx, retIsReal, isVoid)))
    }
    lines.push("  }")
  }
  return lines
}

/** Emit a standalone Dafny `.dfy` program from a lowered `IrModule`. */
export const emitTsModuleDafny = async (rawMod: IrModule, opts: EmitDafnyOptions = {}): Promise<EmitDafnyResult> => {
  const shaken = opts.treeShake === true && rawMod.functions.some((f) => f.hasContracts)
  const mod = shaken ? treeShakeIrModule(rawMod) : rawMod
  const typeEnv: EmitTypeEnv = {
    ...(mod.orderedNumbers && mod.functions.some((fn) => fn.expandedCalls !== undefined) && !mod.functions.some((fn) => fn.typeParams.length)
      ? { refinements: refinementPredicates(mod) }
      : {}),
    typeDecls: new Map(mod.types.map((t) => [t.name, t])),
    fnReturnTypes: new Map([...(mod.helperFunctions ?? []), ...mod.functions].map((f) => [f.dafnyName, f.returnType])),
    constTypes: new Map(mod.consts.map((c) => [c.name, c.type])),
  }
  const constCtx: EmitCtx = { realNames: new Set(), stringNames: new Set(), varTypes: new Map(), retType: { kind: "unknown" }, env: typeEnv }
  const memberMap = new Map<string, ReturnType<typeof memberMeta>>()
  const neededHelpers = new Set(shaken ? [] : mod.preludeHelpers)
  for (const t of mod.types) {
    if (t.kind === "record" && t.fields.some((f) => f.type.kind === "option")) neededHelpers.add("Option")
    if (t.kind === "alias" && t.target.kind === "option") neededHelpers.add("Option")
  }
  for (const fn of [...(mod.helperFunctions ?? []), ...mod.functions]) {
    if (fn.returnType.kind === "option" || fn.params.some((p) => p.type.kind === "option")) neededHelpers.add("Option")
    if (fn.returnType.kind === "result" || fn.params.some((p) => p.type.kind === "result")) neededHelpers.add("Result")
  }
  const roots = new Map<string, readonly [number, number]>()
  const bodyLines: string[] = []
  for (const td of mod.types) bodyLines.push(emitTypeDecl(td))
  if (mod.types.length > 0) bodyLines.push("")
  for (const c of mod.consts) bodyLines.push(`  const ${c.name}: ${formatIrType(c.type)} := ${await emitExpr(c.value, constCtx)}`)
  if (mod.consts.length > 0) bodyLines.push("")

  for (const hf of mod.helperFunctions ?? []) {
    const hfLines = await emitFunction(hf, typeEnv, opts.isolateAssertions === true)
    bodyLines.push(...hfLines)
    bodyLines.push("")
  }
  for (const fn of mod.functions) {
    const fnLines = await emitFunction(fn, typeEnv, opts.isolateAssertions === true)
    const meta = memberMeta(fn)
    memberMap.set(fn.dafnyName, meta)
    memberMap.set(`${mod.name}.${fn.dafnyName}`, meta)
    if (fn.hasContracts && fn.isMethod) roots.set(mod.name + "." + fn.dafnyName, [bodyLines.length, bodyLines.length + fnLines.length])
    bodyLines.push(...fnLines)
    bodyLines.push("")
  }
  if (typeEnv.refinements) bodyLines.push(...typeEnv.refinements.declarations, ...typeEnv.refinements.methods.values())
  const bodyJoined = bodyLines.join("\n")
  for (const name of Object.keys(PRELUDE_SNIPPETS)) {
    if (bodyJoined.includes(`${name}(`) || new RegExp(`\\b${name}\\b`).test(bodyJoined)) neededHelpers.add(name)
  }
  if (/\b(?:None|Null|Some)\b/.test(bodyJoined)) neededHelpers.add("Option")
  if (/\b(?:Ok|Err)\b/.test(bodyJoined)) neededHelpers.add("Result")
  const usedPrelude = expandPrelude([...neededHelpers])

  const lines: string[] = [`// Generated by Screenproof ts-dafny compiler from ${mod.filePath}`, `module ${mod.name} {`]
  appendEmitHelpers(lines, usedPrelude, bodyJoined)
  const parts = frameProofParts(lines, bodyLines, roots, typeEnv.refinements?.methods)
  lines.push(...bodyLines, "}")
  return { dfySource: `${lines.join("\n")}\n`, memberMap, usedPrelude, ...parts }
}
