// Emits clean self-contained Dafny .dfy source from ts-dafny IR using TsPrelude definitions.
import { escapeDafnyString as escapeDafnyStringRaw } from "../emitter"
import { dafnySafeName } from "./lower-stmt-helpers"
import { formatIrType } from "./lower-types"
import { PRELUDE_SNIPPETS } from "./prelude-snippets"
import { treeShakeIrModule } from "./tree-shake"
import type { EmitDafnyResult, IrExpr, IrFunction, IrModule, IrStmt, IrType, IrTypeDecl } from "./types"

export interface EmitDafnyOptions {
  readonly treeShake?: boolean
}

interface EmitTypeEnv {
  readonly typeDecls: ReadonlyMap<string, IrTypeDecl>
  readonly fnReturnTypes: ReadonlyMap<string, IrType>
  readonly constTypes: ReadonlyMap<string, IrType>
}

interface EmitCtx {
  readonly realNames: ReadonlySet<string>
  readonly stringNames: ReadonlySet<string>
  readonly varTypes: ReadonlyMap<string, IrType>
  readonly retType: IrType
  readonly env: EmitTypeEnv
}

const STRING_PRELUDE_CALL_RE =
  /^(?:Str(?:Trim|TrimLeft|TrimRight|Slice|Substring|CharAt|Repeat|PadStart|PadEnd|Join|ToLower|ToUpper)|IntToString|NatToString|DigitToString|BoolToString)$/

const isStringIrType = (t: IrType | undefined, typeDecls: ReadonlyMap<string, IrTypeDecl>, seen = new Set<string>()): boolean => {
  if (t === undefined) return false
  if (t.kind === "prim") return t.name === "string"
  if (t.kind === "named" && !seen.has(t.name)) {
    seen.add(t.name)
    const decl = typeDecls.get(t.name)
    if (decl?.kind === "alias") return isStringIrType(decl.target, typeDecls, seen)
  }
  return false
}

const inferIrType = (e: IrExpr, ctx: EmitCtx): IrType | undefined => {
  switch (e.kind) {
    case "string":
      return { kind: "prim", name: "string" }
    case "var":
      return ctx.varTypes.get(e.name) ?? ctx.env.constTypes.get(e.name)
    case "result":
      return ctx.retType
    case "old":
      return inferIrType(e.expr, ctx)
    case "let":
      return inferIrType(e.body, ctx)
    case "ternary":
      return inferIrType(e.thenExpr, ctx) ?? inferIrType(e.elseExpr, ctx)
    case "binop":
      if (e.op === "+") {
        const lt = inferIrType(e.left, ctx)
        if (isStringIrType(lt, ctx.env.typeDecls)) return lt
        const rt = inferIrType(e.right, ctx)
        if (isStringIrType(rt, ctx.env.typeDecls)) return rt
      }
      return undefined
    case "call":
      if (e.name === "Some" && e.args[0] !== undefined) return { kind: "option", inner: inferIrType(e.args[0], ctx) ?? { kind: "unknown" } }
      if (STRING_PRELUDE_CALL_RE.test(e.name)) return { kind: "prim", name: "string" }
      return ctx.env.fnReturnTypes.get(e.name)
    case "field": {
      const owner = inferIrType(e.target, ctx)
      if (e.field === "value" && owner?.kind === "option") return owner.inner
      if (owner?.kind === "named") {
        const decl = ctx.env.typeDecls.get(owner.name)
        if (decl?.kind === "record") return decl.fields.find((f) => f.name === e.field)?.type
        if (decl?.kind === "datatype") {
          for (const v of decl.variants) {
            const f = v.fields.find((fl) => fl.name === e.field)
            if (f !== undefined) return f.type
          }
        }
      }
      return undefined
    }
    case "index": {
      const targetT = inferIrType(e.target, ctx)
      if (targetT?.kind === "seq") return targetT.elem
      if (targetT?.kind === "map") return targetT.value
      if (isStringIrType(targetT, ctx.env.typeDecls)) return { kind: "prim", name: "string" }
      return undefined
    }
    default:
      return undefined
  }
}

/** Pattern matching placeholder tokens emitted for unlowered TS types, expressions, or records. */
export const UNLOWERED_DFY_RE = /__UnresolvedType__|__Unlowerable__|__UnlowerableRecord__|\/\*\s*(?:unlowerable|unsupported-)/

const isOptIr = (e: IrExpr, ctx: EmitCtx): boolean => inferIrType(e, ctx)?.kind === "option"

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

const escapeDafnyString = (s: string): string => `"${escapeDafnyStringRaw(s)}"`

const formatReal = (n: number, raw?: string): string => {
  if (raw !== undefined && raw.includes(".")) return raw
  return Number.isInteger(n) ? `${n}.0` : String(n)
}

const exprMentionsReal = (e: IrExpr, realNames: ReadonlySet<string>): boolean => {
  switch (e.kind) {
    case "real":
      return true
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

const emitExpr = (e: IrExpr, ctx: EmitCtx, coerceReal = false): string => {
  const { realNames } = ctx
  switch (e.kind) {
    case "int":
      return coerceReal ? `${e.raw ?? e.value}.0` : (e.raw ?? String(e.value))
    case "real":
      return formatReal(e.value, e.raw)
    case "bool":
      return e.value ? "true" : "false"
    case "string":
      return escapeDafnyString(e.value)
    case "null":
      return "None"
    case "result":
      return "result"
    case "var":
      return e.name
    case "old":
      return `old(${emitExpr(e.expr, ctx)})`
    case "field":
      return `${emitExpr(e.target, ctx)}.${dafnySafeName(e.field)}`
    case "index": {
      const targetStr = emitExpr(e.target, ctx)
      const idxStr = emitExpr(e.index, ctx)
      if (isStringIrExpr(e.target, ctx)) {
        if (e.index.kind === "int" && e.index.raw === undefined) return `${targetStr}[${e.index.value}..${e.index.value + 1}]`
        if (e.index.kind === "var") return `${targetStr}[${e.index.name}..${e.index.name} + 1]`
        return `${targetStr}[${idxStr}..(${idxStr}) + 1]`
      }
      return `${targetStr}[${idxStr}]`
    }
    case "len":
      return `|${emitExpr(e.target, ctx)}|`
    case "unop":
      return e.op === "!" ? `!(${emitExpr(e.expr, ctx)})` : `-(${emitExpr(e.expr, ctx, coerceReal)})`
    case "binop": {
      if (e.op === "%" && !exprMentionsReal(e.left, realNames) && !exprMentionsReal(e.right, realNames)) {
        return `JsMod(${emitExpr(e.left, ctx)}, ${emitExpr(e.right, ctx)})`
      }
      if (e.op === "/" && !coerceReal && !exprMentionsReal(e.left, realNames) && !exprMentionsReal(e.right, realNames)) {
        // Exact JS integer division idiom: (a - (a % b)) / b == JsIntDiv(a, b).
        if (
          e.left.kind === "binop" &&
          e.left.op === "-" &&
          e.left.right.kind === "binop" &&
          e.left.right.op === "%" &&
          emitExpr(e.left.left, ctx) === emitExpr(e.left.right.left, ctx) &&
          emitExpr(e.right, ctx) === emitExpr(e.left.right.right, ctx)
        ) {
          return `JsIntDiv(${emitExpr(e.left.left, ctx)}, ${emitExpr(e.right, ctx)})`
        }
        return `((${emitExpr(e.left, ctx)} as real) / (${emitExpr(e.right, ctx)} as real))`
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
      const l = emitExpr(leftExpr, ctx, needReal)
      const r = emitExpr(rightExpr, ctx, needReal)
      return `(${l} ${e.op} ${r})`
    }
    case "ternary": {
      const tOpt = e.thenExpr.kind === "null" || isOptIr(e.thenExpr, ctx)
      const fOpt = e.elseExpr.kind === "null" || isOptIr(e.elseExpr, ctx)
      const thenBranch = fOpt && !tOpt ? wrapOpt(e.thenExpr, ctx) : e.thenExpr
      const elseBranch = tOpt && !fOpt ? wrapOpt(e.elseExpr, ctx) : e.elseExpr
      const needReal = coerceReal || exprMentionsReal(thenBranch, realNames) || exprMentionsReal(elseBranch, realNames)
      return `(if ${emitExpr(e.cond, ctx)} then ${emitExpr(thenBranch, ctx, needReal)} else ${emitExpr(elseBranch, ctx, needReal)})`
    }
    case "let": {
      const valType = inferIrType(e.value, ctx)
      const nextStrings = new Set(ctx.stringNames)
      const nextVarTypes = new Map(ctx.varTypes)
      if (isStringIrType(valType, ctx.env.typeDecls)) nextStrings.add(e.name)
      else nextStrings.delete(e.name)
      if (valType !== undefined) nextVarTypes.set(e.name, valType)
      else nextVarTypes.delete(e.name)
      const bodyCtx: EmitCtx = { ...ctx, stringNames: nextStrings, varTypes: nextVarTypes }
      return `(var ${e.name} := ${emitExpr(e.value, ctx)}; ${emitExpr(e.body, bodyCtx, coerceReal)})`
    }
    case "call":
      if ((e.name === "MathFloor" || e.name === "MathCeil" || e.name === "MathTrunc" || e.name === "MathRound") && e.args.length === 1) {
        const arg0 = e.args[0]!
        if (arg0.kind === "binop" && arg0.op === "/") {
          const l = exprMentionsReal(arg0.left, realNames) ? emitExpr(arg0.left, ctx, true) : `(${emitExpr(arg0.left, ctx)} as real)`
          const r = exprMentionsReal(arg0.right, realNames) ? emitExpr(arg0.right, ctx, true) : `(${emitExpr(arg0.right, ctx)} as real)`
          return `${e.name}((${l} / ${r}))`
        }
        return `${e.name}((${emitExpr(arg0, ctx, true)}) as real)`
      }
      return `${e.name}(${e.args.map((a) => emitExpr(a, ctx)).join(", ")})`
    case "seq":
      return `[${e.elems.map((el) => emitExpr(el, ctx, coerceReal)).join(", ")}]`
    case "set":
      return `{${e.elems.map((el) => emitExpr(el, ctx)).join(", ")}}`
    case "map":
      return `map[${e.entries.map((en) => `${emitExpr(en.key, ctx)} := ${emitExpr(en.value, ctx)}`).join(", ")}]`
    case "tuple":
      return `(${e.elems.map((el) => emitExpr(el, ctx)).join(", ")})`
    case "record":
      return e.typeName.length > 0 ? `${e.typeName}(${e.fields.map((f) => emitExpr(f.value, ctx)).join(", ")})` : `/* unlowerable-record */ __UnlowerableRecord__`
    case "recordUpdate":
      return `${emitExpr(e.base, ctx)}.(${e.updates.map((u) => `${dafnySafeName(u.name)} := ${emitExpr(u.value, ctx)}`).join(", ")})`
    case "datatypeCtor":
      return `${e.ctorName}(${e.args.map((a) => emitExpr(a.value, ctx)).join(", ")})`
    case "isVariant":
      return `${emitExpr(e.target, ctx)}.${e.ctorName}?`
    case "quant": {
      const nextStrings = new Set(ctx.stringNames)
      const nextVarTypes = new Map(ctx.varTypes)
      for (const v of e.vars) {
        if (isStringIrType(v.type, ctx.env.typeDecls)) nextStrings.add(v.name)
        else nextStrings.delete(v.name)
        if (v.type !== undefined) nextVarTypes.set(v.name, v.type)
        else nextVarTypes.delete(v.name)
      }
      const bodyCtx: EmitCtx = { ...ctx, stringNames: nextStrings, varTypes: nextVarTypes }
      const vars = e.vars.map((v) => (v.type !== undefined ? `${v.name}: ${formatIrType(v.type)}` : v.name)).join(", ")
      return `(${e.quantifier} ${vars} :: ${emitExpr(e.body, bodyCtx)})`
    }
    case "raw":
      return e.code
  }
}

const cloneEmitCtx = (ctx: EmitCtx): EmitCtx => ({ ...ctx, stringNames: new Set(ctx.stringNames), varTypes: new Map(ctx.varTypes) })

const emitStmt = (s: IrStmt, indent: string, ctx: EmitCtx, retIsReal: boolean, isVoid: boolean, loopStep: readonly IrStmt[] = []): readonly string[] => {
  switch (s.kind) {
    case "varDecl": {
      const ty = s.type !== undefined ? `: ${formatIrType(s.type)}` : ""
      const initExpr = s.init !== undefined && s.type?.kind === "option" ? wrapOpt(s.init, ctx) : s.init
      const out =
        initExpr === undefined
          ? [`${indent}var ${s.name}${ty};`]
          : [`${indent}var ${s.name}${ty} := ${emitExpr(initExpr, ctx, s.type?.kind === "prim" && s.type.name === "real")};`]
      const inferred = s.type ?? (s.init !== undefined ? inferIrType(s.init, ctx) : undefined)
      const strings = ctx.stringNames as Set<string>
      const varTypes = ctx.varTypes as Map<string, IrType>
      if (isStringIrType(inferred, ctx.env.typeDecls)) strings.add(s.name)
      else strings.delete(s.name)
      if (inferred !== undefined) varTypes.set(s.name, inferred)
      else varTypes.delete(s.name)
      return out
    }
    case "assign":
      return s.index !== undefined
        ? [`${indent}${s.target} := ${s.target}[${emitExpr(s.index, ctx)} := ${emitExpr(s.value, ctx)}];`]
        : [`${indent}${s.target} := ${emitExpr(s.value, ctx, ctx.realNames.has(s.target))};`]
    case "return": {
      if (s.value === undefined || isVoid) return [`${indent}return;`]
      const val = ctx.retType.kind === "option" ? wrapOpt(s.value, ctx) : s.value
      return [`${indent}result := ${emitExpr(val, ctx, retIsReal)};`, `${indent}return;`]
    }
    case "break":
      return [`${indent}break;`]
    case "continue":
      return [...loopStep.flatMap((st) => emitStmt(st, indent, ctx, retIsReal, isVoid)), `${indent}continue;`]
    case "assert":
      return [`${indent}assert ${emitExpr(s.expr, ctx)};`]
    case "ghost":
      return [`${indent}ghost ${s.code}`]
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
      return [`${indent}${emitExpr(s.expr, ctx)};`]
    case "block": {
      const blockCtx = cloneEmitCtx(ctx)
      return [`${indent}{`, ...s.stmts.flatMap((st) => emitStmt(st, `${indent}  `, blockCtx, retIsReal, isVoid, loopStep)), `${indent}}`]
    }
    case "if": {
      const lines = [`${indent}if ${emitExpr(s.cond, ctx)} {`]
      const thenCtx = cloneEmitCtx(ctx)
      for (const st of s.thenBranch) lines.push(...emitStmt(st, `${indent}  `, thenCtx, retIsReal, isVoid, loopStep))
      if (s.elseBranch !== undefined && s.elseBranch.length > 0) {
        lines.push(`${indent}} else {`)
        const elseCtx = cloneEmitCtx(ctx)
        for (const st of s.elseBranch) lines.push(...emitStmt(st, `${indent}  `, elseCtx, retIsReal, isVoid, loopStep))
      }
      lines.push(`${indent}}`)
      return lines
    }
    case "while": {
      const lines = [`${indent}while ${emitExpr(s.cond, ctx)}`]
      for (const inv of s.invariants) lines.push(`${indent}  invariant ${emitExpr(inv, ctx)}`)
      if (s.decreases.length > 0) lines.push(`${indent}  decreases ${s.decreases.map((dec) => emitExpr(dec, ctx)).join(", ")}`)
      lines.push(`${indent}{`)
      const bodyCtx = cloneEmitCtx(ctx)
      const step = s.step ?? []
      for (const st of s.body) lines.push(...emitStmt(st, `${indent}  `, bodyCtx, retIsReal, isVoid, step))
      for (const st of step) lines.push(...emitStmt(st, `${indent}  `, bodyCtx, retIsReal, isVoid))
      lines.push(`${indent}}`)
      return lines
    }
  }
}

const emitTypeDecl = (d: IrTypeDecl): string => {
  const tp = d.kind !== "opaque" && d.typeParams.length > 0 ? `<${d.typeParams.join(", ")}>` : ""
  switch (d.kind) {
    case "alias":
      return `  type ${d.name}${tp} = ${formatIrType(d.target)}`
    case "record":
      return `  datatype ${d.name}${tp} = ${d.name}(${d.fields.map((f) => `${dafnySafeName(f.name)}: ${formatIrType(f.type)}`).join(", ")})`
    case "datatype":
      return `  datatype ${d.name}${tp} = ${d.variants.map((v) => (v.fields.length > 0 ? `${v.name}(${v.fields.map((f) => `${dafnySafeName(f.name)}: ${formatIrType(f.type)}`).join(", ")})` : v.name)).join(" | ")}`
    case "opaque":
      return `  type ${d.name}`
  }
}

const expandPrelude = (requested: readonly string[]): readonly string[] => {
  const ordered: string[] = []
  const visited = new Set<string>()
  const add = (name: string): void => {
    if (visited.has(name)) return
    const spec = PRELUDE_SNIPPETS[name]
    if (spec === undefined) return
    visited.add(name)
    for (const dep of spec.deps) add(dep)
    ordered.push(name)
  }
  for (const r of requested) add(r)
  return ordered
}

const emitFunction = (fn: IrFunction, env: EmitTypeEnv): readonly string[] => {
  const tp = fn.typeParams.length > 0 ? `<${fn.typeParams.join(", ")}>` : ""
  const params = fn.params.map((p) => `${p.name}: ${formatIrType(p.type)}`).join(", ")
  const isVoid = fn.returnType.kind === "prim" && fn.returnType.name === "unit"
  const retIsReal = fn.returnType.kind === "prim" && fn.returnType.name === "real"
  const realNames = new Set(fn.params.filter((p) => p.type.kind === "prim" && p.type.name === "real").map((p) => p.name))
  const stringNames = new Set(fn.params.filter((p) => isStringIrType(p.type, env.typeDecls)).map((p) => p.name))
  const varTypes = new Map(fn.params.map((p) => [p.name, p.type]))
  const ctx: EmitCtx = { realNames, stringNames, varTypes, retType: fn.returnType, env }

  const lines: string[] = []
  if (fn.isMethod || fn.bodyExpr === undefined) {
    const returnsClause = isVoid ? "" : ` returns (result: ${formatIrType(fn.returnType)})`
    lines.push(`  method ${fn.dafnyName}${tp}(${params})${returnsClause}`)
    for (const req of fn.requires) lines.push(`    requires ${emitExpr(req, ctx)}`)
    for (const ens of fn.ensures) lines.push(`    ensures ${emitExpr(ens, ctx)}`)
    for (const dec of fn.decreases) lines.push(`    decreases ${emitExpr(dec, ctx)}`)
    lines.push("  {")
    for (const st of fn.body) lines.push(...emitStmt(st, "    ", ctx, retIsReal, isVoid))
    lines.push("  }")
  } else {
    lines.push(`  function ${fn.dafnyName}${tp}(${params}): (result: ${formatIrType(fn.returnType)})`)
    for (const req of fn.requires) lines.push(`    requires ${emitExpr(req, ctx)}`)
    for (const ens of fn.ensures) lines.push(`    ensures ${emitExpr(ens, ctx)}`)
    for (const dec of fn.decreases) lines.push(`    decreases ${emitExpr(dec, ctx)}`)
    lines.push("  {")
    const bodyExpr = fn.returnType.kind === "option" ? wrapOpt(fn.bodyExpr, ctx) : fn.bodyExpr
    lines.push(`    ${emitExpr(bodyExpr, ctx, retIsReal)}`)
    lines.push("  }")
  }
  return lines
}

/** Emit a standalone Dafny `.dfy` program from a lowered `IrModule`. */
export const emitTsModuleDafny = (rawMod: IrModule, opts: EmitDafnyOptions = {}): EmitDafnyResult => {
  const shaken = opts.treeShake === true && rawMod.functions.some((f) => f.hasContracts)
  const mod = shaken ? treeShakeIrModule(rawMod) : rawMod
  const typeEnv: EmitTypeEnv = {
    typeDecls: new Map(mod.types.map((t) => [t.name, t])),
    fnReturnTypes: new Map([...(mod.helperFunctions ?? []), ...mod.functions].map((f) => [f.dafnyName, f.returnType])),
    constTypes: new Map(mod.consts.map((c) => [c.name, c.type])),
  }
  const constCtx: EmitCtx = { realNames: new Set(), stringNames: new Set(), varTypes: new Map(), retType: { kind: "unknown" }, env: typeEnv }
  const memberMap = new Map<
    string,
    {
      readonly name: string
      readonly line: number
      readonly filePath: string
      readonly params?: readonly string[]
      readonly isMethod?: boolean
      readonly hasReturn?: boolean
      readonly ensuresText?: readonly string[]
    }
  >()
  const neededHelpers = new Set(shaken ? [] : mod.preludeHelpers)
  for (const t of mod.types) {
    if (t.kind === "record" && t.fields.some((f) => f.type.kind === "option")) neededHelpers.add("Option")
    if (t.kind === "alias" && t.target.kind === "option") neededHelpers.add("Option")
  }
  for (const fn of [...(mod.helperFunctions ?? []), ...mod.functions]) {
    if (fn.returnType.kind === "option" || fn.params.some((p) => p.type.kind === "option")) neededHelpers.add("Option")
    if (fn.returnType.kind === "result" || fn.params.some((p) => p.type.kind === "result")) neededHelpers.add("Result")
  }
  const bodyLines: string[] = []
  for (const td of mod.types) bodyLines.push(emitTypeDecl(td))
  if (mod.types.length > 0) bodyLines.push("")
  for (const c of mod.consts) bodyLines.push(`  const ${c.name}: ${formatIrType(c.type)} := ${emitExpr(c.value, constCtx)}`)
  if (mod.consts.length > 0) bodyLines.push("")

  const contractLines = mod.functions
    .filter((f) => f.hasContracts)
    .map((f) => emitFunction(f, typeEnv).join("\n"))
    .join("\n")
  for (const hf of mod.helperFunctions ?? []) {
    const hfLines = emitFunction(hf, typeEnv)
    if (UNLOWERED_DFY_RE.test(hfLines.join("\n")) && !new RegExp(`\\b${hf.dafnyName}\\b`).test(contractLines)) continue
    bodyLines.push(...hfLines)
    bodyLines.push("")
  }
  for (const fn of mod.functions) {
    const fnLines = emitFunction(fn, typeEnv)
    if (!fn.hasContracts && UNLOWERED_DFY_RE.test(fnLines.join("\n")) && !new RegExp(`\\b${fn.dafnyName}\\b`).test(contractLines)) continue
    const meta = {
      name: fn.name,
      line: fn.line,
      filePath: fn.filePath,
      params: fn.params.map((p) => p.name),
      isMethod: fn.isMethod || fn.bodyExpr === undefined,
      hasReturn: !(fn.returnType.kind === "prim" && fn.returnType.name === "unit"),
      ...(fn.ensuresText !== undefined ? { ensuresText: fn.ensuresText } : {}),
    }
    memberMap.set(fn.dafnyName, meta)
    memberMap.set(`${mod.name}.${fn.dafnyName}`, meta)
    bodyLines.push(...fnLines)
    bodyLines.push("")
  }
  const bodyJoined = bodyLines.join("\n")
  for (const name of Object.keys(PRELUDE_SNIPPETS)) {
    if (bodyJoined.includes(`${name}(`) || new RegExp(`\\b${name}\\b`).test(bodyJoined)) neededHelpers.add(name)
  }
  if (/\b(?:None|Some)\b/.test(bodyJoined)) neededHelpers.add("Option")
  if (/\b(?:Ok|Err)\b/.test(bodyJoined)) neededHelpers.add("Result")
  const usedPrelude = expandPrelude([...neededHelpers])

  const lines: string[] = [`// Generated by Screenproof ts-dafny compiler from ${mod.filePath}`, `module ${mod.name} {`]
  if (usedPrelude.length > 0) {
    lines.push("  // --- TsPrelude helpers (verified in specs/core/TsPrelude.dfy) ---")
    for (const h of usedPrelude) lines.push(`  ${PRELUDE_SNIPPETS[h]!.code}`)
    lines.push("")
  }
  lines.push(...bodyLines)
  lines.push("}")

  return { dfySource: `${lines.join("\n")}\n`, memberMap, usedPrelude }
}
