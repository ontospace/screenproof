// Dafny expression, identifier, and type rendering helpers for emitter.ts.
import { inferExprTypeSimple, refTypeKey, resolveHirType, type RefTypeEntry } from "./emitter-refs"
import type { HirExpr, HirType } from "./hir"

const DAFNY_KEYWORDS = new Set([
  "invariant",
  "decreases",
  "requires",
  "ensures",
  "reads",
  "modifies",
  "exists",
  "forall",
  "assert",
  "assume",
  "calc",
  "match",
  "case",
  "type",
  "datatype",
  "newtype",
  "const",
  "function",
  "predicate",
  "lemma",
  "method",
  "class",
  "trait",
  "module",
  "import",
  "export",
  "var",
  "returns",
  "yields",
  "this",
  "old",
  "fresh",
  "allocated",
  "unchanged",
  "null",
  "true",
  "false",
  "in",
  "is",
  "as",
  "label",
  "expect",
  "reveal",
  "by",
  "then",
  "else",
])

/** Sanitize a JS/TS identifier for Dafny syntax and keyword collisions. */
export const sanitizeIdent = (raw: string): string => {
  const cleaned = raw.replaceAll(/[^A-Za-z0-9_]/g, "_")
  if (cleaned.length === 0) return "v"
  const valid = /^[A-Za-z_]/.test(cleaned) ? cleaned : `v_${cleaned}`
  return DAFNY_KEYWORDS.has(valid) ? `sp_${valid}` : valid
}

/** Build the Dafny constructor name for a discriminated union variant. */
export const variantCtor = (typeName: string, tag: string): string => `${sanitizeIdent(typeName)}_${sanitizeIdent(tag)}`

/** Escape special characters for inclusion inside a Dafny string literal (without surrounding quotes). */
export const escapeDafnyString = (value: string): string =>
  value.replaceAll("\\", "\\\\").replaceAll('"', '\\"').replaceAll("\n", "\\n").replaceAll("\r", "\\r").replaceAll("\t", "\\t")

/** Canonical sorted field-name signature for structural record lookup. */
export const fieldSig = (names: readonly string[]): string => [...names].sort().join("|")

/** Register a record signature, marking collisions as `null` so emission never guesses between identical field sets. */
export const registerRecordSig = (map: Map<string, string | null>, sig: string, name: string): void => {
  if (map.has(sig) && map.get(sig) !== name) map.set(sig, null)
  else map.set(sig, name)
}

/** Render an HIR type to Dafny syntax, applying reference-identity wrappers unless `skipOuterWrap` is set. */
export const renderType = (t: HirType, refs: ReadonlyMap<string, RefTypeEntry>, unsupported?: string[], skipOuterWrap = false): string => {
  if (!skipOuterWrap) {
    const key = refTypeKey(t)
    const entry = key !== undefined ? refs.get(key) : undefined
    if (entry !== undefined) return entry.wrapperName
  }
  switch (t.kind) {
    case "int":
      return "int"
    case "real":
      return "real"
    case "bool":
      return "bool"
    case "string":
      return "string"
    case "void":
      return "()"
    case "ref":
      return sanitizeIdent(t.name)
    case "array":
      return `seq<${renderType(t.element, refs, unsupported)}>`
    default:
      unsupported?.push(`unlowerable type kind '${t.kind}'`)
      return "int"
  }
}

const defaultValue = (t: HirType): string => {
  switch (t.kind) {
    case "int":
      return "0"
    case "real":
      return "0.0"
    case "bool":
      return "false"
    case "string":
      return '""'
    case "array":
      return "[]"
    default:
      return "0"
  }
}

export interface EmitCtx {
  readonly types: ReadonlyMap<string, HirType>
  readonly unionTagFields: ReadonlyMap<string, { readonly typeName: string; readonly tagField: string; readonly tags: readonly string[] }>
  readonly recordByFields: ReadonlyMap<string, string | null>
  readonly fnParams: ReadonlyMap<string, readonly HirType[]>
  readonly fnRets: ReadonlyMap<string, HirType>
  readonly refs: ReadonlyMap<string, RefTypeEntry>
  readonly varTypes: Map<string, HirType>
  readonly unsupported: string[]
  readonly freshBaseExpr?: string
  readonly stateTypeName?: string
  readonly isWrappedUpdate: boolean
  allocIndex: number
}

const refEntryFor = (ctx: EmitCtx, t: HirType | undefined): RefTypeEntry | undefined => {
  const key = t !== undefined ? refTypeKey(t) : undefined
  return key !== undefined ? ctx.refs.get(key) : undefined
}

const nextFreshId = (ctx: EmitCtx): string => {
  const idx = ctx.allocIndex
  ctx.allocIndex += 1
  if (ctx.freshBaseExpr === undefined) return String(idx)
  return idx === 0 ? ctx.freshBaseExpr : `(${ctx.freshBaseExpr} + ${idx})`
}

const inferUnionRef = (ctx: EmitCtx, expr: HirExpr): { readonly typeName: string; readonly tagField: string; readonly tags: readonly string[] } | undefined => {
  const inferred = inferExprTypeSimple(expr, ctx.varTypes, ctx.types, ctx.fnRets)
  if (inferred?.kind === "ref") return ctx.unionTagFields.get(inferred.name)
  return undefined
}

const isRefValExpr = (ctx: EmitCtx, expr: HirExpr): boolean => {
  const t = inferExprTypeSimple(expr, ctx.varTypes, ctx.types, ctx.fnRets)
  return refEntryFor(ctx, t) !== undefined
}

const renderRecordFields = (
  ctx: EmitCtx,
  typeName: string,
  fields: readonly { readonly name: string; readonly type: HirType }[],
  exprFields: readonly { readonly name: string; readonly value: HirExpr }[],
  wrapIfRef: boolean
): string => {
  const args = fields.map((ef) => {
    const hit = exprFields.find((f) => f.name === ef.name)
    return hit !== undefined ? renderExpr(ctx, hit.value, ef.type) : defaultValue(ef.type)
  })
  const constructed = `${sanitizeIdent(typeName)}(${args.join(", ")})`
  if (wrapIfRef) {
    const refEntry = refEntryFor(ctx, { kind: "ref", name: typeName })
    if (refEntry !== undefined) return `${refEntry.wrapperName}(${nextFreshId(ctx)}, ${constructed})`
  }
  return constructed
}

/** Render an HIR expression to Dafny with expected-type propagation and reference-identity allocation tracking. */
export const renderExpr = (ctx: EmitCtx, expr: HirExpr, expectedType?: HirType): string => {
  switch (expr.kind) {
    case "int":
      return String(Math.trunc(expr.value))
    case "real":
      return Number.isInteger(expr.value) ? `${expr.value}.0` : String(expr.value)
    case "bool":
      return expr.value ? "true" : "false"
    case "string":
      return `"${escapeDafnyString(expr.value)}"`
    case "var":
      return sanitizeIdent(expr.name)
    case "len": {
      const targetStr = renderExpr(ctx, expr.target)
      return `|${isRefValExpr(ctx, expr.target) ? `${targetStr}.val` : targetStr}|`
    }
    case "index": {
      const targetStr = renderExpr(ctx, expr.target)
      return `${isRefValExpr(ctx, expr.target) ? `${targetStr}.val` : targetStr}[${renderExpr(ctx, expr.index)}]`
    }
    case "field": {
      const targetStr = renderExpr(ctx, expr.target)
      return `${isRefValExpr(ctx, expr.target) ? `${targetStr}.val` : targetStr}.${sanitizeIdent(expr.field)}`
    }
    case "unop":
      return `(${expr.op}${renderExpr(ctx, expr.expr)})`
    case "binop": {
      if (expr.op === "==" || expr.op === "!=") {
        const checkDisc = (side: HirExpr, other: HirExpr): string | undefined => {
          if (side.kind === "field" && other.kind === "string") {
            const info = inferUnionRef(ctx, side.target)
            if (info !== undefined && side.field === info.tagField) {
              const targetStr = renderExpr(ctx, side.target)
              const pred = `${isRefValExpr(ctx, side.target) ? `${targetStr}.val` : targetStr}.${variantCtor(info.typeName, other.value)}?`
              return expr.op === "==" ? pred : `!(${pred})`
            }
          }
          return undefined
        }
        const disc = checkDisc(expr.left, expr.right) ?? checkDisc(expr.right, expr.left)
        if (disc !== undefined) return disc

        const lt = inferExprTypeSimple(expr.left, ctx.varTypes, ctx.types, ctx.fnRets)
        const rt = inferExprTypeSimple(expr.right, ctx.varTypes, ctx.types, ctx.fnRets)
        const lRef = refEntryFor(ctx, lt)
        const rRef = refEntryFor(ctx, rt)
        const sharedExpected = lRef?.innerType ?? rRef?.innerType ?? lt ?? rt
        if (lRef !== undefined || rRef !== undefined) {
          const leftStr = renderExpr(ctx, expr.left, sharedExpected)
          const rightStr = renderExpr(ctx, expr.right, sharedExpected)
          return `(${leftStr}.id ${expr.op} ${rightStr}.id)`
        }
      }
      if (expr.op === "/" || expr.op === "%") {
        ctx.unsupported.push(`unsupported binary operator '${expr.op}' (JS float/truncating semantics diverge from Dafny integer arithmetic)`)
        return "0"
      }
      return `(${renderExpr(ctx, expr.left)} ${expr.op} ${renderExpr(ctx, expr.right)})`
    }
    case "if":
      return `(if ${renderExpr(ctx, expr.cond)} then ${renderExpr(ctx, expr.thenExpr, expectedType)} else ${renderExpr(ctx, expr.elseExpr, expectedType)})`
    case "let": {
      const inferredVal = expr.valueType ?? inferExprTypeSimple(expr.value, ctx.varTypes, ctx.types, ctx.fnRets)
      const valStr = renderExpr(ctx, expr.value, inferredVal)
      const prev = ctx.varTypes.get(expr.name)
      if (inferredVal !== undefined) ctx.varTypes.set(expr.name, inferredVal)
      const bodyStr = renderExpr(ctx, expr.body, expectedType)
      if (prev === undefined) ctx.varTypes.delete(expr.name)
      else ctx.varTypes.set(expr.name, prev)
      return `(var ${sanitizeIdent(expr.name)} := ${valStr}; ${bodyStr})`
    }
    case "array": {
      const elemExpected = expectedType?.kind === "array" ? expectedType.element : undefined
      const items = `[${expr.items.map((item) => renderExpr(ctx, item, elemExpected)).join(", ")}]`
      const refEntry = refEntryFor(ctx, expectedType) ?? refEntryFor(ctx, inferExprTypeSimple(expr, ctx.varTypes, ctx.types, ctx.fnRets))
      return refEntry !== undefined ? `${refEntry.wrapperName}(${nextFreshId(ctx)}, ${items})` : items
    }
    case "quant": {
      const q = expr.quantifier
      const op = q === "forall" ? "==>" : "&&"
      const srcStr = renderExpr(ctx, expr.source)
      const seqStr = isRefValExpr(ctx, expr.source) ? `${srcStr}.val` : srcStr
      return `(${q} ${sanitizeIdent(expr.param)} :: ${sanitizeIdent(expr.param)} in ${seqStr} ${op} ${renderExpr(ctx, expr.body)})`
    }
    case "call": {
      const paramTys = ctx.fnParams.get(expr.name)
      const args = expr.args.map((a, i) => renderExpr(ctx, a, paramTys?.[i]))
      if (expr.name === "Math.min" && args.length === 2) return `(if ${args[0]} <= ${args[1]} then ${args[0]} else ${args[1]})`
      if (expr.name === "Math.max" && args.length === 2) return `(if ${args[0]} >= ${args[1]} then ${args[0]} else ${args[1]})`
      if (expr.name === "Math.abs" && args.length === 1) return `(if ${args[0]} >= 0 then ${args[0]} else -(${args[0]}))`
      if (expr.name === "Number.isSafeInteger" && args.length === 1) return `SpIsSafeInt(${args[0]})`
      return `${sanitizeIdent(expr.name)}(${args.join(", ")})`
    }
    case "update": {
      const resolvedExpected = resolveHirType(expectedType ?? inferExprTypeSimple(expr.base, ctx.varTypes, ctx.types, ctx.fnRets), ctx.types)
      const fieldMap = resolvedExpected?.kind === "record" ? new Map(resolvedExpected.fields.map((f) => [f.name, f.type])) : undefined
      const baseRef = refEntryFor(ctx, expectedType ?? inferExprTypeSimple(expr.base, ctx.varTypes, ctx.types, ctx.fnRets))
      const baseRaw = renderExpr(ctx, expr.base, expectedType)
      const base = baseRef !== undefined ? `${baseRaw}.val` : baseRaw
      const parts = expr.updates.map((u) => `${sanitizeIdent(u.name)} := ${renderExpr(ctx, u.value, fieldMap?.get(u.name))}`)
      const updated = parts.length === 0 ? base : `${base}.(${parts.join(", ")})`
      return baseRef !== undefined ? `${baseRef.wrapperName}(${nextFreshId(ctx)}, ${updated})` : updated
    }
    case "record": {
      if (ctx.isWrappedUpdate && expr.fields.some((f) => f.name === "state") && expr.fields.length <= 2) {
        const stateField = expr.fields.find((f) => f.name === "state")!
        const stateExpected = ctx.stateTypeName !== undefined ? ({ kind: "ref", name: ctx.stateTypeName } as const) : undefined
        return `TransitionResult(${renderExpr(ctx, stateField.value, stateExpected)})`
      }
      const explicitName = expr.typeName ?? (expectedType?.kind === "ref" ? expectedType.name : undefined)
      if (explicitName !== undefined) {
        const expected = ctx.types.get(explicitName)
        if (expected?.kind === "union") {
          const tagEntry = expr.fields.find((f) => f.name === expected.tagField)
          if (tagEntry?.value.kind === "string") {
            const variant = expected.variants.find((v) => v.tag === (tagEntry.value as { kind: "string"; value: string }).value)
            if (variant !== undefined) {
              const args = variant.fields.map((vf) => {
                const hit = expr.fields.find((f) => f.name === vf.name)
                return hit !== undefined ? renderExpr(ctx, hit.value, vf.type) : defaultValue(vf.type)
              })
              const constructed = `${variantCtor(explicitName, variant.tag)}(${args.join(", ")})`
              const refEntry = refEntryFor(ctx, { kind: "ref", name: explicitName })
              return refEntry !== undefined ? `${refEntry.wrapperName}(${nextFreshId(ctx)}, ${constructed})` : constructed
            }
          }
        }
        if (expected?.kind === "record") return renderRecordFields(ctx, explicitName, expected.fields, expr.fields, true)
      }
      const sig = fieldSig(expr.fields.map((f) => f.name))
      const matchedName = ctx.recordByFields.get(sig)
      if (matchedName === null) {
        ctx.unsupported.push(`ambiguous untyped record literal with fields [${expr.fields.map((f) => f.name).join(", ")}] matches multiple declared types`)
        return "0"
      }
      if (matchedName !== undefined) {
        const matched = ctx.types.get(matchedName)
        if (matched?.kind === "record") return renderRecordFields(ctx, matchedName, matched.fields, expr.fields, true)
      }
      ctx.unsupported.push(`untyped record literal with fields [${expr.fields.map((f) => f.name).join(", ")}]`)
      return "0"
    }
  }
}
