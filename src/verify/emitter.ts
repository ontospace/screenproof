// Unified HIR to Dafny .dfy emitter with zero lemmascript runtime dependency.
import type { HirExpr, HirFunction, HirModule, HirType } from "./hir"

/** Options for `emitDafnyFromHir`. */
export interface EmitDafnyOptions {
  readonly moduleName?: string
  readonly emitPreservationLemmas?: boolean
  readonly emitLawLemmas?: boolean
}

/** Output produced by `emitDafnyFromHir`. */
export interface EmitDafnyResult {
  readonly ok: boolean
  readonly dfy: string
  readonly lemmaNames: readonly string[]
  readonly assertionCount: number
  readonly unsupported: readonly string[]
}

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

const sanitizeIdent = (raw: string): string => {
  const cleaned = raw.replaceAll(/[^A-Za-z0-9_]/g, "_")
  if (cleaned.length === 0) return "v"
  const valid = /^[A-Za-z_]/.test(cleaned) ? cleaned : `v_${cleaned}`
  return DAFNY_KEYWORDS.has(valid) ? `sp_${valid}` : valid
}

const variantCtor = (typeName: string, tag: string): string => `${sanitizeIdent(typeName)}_${sanitizeIdent(tag)}`

/** Escape special characters for inclusion inside a Dafny string literal (without surrounding quotes). */
export const escapeDafnyString = (value: string): string =>
  value.replaceAll("\\", "\\\\").replaceAll('"', '\\"').replaceAll("\n", "\\n").replaceAll("\r", "\\r").replaceAll("\t", "\\t")

interface EmitCtx {
  readonly types: ReadonlyMap<string, HirType>
  readonly unionTagFields: ReadonlyMap<string, { readonly typeName: string; readonly tagField: string; readonly tags: readonly string[] }>
  readonly recordByFields: ReadonlyMap<string, string>
  readonly paramTypes: Map<string, string>
  readonly unsupported: string[]
}

const fieldSig = (names: readonly string[]): string => [...names].sort().join("|")

const renderType = (t: HirType, unsupported?: string[]): string => {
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
      return `seq<${renderType(t.element, unsupported)}>`
    default:
      unsupported?.push(`unlowerable type kind '${t.kind}'`)
      return "int"
  }
}

const inferUnionRef = (ctx: EmitCtx, expr: HirExpr): { readonly typeName: string; readonly tagField: string; readonly tags: readonly string[] } | undefined => {
  if (expr.kind === "var") {
    const tName = ctx.paramTypes.get(expr.name) ?? ctx.paramTypes.get(expr.name.replace(/_\d+$/, ""))
    if (tName !== undefined) return ctx.unionTagFields.get(tName)
  }
  return undefined
}

const renderExpr = (ctx: EmitCtx, expr: HirExpr, expectedTypeName?: string): string => {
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
    case "len":
      return `|${renderExpr(ctx, expr.target)}|`
    case "index":
      return `${renderExpr(ctx, expr.target)}[${renderExpr(ctx, expr.index)}]`
    case "field":
      return `${renderExpr(ctx, expr.target)}.${sanitizeIdent(expr.field)}`
    case "unop":
      return `(${expr.op}${renderExpr(ctx, expr.expr)})`
    case "binop": {
      if (expr.op === "==" || expr.op === "!=") {
        const checkDisc = (side: HirExpr, other: HirExpr): string | undefined => {
          if (side.kind === "field" && other.kind === "string") {
            const info = inferUnionRef(ctx, side.target)
            if (info !== undefined && side.field === info.tagField) {
              const pred = `${renderExpr(ctx, side.target)}.${variantCtor(info.typeName, other.value)}?`
              return expr.op === "==" ? pred : `!(${pred})`
            }
          }
          return undefined
        }
        const disc = checkDisc(expr.left, expr.right) ?? checkDisc(expr.right, expr.left)
        if (disc !== undefined) return disc
      }
      if (expr.op === "/" || expr.op === "%") {
        ctx.unsupported.push(`unsupported binary operator '${expr.op}' (JS float/truncating semantics diverge from Dafny integer arithmetic)`)
        return "0"
      }
      const left = renderExpr(ctx, expr.left)
      const right = renderExpr(ctx, expr.right)
      return `(${left} ${expr.op} ${right})`
    }
    case "if":
      return `(if ${renderExpr(ctx, expr.cond)} then ${renderExpr(ctx, expr.thenExpr, expectedTypeName)} else ${renderExpr(ctx, expr.elseExpr, expectedTypeName)})`
    case "let":
      return `(var ${sanitizeIdent(expr.name)} := ${renderExpr(ctx, expr.value)}; ${renderExpr(ctx, expr.body, expectedTypeName)})`
    case "array":
      return `[${expr.items.map((item) => renderExpr(ctx, item)).join(", ")}]`
    case "quant": {
      const q = expr.quantifier
      const op = q === "forall" ? "==>" : "&&"
      return `(${q} ${sanitizeIdent(expr.param)} :: ${sanitizeIdent(expr.param)} in ${renderExpr(ctx, expr.source)} ${op} ${renderExpr(ctx, expr.body)})`
    }
    case "call": {
      const args = expr.args.map((a) => renderExpr(ctx, a))
      if (expr.name === "Math.min" && args.length === 2) return `(if ${args[0]} <= ${args[1]} then ${args[0]} else ${args[1]})`
      if (expr.name === "Math.max" && args.length === 2) return `(if ${args[0]} >= ${args[1]} then ${args[0]} else ${args[1]})`
      if (expr.name === "Math.abs" && args.length === 1) return `(if ${args[0]} >= 0 then ${args[0]} else -(${args[0]}))`
      return `${sanitizeIdent(expr.name)}(${args.join(", ")})`
    }
    case "update": {
      const base = renderExpr(ctx, expr.base, expectedTypeName)
      const parts = expr.updates.map((u) => `${sanitizeIdent(u.name)} := ${renderExpr(ctx, u.value)}`)
      return parts.length === 0 ? base : `${base}.(${parts.join(", ")})`
    }
    case "record": {
      if (expectedTypeName !== undefined) {
        const expected = ctx.types.get(expectedTypeName)
        if (expected?.kind === "union") {
          const tagEntry = expr.fields.find((f) => f.name === expected.tagField)
          if (tagEntry?.value.kind === "string") {
            const tagValue = tagEntry.value.value
            const variant = expected.variants.find((v) => v.tag === tagValue)
            if (variant !== undefined) {
              const args = variant.fields.map((vf) => {
                const hit = expr.fields.find((f) => f.name === vf.name)
                return hit !== undefined ? renderExpr(ctx, hit.value) : defaultValue(vf.type)
              })
              return `${variantCtor(expectedTypeName, variant.tag)}(${args.join(", ")})`
            }
          }
        }
        if (expected?.kind === "record") {
          const args = expected.fields.map((ef) => {
            const hit = expr.fields.find((f) => f.name === ef.name)
            return hit !== undefined ? renderExpr(ctx, hit.value, ef.type.kind === "ref" ? ef.type.name : undefined) : defaultValue(ef.type)
          })
          return `${sanitizeIdent(expectedTypeName)}(${args.join(", ")})`
        }
      }
      const sig = fieldSig(expr.fields.map((f) => f.name))
      const matchedName = ctx.recordByFields.get(sig)
      if (matchedName !== undefined) {
        const matched = ctx.types.get(matchedName)
        if (matched?.kind === "record") {
          const args = matched.fields.map((mf) => {
            const hit = expr.fields.find((f) => f.name === mf.name)
            return hit !== undefined ? renderExpr(ctx, hit.value, mf.type.kind === "ref" ? mf.type.name : undefined) : defaultValue(mf.type)
          })
          return `${sanitizeIdent(matchedName)}(${args.join(", ")})`
        }
      }
      const stateField = expr.fields.find((f) => f.name === "state")
      if (stateField !== undefined && expr.fields.length <= 2) {
        return `TransitionResult(${renderExpr(ctx, stateField.value, expectedTypeName)})`
      }
      ctx.unsupported.push(`untyped record literal with fields [${expr.fields.map((f) => f.name).join(", ")}]`)
      return "0"
    }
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

const resolveReturnType = (fn: HirFunction, hir: HirModule, extraTransitionResult: boolean): string => {
  if (hir.machine !== undefined && fn.name === hir.machine.updateName && hir.machine.updateWrapsState && extraTransitionResult) {
    return "TransitionResult"
  }
  if (fn.returnType.kind !== "unknown") return renderType(fn.returnType)
  if (hir.machine !== undefined && fn.name === hir.machine.initName) return sanitizeIdent(hir.machine.stateTypeName)
  if (hir.machine !== undefined && fn.name === hir.machine.invariantName) return "bool"
  if (fn.body.kind === "bool" || fn.body.kind === "quant" || (fn.body.kind === "binop" && ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].includes(fn.body.op))) {
    return "bool"
  }
  return "int"
}

/** Emit standalone Dafny source (zero `lemmascript` runtime dependency) from a lowered `HirModule`. */
export const emitDafnyFromHir = (hir: HirModule, opts: EmitDafnyOptions = {}): EmitDafnyResult => {
  if (hir.unsupported.length > 0) {
    return { ok: false, dfy: "", lemmaNames: [], assertionCount: 0, unsupported: [...hir.unsupported] }
  }
  const typeMap = new Map<string, HirType>()
  const unionTagFields = new Map<string, { typeName: string; tagField: string; tags: string[] }>()
  const recordByFields = new Map<string, string>()
  const declLines: string[] = [`// Emitted by @ontoapp/screenproof from ${hir.file} (zero lsc runtime dependency)`]

  const unsupported: string[] = []
  let synthCounter = 0
  const liftInlineType = (t: HirType, hint: string): HirType => {
    if (t.kind === "array") return { kind: "array", element: liftInlineType(t.element, `${hint}_Elem`) }
    if (t.kind === "record") {
      const name = sanitizeIdent(`${hint}_${synthCounter++}`)
      const liftedFields = t.fields.map((f) => ({ ...f, type: liftInlineType(f.type, `${name}_${f.name}`) }))
      typeMap.set(name, { kind: "record", fields: liftedFields })
      recordByFields.set(fieldSig(liftedFields.map((f) => f.name)), name)
      const fields = liftedFields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, unsupported)}`).join(", ")
      declLines.push(`datatype ${name} = ${name}(${fields})`)
      return { kind: "ref", name }
    }
    if (t.kind === "union") {
      const name = sanitizeIdent(`${hint}_${synthCounter++}`)
      const liftedVariants = t.variants.map((v) => ({
        tag: v.tag,
        fields: v.fields.map((f) => ({ name: f.name, type: liftInlineType(f.type, `${name}_${v.tag}_${f.name}`) })),
      }))
      typeMap.set(name, { kind: "union", tagField: t.tagField, variants: liftedVariants })
      unionTagFields.set(name, { typeName: name, tagField: t.tagField, tags: liftedVariants.map((v) => v.tag) })
      const ctors = liftedVariants.map((v) => {
        const fields = v.fields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, unsupported)}`).join(", ")
        return fields.length > 0 ? `${variantCtor(name, v.tag)}(${fields})` : `${variantCtor(name, v.tag)}()`
      })
      declLines.push(`datatype ${name} = ${ctors.join(" | ")}`)
      return { kind: "ref", name }
    }
    return t
  }

  for (const decl of hir.types) {
    typeMap.set(decl.name, decl.type)
    if (decl.type.kind === "record") {
      recordByFields.set(fieldSig(decl.type.fields.map((f) => f.name)), decl.name)
      const fields = decl.type.fields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, unsupported)}`).join(", ")
      declLines.push(`datatype ${sanitizeIdent(decl.name)} = ${sanitizeIdent(decl.name)}(${fields})`)
    } else if (decl.type.kind === "union") {
      unionTagFields.set(decl.name, { typeName: decl.name, tagField: decl.type.tagField, tags: decl.type.variants.map((v) => v.tag) })
      const ctors = decl.type.variants.map((v) => {
        const fields = v.fields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, unsupported)}`).join(", ")
        return fields.length > 0 ? `${variantCtor(decl.name, v.tag)}(${fields})` : `${variantCtor(decl.name, v.tag)}()`
      })
      declLines.push(`datatype ${sanitizeIdent(decl.name)} = ${ctors.join(" | ")}`)
    }
  }

  const updateFn = hir.machine !== undefined ? hir.functions.find((f) => f.name === hir.machine!.updateName) : undefined
  const needsTransitionResult =
    hir.machine !== undefined && hir.machine.updateWrapsState && updateFn !== undefined && (updateFn.returnType.kind === "unknown" || updateFn.returnType.kind === "record")
  if (needsTransitionResult && hir.machine !== undefined) {
    declLines.push(`datatype TransitionResult = TransitionResult(state: ${sanitizeIdent(hir.machine.stateTypeName)})`)
  }

  const fnLines: string[] = []
  let liftedMsgType: HirType | undefined
  for (const fn of hir.functions) {
    const paramTypes = new Map<string, string>()
    const params = fn.params.map((p, idx) => {
      const loweredType = p.type.kind === "record" || p.type.kind === "union" || p.type.kind === "array" ? liftInlineType(p.type, `${fn.name}_P${idx}`) : p.type
      if (hir.machine !== undefined && fn.name === hir.machine.updateName && idx === 1) liftedMsgType = loweredType
      if (loweredType.kind === "ref") paramTypes.set(p.name, loweredType.name)
      return `${sanitizeIdent(p.name)}: ${renderType(loweredType, unsupported)}`
    })
    const ctx: EmitCtx = { types: typeMap, unionTagFields, recordByFields, paramTypes, unsupported }
    const retType = resolveReturnType(fn, hir, needsTransitionResult)
    const expectedRet = hir.machine !== undefined && fn.name === hir.machine.initName ? hir.machine.stateTypeName : fn.returnType.kind === "ref" ? fn.returnType.name : undefined
    const body = renderExpr(ctx, fn.body, expectedRet)
    fnLines.push(`function ${sanitizeIdent(fn.name)}(${params.join(", ")}): ${retType}`, "{", `  ${body}`, "}", "")
  }

  const lemmaNames: string[] = []
  const lemmaLines: string[] = []
  let assertionCount = 0

  if ((opts.emitPreservationLemmas ?? true) && hir.machine !== undefined) {
    const initName = sanitizeIdent(hir.machine.initName)
    const updateName = sanitizeIdent(hir.machine.updateName)
    const invName = sanitizeIdent(hir.machine.invariantName)
    const stateType = sanitizeIdent(hir.machine.stateTypeName)
    const rawMsgType =
      liftedMsgType ?? hir.machine.messageType ?? (hir.machine.messageTypeName !== undefined ? ({ kind: "ref", name: hir.machine.messageTypeName } as const) : undefined)
    if (updateFn === undefined || updateFn.params.length < 2 || rawMsgType === undefined || rawMsgType.kind === "unknown") {
      unsupported.push("cannot emit UiMachineUpdatePreservesInvariant: update function must have >= 2 params with a lowerable message type")
    } else {
      const msgTypeStr = renderType(rawMsgType, unsupported)
      lemmaNames.push("UiMachineInitPreservesInvariant")
      lemmaLines.push(`lemma UiMachineInitPreservesInvariant()`, `  ensures ${invName}(${initName}())`, "{", "}", "")
      assertionCount += 1
      const nextState = hir.machine.updateWrapsState ? `${updateName}(state, msg).state` : `${updateName}(state, msg)`
      lemmaNames.push("UiMachineUpdatePreservesInvariant")
      lemmaLines.push(
        `lemma UiMachineUpdatePreservesInvariant(state: ${stateType}, msg: ${msgTypeStr})`,
        `  requires ${invName}(state)`,
        `  ensures ${invName}(${nextState})`,
        "{",
        "}",
        ""
      )
      assertionCount += 1
    }
  }

  if (opts.emitLawLemmas ?? true) {
    for (const fn of hir.functions) {
      if (!fn.isLaw) continue
      const name = `Law_${sanitizeIdent(fn.name)}`
      const params = fn.params.map((p) => `${sanitizeIdent(p.name)}: ${renderType(p.type, unsupported)}`).join(", ")
      const args = fn.params.map((p) => sanitizeIdent(p.name)).join(", ")
      lemmaNames.push(name)
      lemmaLines.push(`lemma ${name}(${params})`, `  ensures ${sanitizeIdent(fn.name)}(${args})`, "{", "}", "")
      assertionCount += 1
    }
  }

  if (unsupported.length > 0) {
    return { ok: false, dfy: "", lemmaNames: [], assertionCount: 0, unsupported }
  }

  const dfy =
    [...declLines, "", ...fnLines, ...lemmaLines]
      .join("\n")
      .replace(/\n{3,}/g, "\n\n")
      .trimEnd() + "\n"
  return { ok: true, dfy, lemmaNames, assertionCount, unsupported: [] }
}
