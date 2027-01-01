// Unified HIR to Dafny .dfy emitter with expected-type propagation, ref-identity modeling, and safe-int obligations.
import { fieldSig, registerRecordSig, renderExpr, renderType, sanitizeIdent, variantCtor, type EmitCtx } from "./emitter-expr"
import { collectRefEqTypes, exprAllocatesRef, findAllocatingHelpers, isWrappedUpdateFn, renderIdsLtExpr, type RefTypeEntry } from "./emitter-refs"
import { MAX_SAFE_INT, checkMessageNumberGuards, checkNoRealLiterals, collectFrameConstants, renderArithSafeExpr, renderSafeStateExpr } from "./emitter-safety"
import type { HirFunction, HirModule, HirType } from "./hir"

export { escapeDafnyString } from "./emitter-expr"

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

const resolveReturnType = (fn: HirFunction, hir: HirModule, extraTransitionResult: boolean, refs: ReadonlyMap<string, RefTypeEntry>): string => {
  if (isWrappedUpdateFn(fn, hir) && extraTransitionResult) return "TransitionResult"
  if (fn.returnType.kind !== "unknown") return renderType(fn.returnType, refs)
  if (hir.machine !== undefined && fn.name === hir.machine.initName) return sanitizeIdent(hir.machine.stateTypeName)
  if (hir.machine !== undefined && fn.name === hir.machine.invariantName) return "bool"
  if (fn.body.kind === "bool" || fn.body.kind === "quant" || (fn.body.kind === "binop" && ["==", "!=", "<", "<=", ">", ">=", "&&", "||"].includes(fn.body.op))) return "bool"
  return "int"
}

/** Emit standalone Dafny source (zero `lemmascript` runtime dependency) from a lowered `HirModule`. */
export const emitDafnyFromHir = (hir: HirModule, opts: EmitDafnyOptions = {}): EmitDafnyResult => {
  if (hir.unsupported.length > 0) return { ok: false, dfy: "", lemmaNames: [], assertionCount: 0, unsupported: [...hir.unsupported] }

  const typeMap = new Map<string, HirType>()
  const unionTagFields = new Map<string, { typeName: string; tagField: string; tags: string[] }>()
  const recordByFields = new Map<string, string | null>()
  const declLines: string[] = [`// Emitted by @ontoapp/screenproof from ${hir.file} (zero lsc runtime dependency)`]
  const unsupported: string[] = []
  let synthCounter = 0

  const isMachine = hir.machine !== undefined
  const updateFn = hir.machine !== undefined ? hir.functions.find((f) => f.name === hir.machine!.updateName) : undefined
  const initFn = hir.machine !== undefined ? hir.functions.find((f) => f.name === hir.machine!.initName) : undefined
  const invFn = hir.machine !== undefined ? hir.functions.find((f) => f.name === hir.machine!.invariantName) : undefined

  const rawTypeMap = new Map<string, HirType>(hir.types.map((d) => [d.name, d.type]))
  const { refs, unsupported: refUnsupported } = collectRefEqTypes(hir, rawTypeMap, sanitizeIdent)
  unsupported.push(...refUnsupported)

  if (isMachine) {
    unsupported.push(...checkNoRealLiterals(hir))
    if (updateFn !== undefined) unsupported.push(...checkMessageNumberGuards(updateFn, rawTypeMap))
    unsupported.push(...findAllocatingHelpers(hir, refs, rawTypeMap).map((name) => `helper function '${name}' allocates reference-tracked object/array (unsupported)`))
  }

  const liftInlineType = (t: HirType, hint: string): HirType => {
    if (t.kind === "array") return { kind: "array", element: liftInlineType(t.element, `${hint}_Elem`) }
    if (t.kind === "record") {
      const name = sanitizeIdent(`${hint}_${synthCounter++}`)
      const liftedFields = t.fields.map((f) => ({ ...f, type: liftInlineType(f.type, `${name}_${f.name}`) }))
      typeMap.set(name, { kind: "record", fields: liftedFields })
      registerRecordSig(recordByFields, fieldSig(liftedFields.map((f) => f.name)), name)
      declLines.push(`datatype ${name} = ${name}(${liftedFields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, refs, unsupported)}`).join(", ")})`)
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
        const fields = v.fields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, refs, unsupported)}`).join(", ")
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
      registerRecordSig(recordByFields, fieldSig(decl.type.fields.map((f) => f.name)), decl.name)
      declLines.push(
        `datatype ${sanitizeIdent(decl.name)} = ${sanitizeIdent(decl.name)}(${decl.type.fields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, refs, unsupported)}`).join(", ")})`
      )
    } else if (decl.type.kind === "union") {
      unionTagFields.set(decl.name, { typeName: decl.name, tagField: decl.type.tagField, tags: decl.type.variants.map((v) => v.tag) })
      const ctors = decl.type.variants.map((v) => {
        const fields = v.fields.map((f) => `${sanitizeIdent(f.name)}: ${renderType(f.type, refs, unsupported)}`).join(", ")
        return fields.length > 0 ? `${variantCtor(decl.name, v.tag)}(${fields})` : `${variantCtor(decl.name, v.tag)}()`
      })
      declLines.push(`datatype ${sanitizeIdent(decl.name)} = ${ctors.join(" | ")}`)
    }
  }

  for (const entry of refs.values()) {
    const innerStr = renderType(entry.innerType, refs, unsupported, true)
    declLines.push(`datatype ${entry.wrapperName} = ${entry.wrapperName}(id: int, val: ${innerStr})`)
  }

  if (isMachine) {
    declLines.push(`const MAX_SAFE_INT: int := ${MAX_SAFE_INT}`, `predicate SpIsSafeInt(x: int) { -MAX_SAFE_INT <= x && x <= MAX_SAFE_INT }`)
  }

  const needsTransitionResult =
    hir.machine !== undefined && hir.machine.updateWrapsState && updateFn !== undefined && (updateFn.returnType.kind === "unknown" || updateFn.returnType.kind === "record")
  if (needsTransitionResult && hir.machine !== undefined) {
    declLines.push(`datatype TransitionResult = TransitionResult(state: ${sanitizeIdent(hir.machine.stateTypeName)})`)
  }

  const fnParams = new Map<string, HirType[]>()
  const fnRets = new Map<string, HirType>()
  const liftedParamsByFn = new Map<string, HirType[]>()
  for (const fn of hir.functions) {
    const lifted = fn.params.map((p, idx) =>
      p.type.kind === "record" || p.type.kind === "union" || p.type.kind === "array" ? liftInlineType(p.type, `${fn.name}_P${idx}`) : p.type
    )
    liftedParamsByFn.set(fn.name, lifted)
    fnParams.set(fn.name, lifted)
    fnRets.set(fn.name, fn.returnType)
  }

  const updateAllocates =
    updateFn !== undefined &&
    refs.size > 0 &&
    exprAllocatesRef(
      updateFn.body,
      isWrappedUpdateFn(updateFn, hir) ? undefined : { kind: "ref", name: hir.machine!.stateTypeName },
      refs,
      typeMap,
      isWrappedUpdateFn(updateFn, hir) ? { kind: "ref", name: hir.machine!.stateTypeName } : undefined
    )
  const helperSafeNames = new Set<string>(
    isMachine ? hir.functions.filter((f) => f.name !== hir.machine!.initName && f.name !== hir.machine!.updateName && f.name !== hir.machine!.invariantName).map((f) => f.name) : []
  )

  const fnLines: string[] = []
  let liftedMsgType: HirType | undefined
  for (const fn of hir.functions) {
    const lifted = liftedParamsByFn.get(fn.name)!
    const isUpd = isWrappedUpdateFn(fn, hir)
    const freshBaseExpr = fn === updateFn && updateAllocates ? "sp_fresh" : undefined
    const varTypes = new Map<string, HirType>()
    const params = fn.params.map((p, idx) => {
      const loweredType = lifted[idx]!
      if (hir.machine !== undefined && fn.name === hir.machine.updateName && idx === 1) liftedMsgType = loweredType
      varTypes.set(p.name, loweredType)
      return `${sanitizeIdent(p.name)}: ${renderType(loweredType, refs, unsupported)}`
    })
    if (freshBaseExpr !== undefined) params.push(`${freshBaseExpr}: int`)
    const ctx: EmitCtx = {
      types: typeMap,
      unionTagFields,
      recordByFields,
      fnParams,
      fnRets,
      refs,
      varTypes,
      unsupported,
      ...(freshBaseExpr !== undefined ? { freshBaseExpr } : {}),
      ...(hir.machine !== undefined ? { stateTypeName: hir.machine.stateTypeName } : {}),
      isWrappedUpdate: isUpd,
      allocIndex: 0,
    }
    const retType = resolveReturnType(fn, hir, needsTransitionResult, refs)
    const expectedRet =
      hir.machine !== undefined && fn.name === hir.machine.initName
        ? ({ kind: "ref", name: hir.machine.stateTypeName } as const)
        : fn.returnType.kind !== "unknown" && !isUpd
          ? fn.returnType
          : undefined
    const body = renderExpr(ctx, fn.body, expectedRet)
    fnLines.push(`function ${sanitizeIdent(fn.name)}(${params.join(", ")}): ${retType}`, "{", `  ${body}`, "}", "")

    if (isMachine) {
      const safeCtx: EmitCtx = { ...ctx, varTypes: new Map(varTypes), allocIndex: 0 }
      const safeBody = renderArithSafeExpr(fn.body, (e, exp) => renderExpr(safeCtx, e, exp), sanitizeIdent, helperSafeNames, expectedRet)
      fnLines.push(`predicate SpArithSafe_${sanitizeIdent(fn.name)}(${params.join(", ")})`, "{", `  ${safeBody}`, "}", "")
    }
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
      const safeStateBody = renderSafeStateExpr("s", { kind: "ref", name: hir.machine.stateTypeName }, refs, typeMap, sanitizeIdent)
      const frameConsts = initFn !== undefined ? collectFrameConstants(initFn, updateFn, hir.machine.updateWrapsState) : []
      fnLines.push(`predicate SpSafeState(s: ${stateType})`, "{", `  ${safeStateBody}`, "}", "")
      if (frameConsts.length > 0) {
        fnLines.push(`predicate SpFrameConst(s: ${stateType})`, "{", `  ${frameConsts.map((c) => `s.${sanitizeIdent(c.name)} == ${c.value}`).join(" && ")}`, "}", "")
      }
      const msgTypeStr = renderType(rawMsgType, refs, unsupported)
      const updArgs = updateAllocates ? "state, msg, sp_fresh" : "state, msg"
      const nextState = hir.machine.updateWrapsState ? `${updateName}(${updArgs}).state` : `${updateName}(${updArgs})`
      const freshReqs: string[] = []
      if (updateAllocates) {
        const sLt = renderIdsLtExpr("state", { kind: "ref", name: hir.machine.stateTypeName }, "sp_fresh", refs, typeMap, sanitizeIdent)
        const mLt = renderIdsLtExpr("msg", rawMsgType, "sp_fresh", refs, typeMap, sanitizeIdent)
        if (sLt !== undefined) freshReqs.push(`  requires ${sLt}`)
        if (mLt !== undefined) freshReqs.push(`  requires ${mLt}`)
      }
      lemmaNames.push("UiMachineInitSafeIntegers")
      lemmaLines.push(
        `lemma UiMachineInitSafeIntegers()`,
        ...(initFn !== undefined ? [`  ensures SpArithSafe_${initName}()`] : []),
        `  ensures SpSafeState(${initName}())`,
        ...(invFn !== undefined ? [`  ensures SpArithSafe_${invName}(${initName}())`] : []),
        "{",
        "}",
        ""
      )
      assertionCount += 1
      lemmaNames.push("UiMachineInitPreservesInvariant")
      lemmaLines.push(
        `lemma UiMachineInitPreservesInvariant()`,
        ...(frameConsts.length > 0 ? [`  ensures SpFrameConst(${initName}())`] : []),
        `  ensures ${invName}(${initName}())`,
        "{",
        "}",
        ""
      )
      assertionCount += 1
      const updBaseRequires = [
        `  requires SpSafeState(state)`,
        ...(frameConsts.length > 0 ? [`  requires SpFrameConst(state)`] : []),
        ...(invFn !== undefined ? [`  requires SpArithSafe_${invName}(state)`] : []),
        ...freshReqs,
        `  requires ${invName}(state)`,
      ]
      lemmaNames.push("UiMachineUpdateSafeIntegers")
      lemmaLines.push(
        `lemma UiMachineUpdateSafeIntegers(state: ${stateType}, msg: ${msgTypeStr}${updateAllocates ? ", sp_fresh: int" : ""})`,
        ...updBaseRequires,
        `  ensures SpArithSafe_${updateName}(${updArgs})`,
        `  ensures SpSafeState(${nextState})`,
        ...(invFn !== undefined ? [`  ensures SpArithSafe_${invName}(${nextState})`] : []),
        "{",
        "}",
        ""
      )
      assertionCount += 1
      lemmaNames.push("UiMachineUpdatePreservesInvariant")
      lemmaLines.push(
        `lemma UiMachineUpdatePreservesInvariant(state: ${stateType}, msg: ${msgTypeStr}${updateAllocates ? ", sp_fresh: int" : ""})`,
        ...updBaseRequires,
        `  requires SpArithSafe_${updateName}(${updArgs})`,
        `  requires SpSafeState(${nextState})`,
        ...(invFn !== undefined ? [`  requires SpArithSafe_${invName}(${nextState})`] : []),
        ...(frameConsts.length > 0 ? [`  ensures SpFrameConst(${nextState})`] : []),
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
      const params = fn.params.map((p) => `${sanitizeIdent(p.name)}: ${renderType(p.type, refs, unsupported)}`).join(", ")
      const args = fn.params.map((p) => sanitizeIdent(p.name)).join(", ")
      lemmaNames.push(name)
      lemmaLines.push(`lemma ${name}(${params})`, `  ensures ${sanitizeIdent(fn.name)}(${args})`, "{", "}", "")
      assertionCount += 1
    }
  }

  if (unsupported.length > 0) return { ok: false, dfy: "", lemmaNames: [], assertionCount: 0, unsupported }
  const dfy =
    [...declLines, "", ...fnLines, ...lemmaLines]
      .join("\n")
      .replace(/\n{3,}/g, "\n\n")
      .trimEnd() + "\n"
  return { ok: true, dfy, lemmaNames, assertionCount, unsupported: [] }
}
