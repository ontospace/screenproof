import type { ExprLowerCtx } from "./lower-expr"
import { inferExprType } from "./lower-expr-types"
import { resolveTypeAlias } from "./lower-types"
import { PRELUDE_SNIPPETS } from "./prelude-snippets"
import { visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { IrExpr, IrFunction, IrType } from "./types"

type Lookup = (name: string) => IrFunction | undefined

// Only immutable, reflexive values. JS Number needs separate handling for
// NaN, and equality of zero does not imply equal signs for the next call.
const scalar = (type: IrType, ctx: ExprLowerCtx): string | undefined => {
  const t = resolveTypeAlias(type, ctx.typeDecls)
  if (t.kind !== "prim") return undefined
  if (t.runtime === "bigint") return "bigint"
  return t.name === "string" || t.name === "bool" ? t.name : undefined
}

/** Check the executable closure, including calls hidden in a local initializer.
 * Only local assignments and deterministic intrinsics are permitted. The
 * compiler still verifies the original bodies, termination and definedness. */
const deterministic = (root: IrFunction, ctx: ExprLowerCtx, target: Lookup): boolean => {
  const queue = new Set([root])
  for (const fn of queue) {
    if (fn.isExtern || fn.typeParams.length || fn.hasReferenceModel || fn.unresolvedCallParameters || fn.resultIdentity || fn.postStateOutputs?.length) return false
    if (fn.trustNotes.some((note) => note.kind !== "mixed-numeric" && note.kind !== "utf16-index")) return false
    if (!scalar(fn.returnType, ctx) || fn.params.some((p) => !scalar(p.type, ctx))) return false
    const params = new Set(fn.params.map((p) => p.name))
    const locals = new Set<string>()
    let valid = true
    const check = (expr: IrExpr) =>
      visitDistinctExpressions(expr, (e) => {
        if (e.kind === "raw" || e.kind === "old" || e.kind === "result") valid = false
        if (e.kind === "var" && !locals.has(e.name) && !params.has(e.name)) valid = false
        if (e.kind !== "call") return
        const callee = target(e.name)
        if (e.arrayEdit || (!callee && !Object.hasOwn(PRELUDE_SNIPPETS, e.name))) valid = false
        if (callee) queue.add(callee)
      })
    visitStatements(fn.body, (s) => {
      switch (s.kind) {
        case "varDecl":
          if (s.init) check(s.init)
          else valid = false
          locals.add(s.name)
          break
        case "assign":
          if (!locals.has(s.target) || params.has(s.target) || s.index || s.referenceTarget || s.mutatesReference) valid = false
          check(s.value)
          break
        case "return":
          if (s.value) check(s.value)
          else valid = false
          break
        case "while":
        case "if":
          check(s.cond)
          break
        case "expr":
          check(s.expr)
          break
        case "havoc":
          valid = false
          break
      }
    })
    if (!valid) return false
  }
  return true
}

/** Congruence gives a sufficient proof for f(actuals) == result, where
 * result came from f(formals). Prove each actual equals its original input.
 * A failed sufficient condition alone is never a counterexample: replay
 * evaluates the original postcondition and the second call. */
export const proveScalarCongruence = (fn: IrFunction, ctx: ExprLowerCtx, target: Lookup): IrFunction => {
  if (!fn.params.length || fn.isRecursive) return fn
  let changed = false
  const ensures = fn.ensures.map((clause): IrExpr => {
    if (clause.kind !== "binop" || clause.op !== "==" || clause.right.kind !== "result") return clause
    const call = clause.left
    if (call.kind !== "call" || call.name !== fn.dafnyName || call.args.length !== fn.params.length) return clause
    if (!deterministic(fn, ctx, target)) return clause
    const equal: IrExpr[] = []
    for (const [index, param] of fn.params.entries()) {
      const actual = call.args[index]!
      if (scalar(inferExprType(actual, ctx), ctx) !== scalar(param.type, ctx)) return clause
      equal.push({ kind: "binop", op: "==", strict: true, left: actual, right: { kind: "var", name: param.name } })
    }
    changed = true
    return equal.reduce((left, right) => ({ kind: "binop", op: "&&", left, right }))
  })
  return changed ? { ...fn, ensures } : fn
}
