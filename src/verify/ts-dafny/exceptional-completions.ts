import { mapAsync } from "../../lang/ts/async"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { functionExpressions, mapOperands, visitDistinctExpressions, visitStatements } from "./reference-call-ir"
import type { ContractDirective, IrConst, IrExpr, IrFunction, IrParam, IrStmt, IrType, TrustBoundaryNote } from "./types"

/** The domain must denote inputs, independent of the returned value or
 * heap at exit. Only allow total operations on known primitive
 * inputs. Number arithmetic includes non-finite results and signed zero. */
type InputKind = "number" | "string" | "bool"
const inputKind = (expr: IrExpr, params: readonly IrParam[]): InputKind | undefined => {
  const check = (e: IrExpr) => inputKind(e, params)
  const param = (e: IrExpr) => (e.kind === "var" ? params.find((p) => p.name === e.name)?.type : undefined)
  const primitive = (t?: IrType): InputKind | undefined => {
    if (t?.kind !== "prim" || t.name === "unit" || t.runtime === "bigint") return
    return t.name === "string" || t.name === "bool" ? t.name : "number"
  }
  switch (expr.kind) {
    case "var":
      return primitive(param(expr))
    case "field": {
      const type = param(expr.target)
      // This projection comes from option lowering. Its Some guard is
      // checked by the same definedness machinery as the postconditions.
      return expr.unwrapOption && expr.field === "value" && type?.kind === "option" ? primitive(type.inner) : undefined
    }
    case "call": {
      if (expr.args.length !== 1) return
      const arg = expr.args[0]!
      if (["MathFloor", "MathCeil", "MathAbs"].includes(expr.name)) return check(arg) === "number" ? "number" : undefined
      if (expr.name === "OptionIsSome") return param(arg)?.kind === "option" ? "bool" : undefined
      return ["IsFinite", "IsNaN", "IsSafeInt", "IsInteger"].includes(expr.name) && check(arg) === "number" ? "bool" : undefined
    }
    case "isVariant": {
      const t = param(expr.target)
      return ["None", "Null", "Some"].includes(expr.ctorName) && t?.kind === "option" && primitive(t.inner) ? "bool" : undefined
    }
    case "int":
    case "real":
      return "number"
    case "string":
    case "bool":
      return expr.kind
    case "len":
      return check(expr.target) === "string" ? "number" : undefined
    case "unop":
      return expr.op === "!" ? (check(expr.expr) === "bool" ? "bool" : undefined) : expr.op === "-" && check(expr.expr) === "number" ? "number" : undefined
    case "binop": {
      const left = check(expr.left)
      if (!left || left !== check(expr.right)) return
      if (["==", "!="].includes(expr.op)) return "bool"
      if (left === "bool" && ["&&", "||"].includes(expr.op)) return "bool"
      if (left === "number" && ["+", "-", "*", "/", "%"].includes(expr.op)) return "number"
      if (left === "number" && ["<", "<=", ">", ">="].includes(expr.op)) return "bool"
      return
    }
    default:
      return
  }
}
const inputExpression = (expr: IrExpr, params: readonly IrParam[]) => inputKind(expr, params) === "bool"

export const exceptionalDomain = (
  dirs: readonly ContractDirective[],
  params: readonly IrParam[],
  ensuresText: readonly string[],
  ensures: readonly IrExpr[],
  allowed: IrExpr,
  constants: readonly IrConst[]
): IrFunction["exceptional"] => {
  // Closed scalar bindings have already been folded and renamed by
  // declaration identity. They are immutable across every completion.
  const inputs = [...params, ...constants.filter((c) => c.type.kind === "prim")]
  if (dirs.length === 1 && dirs[0]!.kind === "throws-iff") {
    if (!ensuresText.length || !inputExpression(allowed, inputs)) return
    return { allowed, normal: { kind: "unop", op: "!", expr: allowed }, text: dirs[0]!.expr, exact: true }
  }
  const post = ensures.at(-1)
  if (dirs.length !== 1 || ensuresText.length !== 1 || post?.kind !== "binop" || post.op !== "==>") return
  if (!inputExpression(allowed, inputs) || !inputExpression(post.left, inputs)) return
  let nested = false
  visitDistinctExpressions(post.right, (e) => {
    if (e.kind === "binop" && e.op === "==>") nested = true
  })
  return nested ? undefined : { allowed, normal: post.left, text: dirs[0]!.expr }
}

const result: IrExpr = { kind: "result" }
const normal: IrExpr = { kind: "isVariant", target: result, ctorName: "Some" }
const unpack = async (e: IrExpr): Promise<IrExpr> => (e.kind === "result" ? { kind: "field", target: result, field: "value", unwrapOption: true } : await mapOperands(e, unpack))

/** Option<T> here is an internal completion, distinct from a nullable JS
 * result. None is only produced by a terminal throw. Every normal path
 * wraps its result. A forwarding return must propagate, never unwrap,
 * the completion of its callee. */
export const lowerCompletions = async (
  functions: readonly IrFunction[],
  helpers: readonly IrFunction[],
  prelude: Set<string>,
  notes: TrustBoundaryNote[],
  deferredCleanup: ReadonlySet<string>
): Promise<readonly IrFunction[]> => {
  const names = new Set(functions.filter((f) => f.abruptOnly || f.exceptional).map((f) => f.dafnyName))
  if (!names.size) return functions
  const parents = new Map<string, Set<string>>()
  for (const fn of [...functions, ...helpers]) {
    for (const expr of functionExpressions(fn))
      visitDistinctExpressions(expr, (e) => {
        if (e.kind !== "call") return
        const callers = parents.get(e.name) ?? new Set()
        callers.add(fn.dafnyName)
        parents.set(e.name, callers)
      })
  }
  for (const name of names) for (const caller of parents.get(name) ?? []) names.add(caller)
  prelude.add("Option")
  const byName = new Map(functions.map((f) => [f.dafnyName, f]))
  return await mapAsync(functions, async (fn): Promise<IrFunction> => {
    if (!names.has(fn.dafnyName)) return fn
    const defer = (reason: string, scalar = false): IrFunction => {
      const diagnostic = scalar ? ({ kind: "float-semantics", check: "call-completion" } as const) : ({ kind: "unsupported-stmt" } as const)
      const note: TrustBoundaryNote = { ...diagnostic, line: fn.line, name: fn.name, dafnyName: fn.dafnyName, filePath: fn.filePath, reason }
      notes.push(note)
      return { ...fn, trustNotes: [...fn.trustNotes, note] }
    }
    if (!["named", "prim", "seq", "option"].includes(fn.returnType.kind) || fn.typeParams.length || (fn.unresolvedCallParameters && !fn.inertDefaultBindings) || fn.isRecursive) {
      return defer("The exceptional completion has an unsupported result type or call boundary.")
    }
    if (deferredCleanup.has(fn.dafnyName)) return defer("Abrupt completion through a handler or cleanup needs exception propagation through that block.")
    const returnType: IrType = { kind: "option", inner: fn.returnType }
    if (fn.abruptOnly) return { ...fn, returnType, ensures: [{ kind: "isVariant", target: result, ctorName: "None" }] }
    const direct = new Set<IrExpr>()
    const bound = new Set([...byName.keys(), ...fn.params.map((p) => p.name)])
    visitStatements(fn.body, (s) => {
      if (s.kind === "varDecl" || s.kind === "ghost") bound.add(s.name)
      if (s.kind === "assign" || s.kind === "havoc") bound.add(s.target)
    })
    for (const expression of functionExpressions(fn))
      visitDistinctExpressions(expression, (e) => {
        if (e.kind === "var" || e.kind === "let" || e.kind === "mapInit" || e.kind === "seqInit" || e.kind === "call") bound.add(e.name)
        if (e.kind === "quant") for (const variable of e.vars) bound.add(variable.name)
      })
    let counter = 0
    const wrap = (s: IrStmt): IrStmt | IrStmt[] => {
      switch (s.kind) {
        case "varDecl": {
          // Capture the call once. Only read the payload on a normal return.
          // Forward an exception before any later statement can execute.
          const call = s.init
          if (call?.kind !== "call" || !names.has(call.name)) return s
          const target = byName.get(call.name)
          if (!target) return s
          let name: string
          do name = `spCompletion_${++counter}`
          while (bound.has(name))
          direct.add(call)
          const local: IrExpr = { kind: "var", name }
          return [
            { kind: "varDecl", name, type: { kind: "option", inner: target.returnType }, mutable: false, init: call },
            {
              kind: "if",
              cond: { kind: "unop", op: "!", expr: { kind: "isVariant", target: local, ctorName: "Some" } },
              thenBranch: [{ kind: "return", value: { kind: "null", isUndefined: true } }],
            },
            { ...s, init: { kind: "field", target: local, field: "value", unwrapOption: true } },
          ]
        }
        case "throw":
          return { kind: "return", value: { kind: "null", isUndefined: true } }
        case "return": {
          if (!s.value) return s
          if (s.value.kind === "call" && names.has(s.value.name)) {
            const target = byName.get(s.value.name)
            if (target && JSON.stringify(target.returnType) === JSON.stringify(fn.returnType)) direct.add(s.value)
            return s
          }
          return { ...s, value: { kind: "call", name: "Some", args: [s.value], returnType } }
        }
        case "block":
          return { ...s, stmts: s.stmts.flatMap(wrap) }
        case "if":
          return { ...s, thenBranch: s.thenBranch.flatMap(wrap), ...(s.elseBranch ? { elseBranch: s.elseBranch.flatMap(wrap) } : {}) }
        case "while":
          return { ...s, body: s.body.flatMap(wrap), ...(s.step ? { step: s.step.flatMap(wrap) } : {}) }
        default:
          return s
      }
    }
    const body = fn.body.flatMap(wrap)
    let escapes = false
    for (const expr of [...fn.requires, ...fn.decreases, ...fn.ensures, ...collectExprsFromStmts(body)]) {
      visitDistinctExpressions(expr, (e) => {
        if (e.kind === "call" && names.has(e.name) && !direct.has(e)) escapes = true
      })
    }
    if (escapes) {
      // A scalar source proof can inline an exceptional function at the
      // point of use. Require a normal result on every path reaching the
      // call. Never expose the unwrapped call to a pure Dafny translation.
      const scalar = fn.returnType.kind === "prim" && !fn.bigintArithmetic && fn.params.every((p) => p.type.kind === "prim")
      return defer("A value-consuming call needs a proof of normal completion before its result can be used.", scalar)
    }
    const { bodyExpr: _expression, ...base } = fn
    const restriction: IrExpr = fn.exceptional?.exact
      ? { kind: "binop", op: "==", left: normal, right: fn.exceptional.normal }
      : fn.exceptional
        ? {
            kind: "binop",
            op: "||",
            left: normal,
            right: {
              kind: "binop",
              op: "&&",
              left: fn.exceptional.allowed,
              right: { kind: "unop", op: "!", expr: fn.exceptional.normal },
            },
          }
        : normal
    const checks = await mapAsync(fn.ensures, async (e): Promise<IrExpr> => ({ kind: "binop", op: "==>", left: normal, right: await unpack(e) }))
    return { ...base, isMethod: true, returnType, body, ensures: [restriction, ...checks] }
  })
}

export const describeCompletions = (verifiedRoots: readonly IrFunction[]) =>
  verifiedRoots.flatMap((fn) =>
    fn.exceptional
      ? [
          {
            functionName: fn.name,
            line: fn.line,
            mayThrow: fn.exceptional.text,
            ...(fn.exceptional.exact ? { throwsIff: fn.exceptional.text } : {}),
            ensures: fn.ensuresText!.length === 1 ? fn.ensuresText![0]! : fn.ensuresText!.map((s) => "(" + s + ")").join(" && "),
          },
        ]
      : []
  )
