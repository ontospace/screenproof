import { mapAsync } from "../../lang/ts/async"
import { orderQuantifier } from "./order-quantifiers"
import { builtinResult, floorQuotient } from "./order-builtins"
import { safeIntegerInput, scalarConversion } from "./order-bigint"
import { numericOperand, optionalOperand, optionalPredicate, optionBranches } from "./order-option"
import { withSlotObligations } from "./slot-invariants"
import { insertPostconditionChecks } from "./postcondition-map"
import { specializeExact, withResultEquation } from "./order-exact"
import { inferCounterBounds, withRankMeasure } from "./order-loop-induction"
import { createNumberDomainGuard } from "./number-domain-guard"
import { collectionOperation } from "./order-map-keys"
import { aggregateCall, aggregateValue, carriedRecordBounds, runtimeLengthBound, compareOptionalNumbers, optionalNumericEquality, type NumericContext } from "./order-collections"
import { nativeFloatDecl, nativeFloatType, nativeValueType } from "./native-float"
import { frameRanks, numericForm, numericMode, numericRank, signedIndex, signedPostconditions } from "./order-signed"
import { PRIM_BIGINT, PRIM_BOOL, PRIM_INT, PRIM_STRING, resolveTypeAlias } from "./lower-types"
import { cannotEncode, term, type Form, type Term, orderedUtf16Arguments } from "./number-order"
import type { IrExpr, IrFunction, IrModule, IrStmt, IrType } from "./types"
import { floatUtf16Arguments, numericUtf16Comparison } from "./utf16-fp"
import { numberText } from "./order-number-text"
import { orderTables } from "./order-tables"
type Binding = { readonly form: Form; readonly type?: IrType }
interface Signature {
  readonly paramForms: readonly Form[]
  readonly result: Binding
  readonly used: boolean
}
interface Compiled extends Signature {
  readonly fn: IrFunction
}
const numericOps = new Set(["+", "-", "*", "/", "%"])
const raw = (v: Term): IrExpr => (v.form === "rank" ? cannotEncode() : v.expr)
const num = (expr: IrExpr): Term => term(expr, "integer", PRIM_INT)
const bool = (expr: IrExpr): Term => term(expr, "other", PRIM_BOOL)
/** Translate a dependency closure as a unit. Unsupported arithmetic must go
 * to the Float64 solver. Arithmetic on array indices remains mathematical
 * integer arithmetic, separated from the ordered elements they select. */
export const createOrderCompiler = (mod: IrModule, fp = false, checkedArithmetic = false, mode: boolean | "arbitrary-sums" = false) => {
  if (fp && mode === "arbitrary-sums") return cannotEncode()
  const signedZero = !!mode
  const { rank, literal, compare, unary, extremum, same } = numericMode(fp, checkedArithmetic, signedZero)
  const typed = (t: IrType, form: Form): IrType => (fp ? nativeValueType(t, form) : t)
  const as = (expected: Form, v: Term): IrExpr => {
    if (expected === "rank") return rank(v)
    if (expected === v.form) return v.expr
    return cannotEncode()
  }
  const guard = createNumberDomainGuard(mod)
  const tables = orderTables(mod, mode === "arbitrary-sums")
  const decls = new Map(mod.types.map((d) => [d.name, d]))
  const base = (t?: IrType) => (t ? resolveTypeAlias(t, decls) : undefined)
  const constants = new Map(mod.consts.map((c) => [c.name, c.value]))
  const available = new Map([...mod.functions, ...(mod.helperFunctions ?? [])].map((fn) => [fn.dafnyName, fn]))
  const built = new Map<string, Compiled>()
  const busy = new Set<string>()
  const physical = (t?: IrType): Form => numericForm(base(t), fp)
  const index = (x: Term): IrExpr => {
    if (fp && x.form === "rank") return { kind: "call", name: "SpFpIndex", args: [x.expr] }
    if (signedZero && x.form === "rank") return signedIndex(x)
    return as("integer", x)
  }
  const select = (t: IrType, v: Term): IrExpr => {
    const target = base(t)
    if (target?.kind === "option") {
      if (v.expr.kind === "null" || base(v.type)?.kind === "option") return v.expr
      return { kind: "call", name: "Some", args: [as(physical(target.inner), v)] }
    }
    if (physical(t) === "rank") return optionalOperand(v, { base, physical })?.payload.expr ?? rank(v)
    return as(physical(t), v)
  }
  const build = async (fn: IrFunction, expanded = false): Promise<Compiled> => {
    // Expanded calls keep their generic obligations alongside concrete bodies.
    if (fn.typeParams.length && !expanded) return cannotEncode()
    const done = built.get(fn.dafnyName)
    if (done) return done
    if (busy.has(fn.dafnyName) || fn.isExtern) return cannotEncode()
    busy.add(fn.dafnyName)
    try {
      const compiled = await translate(fn)
      built.set(fn.dafnyName, compiled)
      return compiled
    } finally {
      busy.delete(fn.dafnyName)
    }
  }
  const translate = async (fn: IrFunction): Promise<Compiled> => {
    const table = tables.text.get(fn.dafnyName)
    const mixed = fn.trustNotes.some((n) => n.kind === "mixed-numeric")
    let used = fp || mixed || !!table || guard.needs(fn)
    // Check every inlined helper in the same numeric and collection domains.
    for (const name of fn.expandedCalls ?? []) {
      const helper = available.get(name)
      if (!helper) return cannotEncode()
      used = (await build(helper, true)).used || used
    }
    let result: Binding | undefined = fn.integerResult
      ? { type: fn.returnType, form: "integer" }
      : fn.isRecursive && (fn.recursiveMap || fn.returnType.kind === "seq" || (fn.returnType.kind === "prim" && (fn.returnType.name === "bool" || fn.returnType.name === "string")))
        ? { type: fn.returnType, form: "other" }
        : undefined
    if (fn.isRecursive && !result && physical(fn.returnType) === "bigint") result = { type: fn.returnType, form: "bigint" }
    // A recursive fold needs the accumulator ABI before compiling its own call.
    if (fn.isRecursive && !result && fp && physical(fn.returnType) === "rank") result = { type: fn.returnType, form: "rank" }
    // Number.isSafeInteger accepts both zeros. It cannot erase a sign that
    // SameValue or floating-point division may inspect later.
    const paramForms = fn.params.map((p) => (!signedZero && !fp && safeIntegerInput(fn, p.name) ? "integer" : physical(p.type)))
    const vars = new Map<string, Binding>(fn.params.map((p, i) => [p.name, { form: paramForms[i]!, type: p.type }]))
    for (const p of fn.postStateOutputs ?? []) vars.set(p.name, { type: p.type, form: physical(p.type) })
    if (fn.resultIdentity && fn.resultIdentityType) vars.set(fn.resultIdentity, { type: fn.resultIdentityType, form: physical(fn.resultIdentityType) })
    const scoped = async (name: string, b: Binding, f: () => Term | Promise<Term>) => {
      const prev = vars.get(name)
      vars.set(name, b)
      const term = await f()
      if (prev) vars.set(name, prev)
      else vars.delete(name)
      return term
    }
    const context: NumericContext = { fp, signedZero, decls, base, physical, index, select, recordReads: new Set(), value: async (e, hint) => await value(e, hint) }
    const value = async (e: IrExpr, expected?: IrType): Promise<Term> => {
      switch (e.kind) {
        case "int":
          if (e.raw !== undefined) return term(e, "bigint", { kind: "prim", name: "int", runtime: "bigint" })
          return Number.isSafeInteger(e.value) && !((fp || signedZero) && Object.is(e.value, -0)) ? num(e) : literal(e.value)
        case "real":
          used = true
          return literal(e.value)
        case "bool":
          return bool(e)
        case "string":
          return term(e, "other", PRIM_STRING)
        case "null":
          return term(e)
        case "result":
          return result ? term(e, result.form, result.type) : cannotEncode()
        case "var": {
          const local = vars.get(e.name)
          if (local) return term(e, local.form, local.type)
          const c = constants.get(e.name)
          if (c) return await value(c)
          return cannotEncode()
        }
        case "old": {
          const child = await value(e.expr)
          return term({ ...e, expr: child.expr }, child.form, child.type)
        }
        case "len":
          return num({ ...e, target: raw(await value(e.target)) })
        case "field":
        case "record":
        case "recordUpdate":
        case "seq":
        case "tuple":
        case "map":
        case "set":
        case "datatypeCtor":
        case "tupleItem":
        case "indexUpdate":
        case "index":
          return await aggregateValue(e, expected, context)
        case "seqInit": {
          const len = index(await value(e.len))
          return await scoped(e.name, { form: "integer", type: PRIM_INT }, async () => {
            const guard = await expression(e.guard)
            const body = select(e.elemType, await value(e.body, e.elemType))
            return term({ ...e, len, body, guard, elemType: typed(e.elemType, physical(e.elemType)) }, "other", { kind: "seq", elem: e.elemType })
          })
        }
        case "mapInit": {
          const target = raw(await value(e.target))
          const keyForm = physical(e.keyType)
          return await scoped(e.name, { form: keyForm, type: e.keyType }, async () => {
            const body = select(e.valueType, await value(e.body, e.valueType))
            const keyType = typed(e.keyType, keyForm)
            const valueType = typed(e.valueType, physical(e.valueType))
            return term({ ...e, target, body, keyType, valueType }, "other", { kind: "map", key: e.keyType, value: e.valueType })
          })
        }
        case "let": {
          const init = await value(e.value, e.bindingType)
          const body = await scoped(e.name, e.bindingType ? { ...init, type: e.bindingType } : init, async () => {
            const checks = e.checks && (await mapAsync(e.checks, expression))
            const mapped = await value(e.body, expected)
            return term(
              { ...e, ...(e.bindingType ? { bindingType: typed(e.bindingType, init.form) } : {}), value: init.expr, body: mapped.expr, ...(checks ? { checks } : {}) },
              mapped.form,
              mapped.type
            )
          })
          return body
        }
        case "isVariant": {
          const target = await value(e.target)
          if (["None", "Some", "Null"].includes(e.ctorName) && base(target.type)?.kind !== "option") return cannotEncode()
          return bool({ ...e, target: raw(target) })
        }
        case "quant":
          return await orderQuantifier(e, context, scoped, guard.numberIn)
        case "unop": {
          const operand = await value(e.expr)
          const arg = e.op === "-" ? numericOperand(operand, context, literal) : operand
          if ((fp || signedZero) && e.op === "-" && arg.form === "integer" && (arg.expr.kind !== "int" || arg.expr.value === 0)) return unary("-", arg)
          if (arg.form === "rank") {
            used = true
            return unary(e.op, arg)
          }
          return term({ ...e, expr: arg.expr }, e.op === "-" ? arg.form : "other", arg.type)
        }
        case "binop": {
          const operand = async (node: IrExpr) => (numericOps.has(e.op) ? numericOperand(await value(node), context, literal) : await value(node))
          const l = await operand(e.left)
          const collection = await collectionOperation(e, l, context)
          if (collection) return collection
          const r = (e.op === "==" || e.op === "!=") && l.type?.kind === "tuple" ? await value(e.right, l.type) : await operand(e.right)
          const optionalComparison = compareOptionalNumbers(e.op, l, r, context, compare, literal)
          if (optionalComparison) {
            used = true
            return optionalComparison
          }
          if (e.snapshotEquality) {
            if (l.form !== r.form) return cannotEncode()
            return bool({ ...e, left: l.expr, right: r.expr })
          }
          if (e.op === "==" || e.op === "!=") {
            const eq = optionalNumericEquality(l, r, context, e.strict === true, (a, b) => compare("==", a, b))
            if (eq) return e.op === "==" ? eq : bool({ kind: "unop", op: "!", expr: eq.expr })
          }
          if (l.form === "rank" || r.form === "rank") {
            used = true
            if (mode === "arbitrary-sums" && e.op === "+") return tables.sum(fn.dafnyName, l, r)
            return compare(e.op, l, r)
          }
          if ((l.form === "bigint") !== (r.form === "bigint")) return cannotEncode()
          const expr = { ...e, left: l.expr, right: r.expr }
          if (!numericOps.has(e.op)) return bool(expr)
          if (l.form === "bigint") {
            // Both operands have the BigInt carrier, including when a
            // distinct Number index occurs elsewhere in the same function.
            return term(e.op === "/" ? { ...expr, division: "bigint" } : expr, "bigint", PRIM_BIGINT)
          }
          if (l.form === "integer" && r.form === "integer") {
            if (e.referenceId) return num(expr)
            if (signedZero && (e.op === "%" || e.op === "*")) return cannotEncode()
            if (fp && e.op === "*") return compare(e.op, l, r)
            if (e.op === "/" || e.op === "%") {
              if (fp) return compare(e.op, l, r)
              const divisor = r.expr.kind === "unop" && r.expr.op === "-" ? r.expr.expr : r.expr
              // A nonzero safe integer divisor bounds the exact signed
              // remainder to a representable integer. Division and Object.is
              // still require Float64, which retains the sign of zero.
              if (e.op === "%" && divisor.kind === "int" && divisor.raw === undefined && Number.isSafeInteger(divisor.value) && divisor.value !== 0) return num(expr)
              return cannotEncode()
            }
            // Even a pair of safe JS integers can lose precision.
            if ((l.type?.kind === "prim" && l.type.mathematical) || (r.type?.kind === "prim" && r.type.mathematical)) return num(expr)
            return num({ kind: "call", name: "SpIntegralNumber", args: [expr] })
          }
          if (l.form !== "other" || r.form !== "other") return cannotEncode()
          return term(expr, "other", l.type)
        }
        case "ternary": {
          const cond = raw(await value(e.cond)),
            t = await value(e.thenExpr, expected),
            f = await value(e.elseExpr, expected)
          const optional = optionBranches(cond, t, f, base(expected), context)
          if (optional) return optional
          if (t.form === "rank" || f.form === "rank") {
            used = true
            return term({ ...e, cond, thenExpr: rank(t), elseExpr: rank(f) }, "rank", PRIM_INT)
          }
          if (t.form !== f.form) return cannotEncode()
          return term({ ...e, cond, thenExpr: t.expr, elseExpr: f.expr }, t.form, t.type ?? f.type)
        }
        case "call": {
          if (e.numberToString && e.args.length === 1) return numberText(await value(e.args[0]!), table, fp, signedZero)
          if (!fp && !signedZero && e.name === "MathFloor" && !available.has(e.name) && e.args.length === 1) {
            const quotient = await floorQuotient(e.args[0]!, value)
            if (quotient) return quotient
          }
          const floatComparison = await numericUtf16Comparison(e.name, e.args, value, fp, compare)
          if (floatComparison !== undefined) return floatComparison
          const extrema = e.name === "MathMin" || e.name === "MathMax"
          const args = await mapAsync(e.args, async (arg) => (extrema ? numericOperand(await value(arg), context, literal) : await value(arg)))
          const predicate = args.length === 1 && optionalPredicate(e.name, args[0]!, context, unary)
          if (predicate) {
            used = true
            return predicate
          }
          if (e.ownSlotTest && args.length === 2) return bool({ ...e, args: [raw(args[0]!), index(args[1]!)] })
          const callee = available.get(e.name)
          if (callee) {
            const sig: Signature = callee === fn && result ? { paramForms, result, used } : await build(callee)
            if (args.length !== sig.paramForms.length) return cannotEncode()
            used ||= sig.used || sig.paramForms.includes("rank")
            // Unwrap a nullable Number only with a checked Some projection.
            const passed = args.map((v, i) => (sig.paramForms[i] === "rank" ? select(callee.params[i]!.type, v) : as(sig.paramForms[i]!, v)))
            passed.push(...tables.argumentsFor(fn.dafnyName, callee.dafnyName))
            return term({ ...e, args: passed }, sig.result.form, sig.result.type)
          }
          if (!fp && e.name === "MathFloor" && args.length === 1) {
            const x = args[0]!
            if (x.form === "integer") return x
            if (x.form === "rank") return term({ kind: "call", name: "SpOrderFloor", args: [x.expr, { kind: "bool", value: signedZero }] }, "rank", PRIM_INT)
          }
          if (args.length === 1 && (e.name === "SpBigIntOfNumber" || e.name === "SpNumberOfBigInt")) {
            return scalarConversion(e, signedZero ? numericRank(args[0]!) : args[0]!, base(args[0]!.type), fp)
          }
          if (e.name === "IntPow" && args.length === 2 && args[0]?.form === "integer" && args[1]?.form === "integer" && args[1].expr.kind === "int" && args[1].expr.value === 2)
            return num({ kind: "call", name: "SpSafeSquare", args: [args[0].expr] })
          const projection = aggregateCall(e, args, context)
          if (projection) return projection
          if (e.name === "JsSameValue" && !same) return cannotEncode()
          if (same && e.name === "JsSameValue" && args.length === 2) return optionalNumericEquality(args[0]!, args[1]!, context, true, same) ?? same(args[0]!, args[1]!)
          if (e.name === "SpUtf16IndexInput" && args.length === 1) {
            const input = args[0]!
            if (input.form === "rank") return input
            if (input.form === "integer") return input
            return cannotEncode()
          }
          if (e.name === "Some" && args.length === 1) {
            const child = args[0]!
            const t = child.type ?? (child.form === "rank" ? PRIM_INT : undefined)
            if (!t) return cannotEncode()
            return term({ ...e, args: [as(physical(t), child)] }, "other", { kind: "option", inner: t })
          }
          if (args.length === 1 && args[0]?.form === "integer" && ["IsNaN", "IsFinite", "IsInteger"].includes(e.name)) {
            // Keep all operand definedness obligations, including array bounds
            // and integral overflow, even when its sort fixes the predicate.
            return bool({ kind: "let", name: "spObservedInteger", value: args[0].expr, body: { kind: "bool", value: e.name !== "IsNaN" } })
          }
          const utf16Args = fp ? floatUtf16Arguments(e.name, args) : orderedUtf16Arguments(e.name, signedZero ? args.map(numericRank) : args)
          if (utf16Args !== undefined) used = true
          if (utf16Args === undefined && args.some((arg) => arg.form === "rank")) {
            used = true
            if (args.length === 1) return unary(e.name, args[0]!)
            if (args.length === 2 && (e.name === "MathMax" || e.name === "MathMin")) return extremum(e.name === "MathMax", args[0]!, args[1]!)
            return cannotEncode()
          }
          if (mixed && args.some((arg) => arg.form === "bigint")) return cannotEncode()
          const call = { ...e, args: utf16Args ?? args.map(raw) }
          return builtinResult(call, args)
        }
        default:
          return cannotEncode()
      }
    }
    const expression = async (e: IrExpr) => raw(await value(e))
    const measure = async (e: IrExpr): Promise<IrExpr> => {
      // Both the cursor conversion and the exact difference are checked.
      const frame = fn.recursiveMap && fn.decreases.includes(e)
      if ((signedZero || fp || (checkedArithmetic && frame)) && e.kind === "binop" && e.op === "-" && e.left.kind === "len") {
        const cursor = await value(e.right)
        if (cursor.form === "rank") {
          const exact: IrExpr = checkedArithmetic
            ? await expression(e)
            : { kind: "call", name: "SpExactNumber", args: [{ ...e, left: await expression(e.left), right: index(cursor) }] }
          if (frame) return { kind: "ternary", cond: await expression({ kind: "call", name: "IsSafeInt", args: [e.right] }), thenExpr: exact, elseExpr: { kind: "int", value: 0 } }
          return exact
        }
      }
      const v = await value(e)
      // The order embedding is strictly increasing on finite numbers.
      // Do not use the unsigned bits of a float, or round away a step.
      if (!fp && v.form === "rank") return { kind: "call", name: "SpOrderMeasure", args: [signedZero ? numericRank(v).expr : v.expr] }
      return raw(v)
    }
    const returns = new Map<IrStmt, Term>()
    const statements = async (body: readonly IrStmt[]): Promise<IrStmt[]> =>
      await mapAsync(body, async (s): Promise<IrStmt> => {
        switch (s.kind) {
          case "varDecl":
          case "ghost": {
            const init = s.kind === "ghost" ? s.expr : s.init
            const declared = s.kind === "varDecl" ? s.type : undefined
            if (!init) {
              // Inlined calls write their result before setting the ready
              // flag. Preserve the uninitialized local and the independent
              // definite-assignment obligation in the translated program.
              if (s.kind !== "varDecl" || !s.ready || !declared) return cannotEncode()
              const form = physical(declared)
              vars.set(s.name, { type: declared, form })
              return { ...s, type: typed(declared, form) }
            }
            const v = await value(init, declared)
            vars.set(s.name, declared ? { ...v, type: declared } : v)
            if (s.kind === "ghost") return { ...s, expr: v.expr }
            const effects = s.effects?.map((p) => {
              const form = physical(p.type)
              vars.set(p.name, { type: p.type, form })
              return { ...p, type: typed(p.type, form) }
            })
            return { ...s, init: v.expr, ...(effects ? { effects } : {}), ...(declared ? { type: typed(declared, v.form) } : {}) }
          }
          case "assign": {
            if (s.index || s.mutatesReference) return cannotEncode()
            const target = vars.get(s.target)
            if (!target) return cannotEncode()
            const v = await value(s.value, target.type)
            return { ...s, value: target.type && base(target.type)?.kind === "option" ? select(target.type, v) : as(target.form, v) }
          }
          case "block":
            return { ...s, ...(signedZero && s.frame ? frameRanks(s.frame, vars, available, physical) : {}), stmts: await statements(s.stmts) }
          case "if":
            return { ...s, cond: await expression(s.cond), thenBranch: await statements(s.thenBranch), ...(s.elseBranch ? { elseBranch: await statements(s.elseBranch) } : {}) }
          case "while": {
            const bounds = signedZero && fn.valueLoopFrames ? carriedRecordBounds(s.body, vars, context) : []
            const loop = {
              ...s,
              cond: await expression(s.cond),
              body: await statements(s.body),
              invariants: [...bounds, ...withSlotObligations(await mapAsync(s.invariants, expression))],
              decreases: await mapAsync(s.decreases, measure),
              ...(s.step ? { step: await statements(s.step) } : {}),
            }
            return signedZero ? withRankMeasure(loop) : loop
          }
          case "return": {
            if (!s.value) return s
            const v = await value(s.value, fn.returnType)
            // Reference shadows can repeat the bindings used by a spread.
            // Keep payload locals in FP64 but identity tokens mathematical.
            const resultStmt = fp && s.identity ? { ...s, identity: (await value(s.identity, fn.resultIdentityType)).expr } : s
            returns.set(resultStmt, v)
            return resultStmt
          }
          case "expr":
          case "assert":
            return { ...s, expr: await expression(s.expr) }
          case "continue":
          case "break":
            return s
          case "havoc":
            if (s.referenceMetadata && s.type) {
              vars.set(s.target, { type: s.type, form: physical(s.type) })
              return s
            }
            return cannotEncode()
        }
      })
    const requires = await mapAsync(fn.requires, expression)
    context.recordReads.clear()
    const body = await statements(fn.body)
    const bodyValue = fn.bodyExpr ? await value(fn.bodyExpr, fn.returnType) : undefined
    const terms = [...returns.values(), ...(bodyValue ? [bodyValue] : [])]
    const optionResult = base(fn.returnType)?.kind === "option"
    const form = optionResult ? "other" : terms.some((t) => t.form === "rank") ? "rank" : (terms[0]?.form ?? "other")
    if (fn.integerResult && form !== "integer") return cannotEncode()
    result = { type: fn.returnType, form }
    const finalizeValue = (v: Term) => (optionResult ? select(fn.returnType, v) : as(form, v))
    const finalize = (s: IrStmt): IrStmt => {
      switch (s.kind) {
        case "return":
          return s.value ? { ...s, value: finalizeValue(returns.get(s)!) } : s
        case "block":
          return { ...s, stmts: s.stmts.map(finalize) }
        case "if":
          return { ...s, thenBranch: s.thenBranch.map(finalize), ...(s.elseBranch ? { elseBranch: s.elseBranch.map(finalize) } : {}) }
        case "while":
          return { ...s, body: s.body.map(finalize), ...(s.step ? { step: s.step.map(finalize) } : {}) }
        default:
          return s
      }
    }
    const postconditions = signedZero ? signedPostconditions : (clauses: IrExpr[]) => clauses
    const mapped = {
      ...fn,
      params: [...fn.params.map((p, i) => ({ ...p, type: typed(p.type, paramForms[i]!) })), ...tables.parameters(fn.dafnyName)],
      returnType: typed(fn.returnType, form),
      ...(fp && fn.postStateOutputs ? { postStateOutputs: fn.postStateOutputs.map((p) => ({ ...p, type: nativeFloatType(p.type) })) } : {}),
      requires: [...fn.params.flatMap((p) => runtimeLengthBound(p.name, base(p.type), context, context.recordReads)), ...requires],
      body: inferCounterBounds(body.map(finalize), new Set([...vars.keys(), ...constants.keys(), ...available.keys()])),
      ...insertPostconditionChecks(fn, await mapAsync(fn.ensures, expression), (e) => postconditions(withSlotObligations([e]))),
      decreases: await mapAsync(fn.decreases, measure),
      ...(bodyValue ? { bodyExpr: finalizeValue(bodyValue) } : {}),
    }
    const output = used ? await specializeExact(mapped) : mapped
    return { fn: checkedArithmetic ? withResultEquation(output) : output, result, paramForms, used }
  }
  const lower = async (fn: IrFunction): Promise<IrFunction | undefined> => {
    try {
      const compiled = await build(fn)
      return compiled.used ? compiled.fn : undefined
    } catch (error) {
      if (error instanceof RangeError) return undefined
      throw error
    }
  }
  const compiledModule = (): IrModule => {
    const compiled = (f: IrFunction) => built.get(f.dafnyName)?.fn ?? f
    return {
      ...mod,
      name: mod.name + (fp ? "_Float64" : "_Order"),
      types: fp ? mod.types.map(nativeFloatDecl) : mod.types,
      sourceTypes: mod.sourceTypes ?? mod.types,
      orderedNumbers: true,
      functions: mod.functions.map(compiled),
      ...(mod.helperFunctions ? { helperFunctions: mod.helperFunctions.map(compiled) } : {}),
    }
  }
  return { lower, compiledModule, needsNumberModel: guard.needs, needsNumberText: (fn: IrFunction) => tables.text.has(fn.dafnyName), sumUsers: tables.used }
}
