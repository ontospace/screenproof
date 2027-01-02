import { FpExpressions, type FpScope } from "./fp-expressions"
import { FpInputs } from "./fp-inputs"
import { inductLoop, type FpCandidate, type FpLoop, type FpObligation, type FpObligationKind, type FpPath } from "./fp-induction"
import { FALSE, TRUE, UNDEFINED, UNKNOWN, FpTerms, type FpBool, type FpValue } from "./fp-terms"
import type { ContractDirective, IrExpr, IrFunction, IrModule, IrStmt, IrTypeDecl } from "./types"

interface Flow extends FpPath {
  readonly flow: "normal" | "break" | "continue" | "return"
  readonly value?: FpValue
}
type Loop = Extract<IrStmt, { kind: "while" }>
export class FpProgramLimit extends Error {}

export class FpProgram {
  readonly terms = new FpTerms()
  readonly inputs: FpInputs
  readonly obligations: FpObligation[] = []
  readonly candidates: FpCandidate[] = []
  readonly loops: FpLoop[] = []
  readonly precondition: FpBool
  readonly normalDomain: FpBool
  private readonly permittedThrow: FpBool
  readonly preObligations: number
  readonly expressions: FpExpressions
  private fuel = 30_000
  inlinedCalls = 0
  private readonly callees: ReadonlyMap<string, IrFunction>
  private readonly memo = new Map<string, { readonly under: FpBool; readonly value: FpValue }[]>()

  constructor(
    readonly root: IrFunction,
    mod?: IrModule,
    private readonly reachLimit?: number
  ) {
    this.inputs = new FpInputs(this.terms, root, mod?.types ?? [])
    const functions = mod === undefined ? [root] : [...mod.functions, ...(mod.helperFunctions ?? [])]
    this.callees = new Map(functions.map((fn) => [fn.dafnyName, mod?.sourceFunctions?.get(fn.dafnyName) ?? fn]))
    this.expressions = new FpExpressions(
      this.terms,
      this.inputs,
      new Map((mod?.consts ?? []).map((c) => [c.name, c.value])),
      () => this.tick(),
      (name, args, under, stack) => this.call(name, args, under, stack),
      (under, reason) => this.check("unsupported", under, FALSE, reason),
      (under, access) => this.check("definedness", under, FALSE, access),
      (under, goal, detail) => this.check("assertion", under, goal, detail),
      this.tags(mod?.types ?? [])
    )
    const scope: FpScope = { vars: this.inputs.initial, initial: this.inputs.initial, stack: [root.dafnyName] }
    this.precondition = this.requires(root, scope, TRUE, false)
    // Evaluate the exception contract once on the original inputs. A
    // throw consumes its path, so it cannot reach a later postcondition.
    const normal = root.exceptional ? this.bool(root.exceptional.normal, scope, this.precondition) : TRUE
    this.normalDomain = this.terms.and(this.precondition, normal)
    this.permittedThrow = root.exceptional ? this.terms.and(this.bool(root.exceptional.allowed, scope, this.precondition), this.terms.not(normal)) : FALSE
    this.preObligations = this.obligations.length
    const entry: Flow = { scope, under: this.precondition, flow: "normal" }
    // Returning paths are disjoint. A single SSA join retains all return
    // values while lowering each postcondition once, even in large switches.
    const returned: { under: FpBool; value: FpValue }[] = []
    for (const exit of this.exits(root, entry)) {
      if (exit.flow !== "return" || exit.value === undefined) {
        this.check("unsupported", exit.under, FALSE, "a reachable function exit has no modeled return value")
        continue
      }
      returned.push({ under: exit.under, value: exit.value })
    }
    if (!returned.length) return
    const reached = this.terms.or(...returned.map((exit) => exit.under))
    if (root.exceptional?.exact) this.check("definedness", reached, normal, "returned normally when a throw was required")
    let result = returned.at(-1)!.value
    for (let i = returned.length - 2; i >= 0; i--) {
      const exit = returned[i]!
      result = this.terms.select(exit.under, exit.value, result)
    }
    // The body has returned. A postcondition may invoke that same function
    // at a different input. Start a new call stack so this checks the new
    // preconditions and evaluates the body instead of assuming its contract.
    const post: FpScope = { ...scope, result, stack: [] }
    for (const [i, clause] of root.ensures.entries()) {
      const text = root.ensuresText?.[i - (root.ensures.length - (root.ensuresText?.length ?? 0))]
      const holds = this.bool(clause, post, reached)
      this.check("postcondition", reached, holds, text ?? "modeled result type")
    }
  }

  private tags(decls: readonly IrTypeDecl[]): Map<string, { field: string; tag: string | number | boolean }> {
    const tags = new Map<string, { field: string; tag: string | number | boolean }>()
    for (const decl of decls) {
      if (decl.kind !== "datatype" || decl.tagField === undefined) continue
      for (const variant of decl.variants) {
        if (variant.tag !== undefined) tags.set(variant.name, { field: decl.tagField, tag: variant.tag })
      }
    }
    return tags
  }

  private tick(): void {
    this.fuel -= 1
    if (this.fuel < 0) throw new FpProgramLimit("symbolic Float64 control or expression limit reached")
  }

  private check(kind: FpObligationKind, under: FpBool, goal: FpBool, detail: string, clause?: ContractDirective): void {
    if (under.literal === false) return
    // Keep the checked exit guard even when typed lowering determines the
    // clause's Boolean value. Its meaning belongs in the proof evidence.
    const violation = this.terms.bool(`(and ${under.text} (not ${goal.text}))`)
    this.obligations.push({ kind, violation, detail, ...(clause === undefined ? {} : { clause }) })
  }

  private bool(expr: IrExpr, scope: FpScope, under: FpBool, coerce = false): FpBool {
    if (under.literal === false) return FALSE
    return this.expressions.boolean(this.expressions.evaluate(expr, scope, under), under, coerce)
  }

  private requires(fn: IrFunction, scope: FpScope, under: FpBool, check: boolean): FpBool {
    let path = under
    for (const requirement of fn.requires) {
      // At entry FpInputs constructs only typed values for occupied slots.
      // Unobserved contents need no existential choice in a universal proof.
      // Feasibility and counterexamples still replay the complete quantified
      // type domain. User clauses and obligations at calls are never omitted.
      if (!check && requirement.kind === "quant" && requirement.elementRefinement) continue
      const bool = this.bool(requirement, scope, path)
      if (check) this.check("requires", path, bool, `precondition of ${fn.name}`)
      path = this.terms.and(path, bool)
    }
    return path
  }

  private valueKey(v: FpValue): string | undefined {
    switch (v.kind) {
      case "num":
      case "bool":
      case "utf16":
        return `${v.kind}:${v.text}`
      case "string":
        return `str:${JSON.stringify(v.value)}`
      case "null":
      case "undefined":
        return v.kind
      case "choice": {
        const y = this.valueKey(v.yes)
        const n = this.valueKey(v.no)
        return y !== undefined && n !== undefined ? `ite(${v.cond.text},${y},${n})` : undefined
      }
      default:
        return undefined
    }
  }

  private call(name: string, values: readonly FpValue[], under: FpBool, stack: readonly string[]): FpValue | undefined {
    const fn = this.callees.get(name)
    if (fn === undefined) return undefined
    const argKeys = fn.isPure && !fn.isMethod && !fn.isExtern && !fn.exceptional && fn.params.length === values.length ? values.map((v) => this.valueKey(v)) : undefined
    const memoKey = argKeys !== undefined && argKeys.every((k): k is string => k !== undefined) ? `${fn.dafnyName}(${argKeys.join(",")})` : undefined
    if (memoKey !== undefined) {
      const hits = this.memo.get(memoKey)
      const hit = hits?.find((entry) => this.terms.implies(under, entry.under) === true)
      if (hit !== undefined) {
        const vars = new Map(fn.params.map((p, index) => [p.name, values[index]!]))
        const scope: FpScope = { vars, initial: vars, stack: [...stack, name], inCall: true }
        this.requires(fn, scope, under, true)
        return hit.value
      }
    }
    const before = this.obligations.length
    const expansion = this.inline(fn, values, under, stack, false)
    if (!expansion) return UNKNOWN
    const { exits, path } = expansion
    // Acyclic helper paths are mutually exclusive. Each path contributes its
    // actual return value. The default is unreachable on a supported call.
    const returned = exits.filter((exit) => exit.flow === "return" && exit.value !== undefined)
    const incomplete = exits.filter((exit) => exit.flow !== "return" || exit.value === undefined)
    for (const exit of incomplete) this.check("unsupported", exit.under, FALSE, `helper ${fn.name} has an unmodeled exit`)
    this.check("unsupported", path, this.terms.or(...returned.map((exit) => exit.under)), `helper ${fn.name} has no complete return path`)
    let value: FpValue = returned.at(-1)?.value ?? UNKNOWN
    for (const exit of returned.slice(0, -1).toReversed()) value = this.terms.select(exit.under, exit.value!, value)
    if (memoKey !== undefined && incomplete.length === 0 && value.kind !== "unknown") {
      // Cache only when the body added no obligations beyond requires/return-completeness.
      const extra = this.obligations.slice(before).some((o) => o.kind !== "requires" && o.detail !== `helper ${fn.name} has no complete return path`)
      if (!extra) {
        const bucket = this.memo.get(memoKey) ?? []
        bucket.push({ under: path, value })
        this.memo.set(memoKey, bucket)
      }
    }
    return value
  }

  private inline(fn: IrFunction, values: readonly FpValue[], under: FpBool, stack: readonly string[], tail: boolean) {
    this.inlinedCalls++
    const name = fn.dafnyName
    if (fn.abruptOnly) {
      this.check("unsupported", under, FALSE, "a throwing call needs exceptional control flow")
      return undefined
    }
    if (
      stack.includes(name) ||
      stack.length >= 48 ||
      fn.isExtern ||
      fn.unresolvedCallParameters ||
      fn.bigintArithmetic ||
      fn.params.length !== values.length ||
      fn.trustNotes.some((note) => note.kind !== "float-semantics")
    ) {
      this.check("unsupported", under, FALSE, `the body of helper ${fn.name} cannot be composed under Float64 semantics`)
      return undefined
    }
    const vars = new Map(fn.params.map((p, index) => [p.name, values[index]!]))
    const scope: FpScope = { vars, initial: vars, stack: [...stack, name], ...(tail ? {} : { inCall: true as const }) }
    const path = this.requires(fn, scope, under, true)
    const entry: Flow = { scope, under: path, flow: "normal" }
    return { exits: this.exits(fn, entry), path }
  }

  private returning(expr: IrExpr, path: Flow): readonly Flow[] {
    const evaluate = (e: IrExpr) => this.expressions.evaluate(e, path.scope, path.under)
    // A tail call returns its completion to the outermost caller. Route
    // each normal result to its postconditions and each throw to its
    // exception predicate. Neither arguments nor postcondition expressions
    // are tail calls: they must still produce values on the path of use.
    if (!path.scope.inCall && expr.kind === "call" && !expr.arrayEdit && !expr.pendingMethod && !expr.sourceMethod) {
      const target = this.callees.get(expr.name)
      if (target?.exceptional) {
        const expansion = this.inline(target, expr.args.map(evaluate), path.under, path.scope.stack, true)
        return expansion?.exits ?? []
      }
    }
    return [{ ...path, flow: "return", value: evaluate(expr) }]
  }

  private exits(fn: IrFunction, entry: Flow): readonly Flow[] {
    if (fn.body.length === 0 && fn.bodyExpr !== undefined) {
      return this.returning(fn.bodyExpr, entry)
    }
    const exits = this.block(fn.body, entry)
    if (fn.returnType.kind === "prim" && fn.returnType.name === "unit") {
      return exits.map((exit) => (exit.flow === "normal" ? { ...exit, flow: "return", value: UNDEFINED } : exit))
    }
    return exits
  }

  private block(stmts: readonly IrStmt[], entry: Flow): readonly Flow[] {
    let paths: readonly Flow[] = [entry]
    for (const stmt of stmts) {
      const branches = paths.flatMap((path) => {
        this.tick()
        if (path.under.literal === false) return []
        return path.flow === "normal" ? this.statement(stmt, path) : [path]
      })
      paths = this.joinNormal(branches)
    }
    return paths
  }

  // A structured branch splits a state into disjoint guards. At a
  // continuation, a guarded phi for each live binding is equivalent to
  // enumerating the product of all earlier branch outcomes. Abrupt
  // completions retain their own path and payload until their target.
  private joinNormal(branches: readonly Flow[]): readonly Flow[] {
    const active = branches.filter((p) => p.flow === "normal" && p.under.literal !== false)
    if (active.length < 2) return branches
    const first = active[0]!
    const vars = new Map(first.scope.vars)
    for (const branch of active.slice(1)) {
      for (const [name, old] of vars) {
        const value = branch.scope.vars.get(name)
        // Do not carry a declaration out of only one block.
        if (!value) vars.delete(name)
        else if (value !== old) vars.set(name, this.terms.select(branch.under, value, old))
      }
    }
    const under = this.terms.or(...active.map((p) => p.under))
    return [...branches.filter((p) => p.flow !== "normal"), { flow: "normal", under, scope: { ...first.scope, vars } }]
  }

  private statement(stmt: IrStmt, path: Flow): readonly Flow[] {
    const value = (expr: IrExpr): FpValue => this.expressions.evaluate(expr, path.scope, path.under)
    const bind = (name: string, expression: FpValue): readonly Flow[] => [{ ...path, scope: { ...path.scope, vars: new Map(path.scope.vars).set(name, expression) } }]
    switch (stmt.kind) {
      case "throw":
        if (path.scope.inCall) this.check("definedness", path.under, FALSE, "a value-consuming call must return normally")
        else this.check("definedness", path.under, this.permittedThrow, "throw outside the permitted domain")
        return []
      case "return":
        return stmt.value === undefined ? [{ ...path, flow: "return", value: UNDEFINED }] : this.returning(stmt.value, path)
      case "break":
      case "continue":
        return [{ ...path, flow: stmt.kind }]
      case "varDecl":
        return bind(stmt.name, stmt.init === undefined ? UNDEFINED : value(stmt.init))
      case "assign":
        if (stmt.mutatesReference !== undefined || stmt.index !== undefined || stmt.referenceTarget !== undefined || !path.scope.vars.has(stmt.target)) {
          this.check("unsupported", path.under, FALSE, "a mutation needs the reference heap model")
          return []
        }
        return bind(stmt.target, value(stmt.value))
      case "block":
        return this.block(stmt.stmts, path)
      case "if": {
        const cond = this.bool(stmt.cond, path.scope, path.under, true)
        const yes = { ...path, under: this.terms.and(path.under, cond) }
        const no = { ...path, under: this.terms.and(path.under, this.terms.not(cond)) }
        return [...this.block(stmt.thenBranch, yes), ...this.block(stmt.elseBranch ?? [], no)]
      }
      case "while":
        if (this.reachLimit !== undefined) return this.unroll(stmt, path, this.reachLimit)
        if (path.scope.inCall) {
          this.check("unsupported", path.under, FALSE, "a loop inside an inlined helper needs a relational call summary")
          return []
        }
        return inductLoop({
          loop: stmt,
          path,
          terms: this.terms,
          expressions: this.expressions,
          candidates: this.candidates,
          loops: this.loops,
          check: (...args) => this.check(...args),
          run: (stmts, entry) => this.block(stmts, entry),
        })
      case "assert": {
        const assertion = this.bool(stmt.expr, path.scope, path.under)
        this.check("assertion", path.under, assertion, "source assertion")
        return [{ ...path, under: this.terms.and(path.under, assertion) }]
      }
      case "ghost":
        return bind(stmt.name, value(stmt.expr))
      case "expr":
        value(stmt.expr)
        return [path]
      case "havoc":
        this.check("unsupported", path.under, FALSE, "a havoc variable needs a typed nondeterministic model")
        return []
    }
  }

  /** Explore completed concrete-path formulas for refutation only. */
  private unroll(loop: Loop, start: Flow, bound: number): readonly Flow[] {
    const exits: Flow[] = []
    let heads = [start]
    for (let iteration = 0; iteration <= bound && heads.length > 0; iteration += 1) {
      const next: Flow[] = []
      for (const path of heads) {
        this.tick()
        if (path.under.literal === false) continue
        const invariants = loop.invariants.map((expression) => this.bool(expression, path.scope, path.under))
        invariants.forEach((goal, i) => {
          const clause = loop.invariantClauses?.[i - (loop.invariants.length - (loop.invariantClauses?.length ?? 0))]
          this.check("invariant", path.under, goal, "source loop invariant", clause)
        })
        const consistent = this.terms.and(path.under, ...invariants)
        const cond = this.bool(loop.cond, path.scope, consistent, true)
        exits.push({ ...path, under: this.terms.and(consistent, this.terms.not(cond)) })
        if (iteration === bound) continue
        const taken = { ...path, under: this.terms.and(consistent, cond) }
        for (const end of this.block(loop.body, taken)) {
          if (end.flow === "return" || end.flow === "break") {
            exits.push(end.flow === "break" ? { ...end, flow: "normal" } : end)
          } else {
            next.push(...this.block(loop.step ?? [], { ...end, flow: "normal" }))
          }
        }
      }
      heads = next
    }
    return exits
  }
}
