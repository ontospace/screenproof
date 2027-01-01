import { childrenOf } from "./ir-children"
import type { IrExpr, IrFunction, IrStmt } from "./types"
import type { Range } from "./utf16-affine"
import {
  EXACT,
  LENGTH,
  SAFE,
  bindValue,
  emptyFacts,
  forget,
  join,
  rangeOf,
  refine,
  setPayload,
  setRange,
  type Facts,
  type IndexDomainOptions,
  type Reachable,
} from "./utf16-integer-domain"

export const assignedIn = (stmts: readonly IrStmt[], out = new Set<string>()): ReadonlySet<string> => {
  for (const stmt of stmts) {
    switch (stmt.kind) {
      case "assign":
      case "havoc":
        out.add(stmt.target)
        break
      case "if":
        assignedIn(stmt.thenBranch, out)
        if (stmt.elseBranch !== undefined) assignedIn(stmt.elseBranch, out)
        break
      case "while":
        assignedIn(stmt.body, out)
        if (stmt.step !== undefined) assignedIn(stmt.step, out)
        break
      case "block":
        assignedIn(stmt.stmts, out)
        break
      case "ghost":
        if (!stmt.declare) out.add(stmt.name)
        break
    }
  }
  return out
}

interface Flow {
  readonly next: Reachable
  readonly break: Reachable
  readonly continue: Reachable
  readonly returns: Reachable
}
const nextOnly = (next: Reachable): Flow => ({ next, break: undefined, continue: undefined, returns: undefined })
const combine = (left: Flow, right: Flow): Flow => ({
  next: join(left.next, right.next),
  break: join(left.break, right.break),
  continue: join(left.continue, right.continue),
  returns: join(left.returns, right.returns),
})

type Check = (e: IrExpr, env: Facts) => void
const ignore: Check = () => {}

const block = (stmts: readonly IrStmt[], initial: Reachable, check: Check): Flow => {
  let flow = nextOnly(initial)
  for (const stmt of stmts) {
    if (flow.next === undefined) break
    flow = combine({ ...flow, next: undefined }, statement(stmt, flow.next, check))
  }
  return flow
}

const iteration = (loop: Extract<IrStmt, { kind: "while" }>, header: Reachable, check: Check): { readonly body: Flow; readonly tail: Flow } => {
  const body = block(loop.body, refine(header, loop.cond, true, false, true), check)
  const tail = block(loop.step ?? [], join(body.next, body.continue), check)
  return { body, tail }
}

const widenRange = (current: Range | undefined, incoming: Range | undefined): Range | undefined => {
  if (current === undefined || incoming === undefined) return undefined
  const low = incoming[0] < current[0] ? EXACT[0] : current[0]
  const high = incoming[1] > current[1] ? EXACT[1] : current[1]
  return low === current[0] && high === current[1] ? current : [low, high]
}

const whileStatement = (loop: Extract<IrStmt, { kind: "while" }>, entry: Facts, check: Check): Flow => {
  const definitions = assignedIn([loop])
  let stabilized = forget(entry, definitions)
  for (const name of definitions) {
    stabilized = setRange(stabilized, name, entry.ranges.get(name))
    stabilized = setPayload(stabilized, name, entry.payloads.get(name))
  }
  const invariants = entry.options.ignoreLoopContracts ? [] : loop.invariants
  const loopHeader = (): Reachable => invariants.reduce<Reachable>((env, inv) => refine(env, inv, true, false), stabilized)
  // Widen an endpoint only when a back edge grows past it. Loss of the
  // integer domain on any edge removes that fact at the head. Both
  // endpoints can widen once, so the iteration terminates.
  while (true) {
    const { tail } = iteration(loop, loopHeader(), ignore)
    const back = join(tail.next, tail.continue)
    if (back === undefined) break
    let widened = stabilized
    for (const name of definitions) {
      const range = widenRange(stabilized.ranges.get(name), back.ranges.get(name))
      if (range !== stabilized.ranges.get(name)) widened = setRange(widened, name, range)
      const payload = widenRange(stabilized.payloads.get(name), back.payloads.get(name))
      if (payload !== stabilized.payloads.get(name)) widened = setPayload(widened, name, payload)
    }
    if (widened === stabilized) break
    stabilized = widened
  }
  const header = loopHeader()
  if (header !== undefined) {
    let beforeInvariant: Reachable = stabilized
    for (const inv of invariants) {
      if (beforeInvariant === undefined) break
      check(inv, beforeInvariant)
      beforeInvariant = refine(beforeInvariant, inv, true, false)
    }
    check(loop.cond, header)
    for (const decreases of loop.decreases) check(decreases, header)
  }
  const { body, tail } = iteration(loop, header, check)
  return {
    next: join(refine(header, loop.cond, false, false, true), join(body.break, tail.break)),
    break: undefined,
    continue: undefined,
    returns: join(body.returns, tail.returns),
  }
}

const statement = (stmt: IrStmt, env: Facts, check: Check): Flow => {
  switch (stmt.kind) {
    case "block":
      return block(stmt.stmts, env, check)
    case "varDecl":
      if (stmt.init !== undefined) check(stmt.init, env)
      return nextOnly(bindValue(env, stmt.name, stmt.init))
    case "assign":
      if (stmt.index !== undefined) check(stmt.index, env)
      check(stmt.value, env)
      return nextOnly(bindValue(env, stmt.target, stmt.index === undefined ? stmt.value : undefined))
    case "havoc":
      return nextOnly(bindValue(env, stmt.target))
    case "if":
      check(stmt.cond, env)
      return combine(block(stmt.thenBranch, refine(env, stmt.cond, true, false, true), check), block(stmt.elseBranch ?? [], refine(env, stmt.cond, false, false, true), check))
    case "while":
      return whileStatement(stmt, env, check)
    case "break":
      return { ...nextOnly(undefined), break: env }
    case "continue":
      return { ...nextOnly(undefined), continue: env }
    case "return":
      if (stmt.value !== undefined) check(stmt.value, env)
      return { ...nextOnly(undefined), returns: bindValue(env, "\\result", stmt.value) }
    case "ghost":
      check(stmt.expr, env)
      return nextOnly(bindValue(env, stmt.name, stmt.expr))
    case "expr":
    case "assert":
      check(stmt.expr, env)
      return nextOnly(env)
    default:
      return nextOnly(env)
  }
}

/**
 * Check the representation of JS Number operands at UTF-16 calls. Numeric
 * inputs are unknown until entry contracts or exact arithmetic establish an
 * integer domain. Sequence operations and contracts still go to the solver.
 */
export const findUncertifiedUtf16Inputs = (
  requires: readonly IrExpr[],
  ensures: readonly IrExpr[],
  decreases: readonly IrExpr[],
  stmts: readonly IrStmt[],
  options: IndexDomainOptions = {}
): ReadonlySet<IrExpr> => {
  const names = [...requires, ...ensures, ...decreases]
  const unsupported = new Set<IrExpr>()
  const checkExpr = (e: IrExpr, env: Facts, inRequirements: boolean): void => {
    if (e.kind === "call" && e.name === "SpUtf16IndexInput") {
      const arg = e.args[0]!
      const inputType = e.parameterTypes?.[0]
      if ((inputType?.kind === "prim" && inputType.name === "real") || rangeOf(arg, env) === undefined) unsupported.add(e)
    }
    const branch = (body: IrExpr, facts: Reachable): void => {
      if (facts !== undefined) checkExpr(body, facts, inRequirements)
    }
    if (e.kind === "quant") {
      let quantEnv = env
      for (const v of e.vars) {
        const type = v.type
        const range = type === undefined || (type.kind === "prim" && type.name === "int") ? SAFE : type.kind === "prim" && type.name === "nat" ? LENGTH : undefined
        quantEnv = setRange(forget(quantEnv, new Set([v.name])), v.name, range)
      }
      checkExpr(e.body, quantEnv, false)
    } else if (e.kind === "let") {
      checkExpr(e.value, env, inRequirements)
      const local = bindValue(env, e.name, e.value)
      for (const check of e.checks ?? []) checkExpr(check, local, inRequirements)
      checkExpr(e.body, local, inRequirements)
    } else if (e.kind === "seqInit") {
      checkExpr(e.len, env, inRequirements)
      const local = setRange(forget(env, new Set([e.name])), e.name, LENGTH)
      const beforeGuard = refine(local, { kind: "binop", op: "<", left: { kind: "var", name: e.name }, right: e.len }, true, false)
      branch(e.guard, beforeGuard)
      branch(e.body, refine(beforeGuard, e.guard, true, false))
    } else if (e.kind === "mapInit") {
      checkExpr(e.target, env, inRequirements)
      checkExpr(e.body, forget(env, new Set([e.name])), inRequirements)
    } else if (e.kind === "ternary") {
      checkExpr(e.cond, env, inRequirements)
      branch(e.thenExpr, refine(env, e.cond, true, inRequirements, true))
      branch(e.elseExpr, refine(env, e.cond, false, inRequirements, true))
    } else if (e.kind === "binop" && (e.op === "&&" || e.op === "||" || e.op === "==>")) {
      checkExpr(e.left, env, inRequirements)
      branch(e.right, refine(env, e.left, e.op !== "||", inRequirements, true))
    } else {
      for (const child of childrenOf(e)) checkExpr(child, env, inRequirements)
    }
  }
  const check: Check = (e, env) => checkExpr(e, env, false)
  if (!names.some(containsInput) && !stmts.some(statementContainsInput)) return unsupported
  let entry: Reachable = emptyFacts(options)
  for (const r of requires) {
    if (entry === undefined) break
    checkExpr(r, entry, true)
    entry = refine(entry, r, true, true)
  }
  if (entry === undefined) return unsupported
  for (const d of decreases) check(d, entry)
  const exit = block(stmts, entry, check)
  const result = exit.returns?.ranges.get("\\result")
  for (const e of ensures) check(e, setRange(entry, "\\result", result))
  return unsupported
}

const containsInput = (e: IrExpr): boolean => (e.kind === "call" && e.name === "SpUtf16IndexInput") || childrenOf(e).some(containsInput)

const statementContainsInput = (s: IrStmt): boolean => {
  switch (s.kind) {
    case "block":
      return s.stmts.some(statementContainsInput)
    case "varDecl":
      return s.init !== undefined && containsInput(s.init)
    case "assign":
      return (s.index !== undefined && containsInput(s.index)) || containsInput(s.value)
    case "ghost":
    case "expr":
    case "assert":
      return containsInput(s.expr)
    case "return":
      return s.value !== undefined && containsInput(s.value)
    case "if":
      return containsInput(s.cond) || s.thenBranch.some(statementContainsInput) || (s.elseBranch?.some(statementContainsInput) ?? false)
    case "while":
      return (
        containsInput(s.cond) ||
        s.invariants.some(containsInput) ||
        s.decreases.some(containsInput) ||
        s.body.some(statementContainsInput) ||
        (s.step?.some(statementContainsInput) ?? false)
      )
    default:
      return false
  }
}

const functionBody = (fn: IrFunction): readonly IrStmt[] => (fn.bodyExpr !== undefined && fn.body.length === 0 ? [{ kind: "return", value: fn.bodyExpr }] : fn.body)

/**
 * Interpret reachable return values in the callee's own bindings, seeded
 * from the caller's ranges. No callee contract can introduce a range.
 * Recursion and the work cap leave the result unknown.
 */
export const createUtf16IndexCertification =
  (functions: ReadonlyMap<string, IrFunction>, stringBindings: ReadonlyMap<string, ReadonlySet<string>>): ((fn: IrFunction) => ReadonlySet<IrExpr>) =>
  (root) => {
    const active = new Set<string>([root.dafnyName])
    const summaries = new Map<string, Range | undefined>()
    let remaining = 64
    const callRange: NonNullable<IndexDomainOptions["callRange"]> = (call, caller) => {
      const fn = functions.get(call.name)
      if (
        fn === undefined ||
        fn.isExtern ||
        fn.unresolvedCallParameters ||
        fn.typeParams.length ||
        call.args.length !== fn.params.length ||
        active.has(fn.dafnyName) ||
        fn.trustNotes.some((note) => note.kind !== "float-semantics" && note.kind !== "utf16-index")
      )
        return undefined
      const type = fn.returnType
      if (type.kind !== "prim" || type.runtime === "bigint" || !["int", "nat", "real"].includes(type.name)) return undefined
      const args = call.args.map((arg) => rangeOf(arg, caller))
      const key = `${fn.dafnyName}(${args.map((range) => range?.join(":") ?? "?").join(",")})`
      if (summaries.has(key)) return summaries.get(key)
      if (remaining <= 0 || active.size >= 8) return undefined
      remaining--
      active.add(fn.dafnyName)
      const options = { callRange, ignoreLoopContracts: true as const, ...bindingsFor(fn) }
      let entry = emptyFacts(options)
      for (const [i, param] of fn.params.entries()) entry = setRange(entry, param.name, args[i])
      const flow = block(functionBody(fn), entry, ignore)
      const result = flow.next === undefined ? flow.returns?.ranges.get("\\result") : undefined
      active.delete(fn.dafnyName)
      summaries.set(key, result)
      return result
    }
    const bindingsFor = (fn: IrFunction): Pick<IndexDomainOptions, "stringBindings"> => {
      const names = stringBindings.get(fn.dafnyName)
      return names === undefined ? {} : { stringBindings: names }
    }
    return findUncertifiedUtf16Inputs(root.requires, root.ensures, root.decreases, functionBody(root), { callRange, ...bindingsFor(root) })
  }
