// Concrete HIR UI-machine counterexample finder and solver output sanitizer for human- and agent-legible diagnostics.
import type { HirBinOp, HirExpr, HirFunction, HirModule, HirType } from "./hir-types"

export interface HumanMachineCounterexample {
  readonly summary: string
  readonly trace: string
  readonly messageTag?: string
}

type HirVal = number | boolean | string | Readonly<Record<string, unknown>> | readonly HirVal[]
type HirEnv = ReadonlyMap<string, HirVal>

const isHirRecord = (val: HirVal | undefined): val is Readonly<Record<string, HirVal>> => val !== undefined && typeof val === "object" && !Array.isArray(val)

const NUM_BIN_OPS: Readonly<Partial<Record<HirBinOp, (l: number, r: number) => HirVal | undefined>>> = {
  "+": (l, r) => l + r,
  "-": (l, r) => l - r,
  "*": (l, r) => l * r,
  "/": (l, r) => (r === 0 ? undefined : Math.trunc(l / r)),
  "%": (l, r) => (r === 0 ? undefined : l % r),
  "<": (l, r) => l < r,
  "<=": (l, r) => l <= r,
  ">": (l, r) => l > r,
  ">=": (l, r) => l >= r,
}

const evalBin = (op: HirBinOp, l: HirVal, r: HirVal): HirVal | undefined => {
  if (op === "==") return l === r
  if (op === "!=") return l !== r
  if (op === "&&" || op === "||") return evalBoolBin(op, l, r)
  return evalScalarBin(op, l, r)
}

const evalBoolBin = (op: "&&" | "||", l: HirVal, r: HirVal): HirVal | undefined => (typeof l === "boolean" && typeof r === "boolean" ? (op === "&&" ? l && r : l || r) : undefined)

const evalScalarBin = (op: HirBinOp, l: HirVal, r: HirVal): HirVal | undefined => {
  if (typeof l === "number" && typeof r === "number") return NUM_BIN_OPS[op]?.(l, r)
  return op === "+" && typeof l === "string" && typeof r === "string" ? l + r : undefined
}

const evalFields = (
  fields: readonly { readonly name: string; readonly value: HirExpr }[],
  env: HirEnv,
  fns: ReadonlyMap<string, HirFunction>,
  depth: number
): HirVal | undefined => {
  const rec: Record<string, HirVal> = {}
  for (const f of fields) {
    const v = evalExpr(f.value, env, fns, depth + 1)
    if (v === undefined) return undefined
    rec[f.name] = v
  }
  return rec
}

const evalUpdate = (expr: Extract<HirExpr, { kind: "update" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const base = evalExpr(expr.base, env, fns, depth + 1)
  if (!isHirRecord(base)) return undefined
  const next: Record<string, HirVal> = { ...base }
  for (const u of expr.updates) {
    const v = evalExpr(u.value, env, fns, depth + 1)
    if (v === undefined) return undefined
    next[u.name] = v
  }
  return next
}

const evalCall = (expr: Extract<HirExpr, { kind: "call" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const fn = fns.get(expr.name)
  if (fn === undefined || fn.params.length !== expr.args.length) return undefined
  const nextEnv = new Map<string, HirVal>()
  for (let i = 0; i < fn.params.length; i += 1) {
    const v = evalExpr(expr.args[i]!, env, fns, depth + 1)
    if (v === undefined) return undefined
    nextEnv.set(fn.params[i]!.name, v)
  }
  return evalExpr(fn.body, nextEnv, fns, depth + 1)
}

const evalArray = (expr: Extract<HirExpr, { kind: "array" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const out: HirVal[] = []
  for (const item of expr.items) {
    const v = evalExpr(item, env, fns, depth + 1)
    if (v === undefined) return undefined
    out.push(v)
  }
  return out
}

const evalLet = (expr: Extract<HirExpr, { kind: "let" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const v = evalExpr(expr.value, env, fns, depth + 1)
  if (v === undefined) return undefined
  const nextEnv = new Map(env)
  nextEnv.set(expr.name, v)
  return evalExpr(expr.body, nextEnv, fns, depth + 1)
}

const isShortCircuit = (op: HirBinOp, l: HirVal): boolean => (op === "&&" && l === false) || (op === "||" && l === true)

const evalBinOp = (expr: Extract<HirExpr, { kind: "binop" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const l = evalExpr(expr.left, env, fns, depth + 1)
  if (l === undefined) return undefined
  if (isShortCircuit(expr.op, l)) return l
  const r = evalExpr(expr.right, env, fns, depth + 1)
  return r === undefined ? undefined : evalBin(expr.op, l, r)
}

const evalUnOp = (expr: Extract<HirExpr, { kind: "unop" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const inner = evalExpr(expr.expr, env, fns, depth + 1)
  if (expr.op === "!") return typeof inner === "boolean" ? !inner : undefined
  return typeof inner === "number" ? -inner : undefined
}

const evalField = (expr: Extract<HirExpr, { kind: "field" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const target = evalExpr(expr.target, env, fns, depth + 1)
  return isHirRecord(target) ? target[expr.field] : undefined
}

const evalIndex = (expr: Extract<HirExpr, { kind: "index" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const target = evalExpr(expr.target, env, fns, depth + 1)
  const idx = evalExpr(expr.index, env, fns, depth + 1)
  return Array.isArray(target) && typeof idx === "number" ? target[idx] : undefined
}

const evalLen = (expr: Extract<HirExpr, { kind: "len" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const target = evalExpr(expr.target, env, fns, depth + 1)
  return Array.isArray(target) || typeof target === "string" ? target.length : undefined
}

const evalIf = (expr: Extract<HirExpr, { kind: "if" }>, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number): HirVal | undefined => {
  const cond = evalExpr(expr.cond, env, fns, depth + 1)
  return typeof cond === "boolean" ? evalExpr(cond ? expr.thenExpr : expr.elseExpr, env, fns, depth + 1) : undefined
}

type ExprEvalFn = (expr: HirExpr, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth: number) => HirVal | undefined

const EVAL_DISPATCH: Readonly<Record<HirExpr["kind"], ExprEvalFn>> = {
  int: (e) => (e as Extract<HirExpr, { kind: "int" }>).value,
  real: (e) => (e as Extract<HirExpr, { kind: "real" }>).value,
  bool: (e) => (e as Extract<HirExpr, { kind: "bool" }>).value,
  string: (e) => (e as Extract<HirExpr, { kind: "string" }>).value,
  var: (e, env) => env.get((e as Extract<HirExpr, { kind: "var" }>).name),
  field: (e, env, fns, d) => evalField(e as Extract<HirExpr, { kind: "field" }>, env, fns, d),
  index: (e, env, fns, d) => evalIndex(e as Extract<HirExpr, { kind: "index" }>, env, fns, d),
  len: (e, env, fns, d) => evalLen(e as Extract<HirExpr, { kind: "len" }>, env, fns, d),
  binop: (e, env, fns, d) => evalBinOp(e as Extract<HirExpr, { kind: "binop" }>, env, fns, d),
  unop: (e, env, fns, d) => evalUnOp(e as Extract<HirExpr, { kind: "unop" }>, env, fns, d),
  if: (e, env, fns, d) => evalIf(e as Extract<HirExpr, { kind: "if" }>, env, fns, d),
  record: (e, env, fns, d) => evalFields((e as Extract<HirExpr, { kind: "record" }>).fields, env, fns, d),
  update: (e, env, fns, d) => evalUpdate(e as Extract<HirExpr, { kind: "update" }>, env, fns, d),
  array: (e, env, fns, d) => evalArray(e as Extract<HirExpr, { kind: "array" }>, env, fns, d),
  call: (e, env, fns, d) => evalCall(e as Extract<HirExpr, { kind: "call" }>, env, fns, d),
  let: (e, env, fns, d) => evalLet(e as Extract<HirExpr, { kind: "let" }>, env, fns, d),
  quant: () => undefined,
}

const evalExpr = (expr: HirExpr, env: HirEnv, fns: ReadonlyMap<string, HirFunction>, depth = 0): HirVal | undefined =>
  depth > 40 ? undefined : EVAL_DISPATCH[expr.kind](expr, env, fns, depth)

const formatVal = (val: HirVal): string => {
  if (isHirRecord(val)) {
    const inner = Object.entries(val)
      .map(([k, v]) => `${k}: ${formatVal(v)}`)
      .join(", ")
    return `{ ${inner} }`
  }
  if (Array.isArray(val)) return `[${val.map(formatVal).join(", ")}]`
  return typeof val === "string" ? JSON.stringify(val) : String(val)
}

const resolveType = (t: HirType | undefined, hir: HirModule): HirType | undefined => (t?.kind === "ref" ? (hir.types.find((d) => d.name === t.name)?.type ?? t) : t)

const SAMPLE_BY_KIND: Readonly<Partial<Record<HirType["kind"], readonly HirVal[]>>> = {
  int: [1, 5, 10, 0],
  real: [1, 5, 10, 0],
  bool: [true, false],
  string: ["a"],
}

const collectFieldChoices = (fields: readonly { readonly name: string; readonly type: HirType }[]): Record<string, readonly HirVal[]> | undefined => {
  const choices: Record<string, readonly HirVal[]> = {}
  for (const f of fields) {
    const sample = SAMPLE_BY_KIND[f.type.kind]
    if (sample === undefined) return undefined
    choices[f.name] = sample
  }
  return choices
}

const expandVariantMessages = (tagField: string, v: { readonly tag: string; readonly fields: readonly { readonly name: string; readonly type: HirType }[] }): HirVal[] => {
  if (v.fields.length === 0) return [{ [tagField]: v.tag }]
  const choices = collectFieldChoices(v.fields)
  if (choices === undefined) return []
  const out: HirVal[] = []
  const keys = Object.keys(choices)
  const build = (idx: number, acc: Record<string, HirVal>): void => {
    if (out.length >= 16) return
    if (idx === keys.length) {
      out.push({ [tagField]: v.tag, ...acc })
      return
    }
    const k = keys[idx]!
    for (const val of choices[k]!) build(idx + 1, { ...acc, [k]: val })
  }
  build(0, {})
  return out
}

const enumerateMessages = (hir: HirModule): readonly HirVal[] => {
  const mType = resolveType(hir.machine?.messageType, hir)
  if (mType?.kind !== "union") return []
  return mType.variants.flatMap((v) => expandVariantMessages(mType.tagField, v))
}

const formatMsgLabel = (msg: HirVal, tagField: string): string => {
  if (!isHirRecord(msg)) return formatVal(msg)
  const tag = String(msg[tagField] ?? "event")
  const extras = Object.entries(msg)
    .filter(([k]) => k !== tagField)
    .map(([k, v]) => `${k}: ${formatVal(v)}`)
  return extras.length > 0 ? `${tag}(${extras.join(", ")})` : tag
}

const runStep = (updateFn: HirFunction, wrapsState: boolean, state: HirVal, msg: HirVal, fns: ReadonlyMap<string, HirFunction>): HirVal | undefined => {
  const env = new Map<string, HirVal>([
    [updateFn.params[0]!.name, state],
    [updateFn.params[1]!.name, msg],
  ])
  const res = evalExpr(updateFn.body, env, fns)
  if (!wrapsState) return res
  return isHirRecord(res) ? res.state : undefined
}

const checkInvariant = (invFn: HirFunction, state: HirVal, fns: ReadonlyMap<string, HirFunction>): boolean | undefined => {
  const res = evalExpr(invFn.body, new Map([[invFn.params[0]!.name, state]]), fns)
  return typeof res === "boolean" ? res : undefined
}

const makeWitness = (tag: string, steps: readonly string[]): HumanMachineCounterexample => ({
  summary: `Invariant violated after message "${tag}".`,
  trace: steps.join(" -> "),
  messageTag: tag,
})

interface BfsCtx {
  readonly updateFn: HirFunction
  readonly invFn: HirFunction
  readonly wrapsState: boolean
  readonly msgs: readonly HirVal[]
  readonly tagField: string
  readonly fns: ReadonlyMap<string, HirFunction>
  readonly visited: Set<string>
  readonly queue: { readonly state: HirVal; readonly path: readonly string[] }[]
}

const visitNextState = (ctx: BfsCtx, cur: { readonly state: HirVal; readonly path: readonly string[] }, msg: HirVal): HumanMachineCounterexample | undefined => {
  const next = runStep(ctx.updateFn, ctx.wrapsState, cur.state, msg, ctx.fns)
  if (next === undefined) return undefined
  const label = formatMsgLabel(msg, ctx.tagField)
  if (checkInvariant(ctx.invFn, next, ctx.fns) === false) return makeWitness(label, [...cur.path, label, `${formatVal(next)} (invariant violated)`])
  enqueueState(ctx, next, [...cur.path, label, formatVal(next)])
  return undefined
}

const enqueueState = (ctx: BfsCtx, state: HirVal, path: readonly string[]): void => {
  const key = formatVal(state)
  if (ctx.visited.has(key)) return
  ctx.visited.add(key)
  ctx.queue.push({ state, path })
}

const expandBfsNode = (ctx: BfsCtx, cur: { readonly state: HirVal; readonly path: readonly string[] }): HumanMachineCounterexample | undefined => {
  if (cur.path.length > 6) return undefined
  for (const msg of ctx.msgs) {
    const hit = visitNextState(ctx, cur, msg)
    if (hit !== undefined) return hit
  }
  return undefined
}

const searchBfs = (ctx: BfsCtx): HumanMachineCounterexample | undefined => {
  let explored = 0
  while (ctx.queue.length > 0 && explored < 600) {
    explored += 1
    const hit = expandBfsNode(ctx, ctx.queue.shift()!)
    if (hit !== undefined) return hit
  }
  return undefined
}

const hasMachineSignatures = (initFn: HirFunction | undefined, updateFn: HirFunction | undefined, invFn: HirFunction | undefined): initFn is HirFunction =>
  initFn !== undefined && updateFn !== undefined && invFn !== undefined && updateFn.params.length >= 2 && invFn.params.length >= 1

const resolveMachineFns = (hir: HirModule) => {
  const info = hir.machine
  if (info === undefined) return undefined
  const fns = new Map(hir.functions.map((f) => [f.name, f]))
  const initFn = fns.get(info.initName)
  const updateFn = fns.get(info.updateName)
  const invFn = fns.get(info.invariantName)
  return hasMachineSignatures(initFn, updateFn, invFn) ? { info, fns, initFn, updateFn: updateFn!, invFn: invFn! } : undefined
}

const initCounterexample = (initState: HirVal): HumanMachineCounterexample => ({
  summary: "Initial state violates the invariant.",
  trace: `Start ${formatVal(initState)} (invariant violated)`,
})

/** Find the shortest human- and agent-readable state/message trace violating a UI machine invariant. */
export const findConcreteMachineCounterexample = (hir: HirModule): HumanMachineCounterexample | undefined => {
  const resolved = resolveMachineFns(hir)
  if (resolved === undefined) return undefined
  const initState = evalExpr(resolved.initFn.body, new Map(), resolved.fns)
  if (initState === undefined) return undefined
  if (checkInvariant(resolved.invFn, initState, resolved.fns) === false) return initCounterexample(initState)
  const mType = resolveType(resolved.info.messageType, hir)
  const tagField = mType?.kind === "union" ? mType.tagField : "kind"
  return searchBfs({
    updateFn: resolved.updateFn,
    invFn: resolved.invFn,
    wrapsState: resolved.info.updateWrapsState,
    msgs: enumerateMessages(hir),
    tagField,
    fns: resolved.fns,
    visited: new Set([formatVal(initState)]),
    queue: [{ state: initState, path: [`Start ${formatVal(initState)}`] }],
  })
}

const SOLVER_NOISE_RE =
  /DafnyDt!|DafnySeq!|poly!|\bv_\d+__|\bdecr_\d+__\d+\b|\bres_\d+__\d+\b|\bstep_\d+_[ga]_\d+\b|\bsp(?:_|Sv_|K_|Filter_|Reduce_|Find_|FindIndexFrom_|FlatMap_|TryRet_|Vac_|Do_|Nc_)\w*|\bcall_arg_\w+|\b[wq]_\d+!|_module\.|\(define-fun|\(declare-|\(assert\b|\(check-sat|\(get-model|\$Is_|\$Heap|CanCall|!val!|[∀∃⇒¬∧∨⊢λ]/i

/** Strip raw Z3/Boogie internal tokens from a solver counterexample so CLI output stays legible. */
export const sanitizeSolverCounterexample = (raw: string | undefined): string | undefined => {
  if (raw === undefined) return undefined
  const kept = raw
    .split(/\r?\n/)
    .map((line) => line.trim())
    .filter((line) => line.length > 0 && line !== "Counterexample:" && line !== "(model" && line !== ")" && !SOLVER_NOISE_RE.test(line))
  return kept.length === 0 ? undefined : kept.slice(0, 6).join("; ")
}
