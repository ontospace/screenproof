import { flatMapAsync } from "../../lang/ts/async"
import { bindFrame, type FrameCapture as Capture } from "./frame-bindings"
import { withEmitBindings, type EmitCtx } from "./emit-scope"
import { collectExprsFromStmts } from "./lower-soundness-helpers"
import { formatIrType } from "./lower-types"
import { rank, term } from "./number-order"
import { mapOperands, visitStatements, visitDistinctExpressions } from "./reference-call-ir"
import type { IrExpr, IrStmt, IrModule, IrFunction, IrType, IrCallFrame } from "./types"

type Block = Extract<IrStmt, { kind: "block" }>
type Render = (e: IrExpr, ctx: EmitCtx) => Promise<string>
type Statements = (s: IrStmt, indent: string, ctx: EmitCtx, real: boolean, unit: boolean) => Promise<readonly string[]>
const variable = (name: string): IrExpr => ({ kind: "var", name })

// Only lexical blocks with normal exits can become methods. Reading and
// returning every changed outer binding keeps alias propagation, ghost IDs
// and definite assignment in the original inlined program.
const capture = (block: Block, frame: IrCallFrame, ctx: EmitCtx): Capture | undefined => {
  const locals = new Set<string>(),
    reads = new Map<string, IrType>(),
    writes = new Set<string>()
  let valid = true
  const use = (name: string) => {
    if (locals.has(name)) return
    const t = ctx.varTypes.get(name)
    if (t) reads.set(name, t)
    else if (!ctx.env.constTypes.has(name)) valid = false
  }
  visitStatements(block.stmts, (s) => {
    if (s.kind === "varDecl") {
      if (ctx.varTypes.has(s.name)) valid = false
      locals.add(s.name)
    } else if (s.kind === "assign") {
      if (!locals.has(s.target)) {
        if (!ctx.varTypes.has(s.target)) valid = false
        use(s.target)
        writes.add(s.target)
      }
    } else if (!["if", "assert", "block", "expr"].includes(s.kind)) valid = false
  })
  for (const name of frame.args) use(name)
  const alias = frame.mapAlias
  if (alias) for (const name of [alias.owner, alias.ownerId, alias.input, alias.inputId, alias.resultId]) use(name)
  for (const e of collectExprsFromStmts(block.stmts))
    visitDistinctExpressions(e, (part) => {
      if (part.kind === "raw" || part.kind === "old" || part.kind === "result") valid = false
      if (part.kind === "var" && ctx.varTypes.has(part.name)) use(part.name)
    })
  if (!valid || !writes.has(frame.ready) || !writes.has(frame.slot)) return undefined
  // The method contract speaks about the arguments and result. A write
  // through a separate live Map view must keep its conditional alias
  // update in this caller. A summary would havoc the view with no
  // equation relating its contents to the corresponding argument.
  for (const name of writes) if (reads.get(name)?.kind === "map" && !frame.args.includes(name)) return undefined
  return { reads, writes, locals }
}

// The contract is only a proposal. The new method verifies this exact
// block for all inputs satisfying its requires. The caller must establish
// every requires at the point after evaluating the arguments.
const contract = async (frame: IrCallFrame, fn: IrFunction, ctx: EmitCtx, c: Capture, entry: Map<string, string>, render: Render) => {
  const inputs = new Map<string, string>(),
    post = new Map<string, string>()
  const requires = new Set<string>(),
    ensures = new Set<string>()
  const hidden = new Set<string>()
  const ranked = new Set<string>()
  for (const [k, p] of fn.params.entries()) {
    const name = frame.args[k]
    if (!name) {
      hidden.add(p.name)
      continue
    }
    inputs.set(p.name, entry.get(name)!)
    if (frame.rankArguments?.includes(k)) ranked.add(p.name)
    post.set(p.name, name)
  }
  const names = new Map(inputs)
  for (const p of fn.postStateOutputs ?? []) {
    const after = p.sourceParameter && post.get(p.sourceParameter)
    if (after) names.set(p.name, after)
    else hidden.add(p.name)
  }
  const translate = async (expr: IrExpr, bindings: Map<string, string>) => {
    let valid = true
    const subst = async (node: IrExpr): Promise<IrExpr> => {
      if (node.kind === "result") return variable(frame.slot)
      if (node.kind === "old" || node.kind === "raw") valid = false
      if (node.kind === "var") {
        if (hidden.has(node.name)) valid = false
        const name = bindings.get(node.name)
        if (name) return ranked.has(node.name) ? rank(term(variable(name), "integer")) : variable(name)
      }
      return await mapOperands(node, subst)
    }
    const claim = await subst(expr)
    return valid ? await render(claim, ctx) : undefined
  }
  requires.add(`!${entry.get(frame.ready)}`)
  ensures.add(frame.ready)
  // If two views of the original Map agree before the helper, check their
  // agreement after it. Both the result identity and payload are obligations.
  const alias = frame.mapAlias
  if (alias) {
    const { owner, ownerId, input, inputId, resultId, position, field } = alias
    ensures.add(`${resultId}.${position} == ${entry.get(inputId)}.${position}`)
    ensures.add(`${frame.slot}.${field} == ${input}.${field}`)
    const same = `${entry.get(ownerId)}.${position} == ${entry.get(inputId)}.${position}`
    const prior = `${entry.get(owner)}.${field} == ${entry.get(input)}.${field}`
    ensures.add(`${same} && ${prior} ==> ${owner}.${field} == ${input}.${field}`)
  }
  for (const clause of fn.requires) {
    const check = await translate(clause, inputs)
    if (check) requires.add(check)
  }
  for (const clause of fn.ensures) {
    const check = await translate(clause, names)
    if (check) ensures.add(check)
  }
  const result = fn.returnType
  const decl = result.kind === "named" ? ctx.env.typeDecls.get(result.name) : undefined
  if (decl?.kind !== "record") return undefined
  const likeResult = (t: IrType) => formatIrType(t) === formatIrType(result)
  const same = fn.params.find((p) => inputs.has(p.name) && likeResult(p.type))
  if (!same) return undefined
  // Preserve unrelated fields of each captured argument. Even the frame
  // equations and the output shape are separate checked postconditions.
  const maps = decl.fields.filter((f) => f.type.kind === "map")
  for (const name of c.writes) {
    const type = c.reads.get(name)!
    if (!likeResult(type)) continue
    const before = entry.get(name)!
    if (name !== frame.slot) {
      const fields = maps.map((f) => `${f.name} := ${name}.${f.name}`)
      ensures.add(`${name} == ${before}${fields.length ? `.(${fields.join(", ")})` : ""}`)
    }
    for (const clause of fn.requires) {
      const length = clause.kind === "binop" && clause.op === "<=" && clause.left.kind === "len" && clause.right.kind === "int"
      if (!length && (clause.kind !== "quant" || !clause.elementRefinement)) continue
      let uses = false
      visitDistinctExpressions(clause, (e) => {
        if (e.kind === "var" && e.name === same.name) uses = true
      })
      if (!uses) continue
      const after = await translate(clause, new Map([[same.name, name]]))
      const prior = await translate(clause, new Map([[same.name, before]]))
      if (after && prior) ensures.add(name === frame.slot ? after : `${prior} ==> ${after}`)
    }
  }
  return [...Array.from(requires, (r) => `    requires ${r}`), ...Array.from(ensures, (e) => `    ensures ${e}`)]
}

export const extractFrames = (mod: IrModule, reserved: Set<string>, methods: Map<string, string>) => {
  let serial = 0
  const checked = new Map<string, string>()
  // Retained dependencies are verified first, without any synthetic
  // methods. Only the requested root may invoke a proposed summary.
  const roots = new Set<IrCallFrame>()
  if (mod.proofFrames)
    for (const fn of mod.functions)
      if (fn.hasContracts)
        visitStatements(fn.body, (s) => {
          if (s.kind === "block" && s.frame) roots.add(s.frame)
        })
  return async (block: Block, ctx: EmitCtx, render: Render, statements: Statements): Promise<string | undefined> => {
    const frame = block.frame
    if (!frame || ctx.inFrame || !roots.has(frame)) return undefined
    const fn = mod.proofFrames?.get(frame.callee)
    if (!fn || !fn.isMethod || fn.resultIdentity || fn.typeParams.length || !fn.expandedCalls?.some((callee) => mod.proofFrames?.get(callee)?.expandedCalls?.length))
      return undefined
    const original = capture(block, frame, ctx)
    if (!original) return undefined
    const bound = await bindFrame(frame, block.stmts, original, reserved, !!ctx.bigintArithmetic)
    const c = bound.mapped
    const fresh = (prefix: string) => {
      let name = prefix
      while (c.locals.has(name) || reserved.has(name) || ctx.varTypes.has(name)) name += "_"
      return name
    }
    const entry = new Map<string, string>()
    const vars = [...c.reads].map(([key, type]) => {
      const input = c.writes.has(key) ? fresh("spEntry_" + key) : key
      entry.set(key, input)
      return { name: input, type }
    })
    const outputsAsLocals = [...c.reads].map(([name, type]) => ({ name, type }))
    const local = { ...withEmitBindings(ctx, [...vars, ...outputsAsLocals]), inFrame: true as const, realNames: new Set(ctx.realNames) }
    const clauses = await contract(bound.frame, fn, local, c, entry, render)
    if (!clauses) return undefined
    const params = vars.map((v) => `${v.name}: ${formatIrType(v.type)}`)
    const outputs = [...c.writes].map((key) => `${key}: ${formatIrType(c.reads.get(key)!)}`)
    const body = await flatMapAsync(bound.code, async (s) => await statements(s, "    ", local, false, true))

    const initial = [...c.writes].map((key) => `    ${key} := ${entry.get(key)};`)
    const signature = [`(${params.join(", ")}) returns (${outputs.join(", ")})`, ...clauses, "  {", ...initial, ...body, "  }"].join("\n")
    let name = checked.get(signature)
    if (!name) {
      name = fresh("SpCheckedFrame" + ++serial)
      checked.set(signature, name)
      reserved.add(name)
      methods.set(name, `  method ${name}${signature}`)
    }
    if (ctx.varTypes.has(name)) return undefined
    return `${bound.lhs} := ${name}(${bound.args});`
  }
}

// The generated methods form the suffix of the program. Check every
// ordinary dependency together, then each method and its callers in the
// complete program. Only those roots can use these fresh methods.
export const frameProofParts = (
  prefix: readonly string[],
  body: readonly string[],
  roots: ReadonlyMap<string, readonly [number, number]>,
  methods?: ReadonlyMap<string, string>
) => {
  if (!methods?.size) return {}
  const frameMembers = new Set(methods.keys())
  const startMethods = body.length - methods.size
  if (!roots.size || ![...methods.values()].every((code, i) => code === body[startMethods + i])) return { frameMembers }
  const dependencies = [...prefix]
  let start = 0
  for (const [lo, hi] of roots.values()) {
    if (lo < start || hi <= lo || hi > startMethods) return { frameMembers }
    dependencies.push(...body.slice(start, lo))
    start = hi
  }
  const source = [...dependencies, ...body.slice(start, startMethods), "}", ""].join("\n")
  const first = [...roots.keys()][0]!
  const scope = first.slice(0, first.lastIndexOf(".") + 1)
  const checks = [...Array.from(frameMembers, (name) => scope + name), ...roots.keys()]
  return { frameMembers, frameDependency: { checks, source } }
}
