// Detect unbounded async-effect retry cycles where a catch block restores an
// in-flight guard and publishes a fresh state object that retriggers the same
// useEffect via its dependency array without recording progress.
// Every state field, entry guard, frame condition, and pre-/catch-update is
// lowered directly into Z3 QF_LIA — no AST-computed verdict booleans are passed.
import { forEachChildAsync } from "../../../lang/ts/async"
import type { ArrowFunction, Block, CallExpression, Expression, FunctionDeclaration, FunctionExpression, Node, Statement, Symbol as TsSymbol, TryStatement } from "../../../lang/ts"
import { unwrapExpr } from "../../ast-utils"
import type { DataflowProgram } from "../../ts-dataflow"
import { runZ3Smt2 } from "../../smt"
import { DeepEvidence, ruleId } from "./evidence"
import type { ReactTreeDeepOptions } from "./index"
import type { SourceTree } from "./runtime"

const CODE = "react-tree-ping-pong-divergence"

type FnLike = ArrowFunction | FunctionExpression | FunctionDeclaration

interface StatePair {
  readonly stateSym: TsSymbol
  readonly stateName: string
  readonly setterSym: TsSymbol
  readonly setterName: string
}

interface GuardFact {
  readonly field: string
  readonly kind: "not-has" | "not-flag" | "lt-bound"
  readonly bound?: number
}

type FieldUpdate = { readonly kind: "set-const"; readonly value: number } | { readonly kind: "inc"; readonly delta: number }

interface UpdaterEffect {
  readonly call: CallExpression
  readonly updates: ReadonlyMap<string, FieldUpdate>
  readonly freshIdentity: boolean
}

const isReactHookCall = async (p: DataflowProgram, expr: Expression, names: ReadonlySet<string>): Promise<boolean> => {
  const { ts } = p
  const e = unwrapExpr(ts, expr)
  if (!ts.isCallExpression(e)) return false
  const callee = unwrapExpr(ts, e.expression)
  const name = ts.isIdentifier(callee) ? callee.text : ts.isPropertyAccessExpression(callee) ? callee.name.text : undefined
  if (!name || !names.has(name)) return false
  const sym = await p.symbolOf(ts.isPropertyAccessExpression(callee) ? callee.expression : callee)
  const decl = sym?.declarations?.[0]
  if (!decl) return false
  let cur: Node | undefined = decl
  while (cur && !ts.isImportDeclaration(cur)) cur = cur.parent
  return Boolean(cur && ts.isImportDeclaration(cur) && ts.isStringLiteralLike(cur.moduleSpecifier) && cur.moduleSpecifier.text === "react")
}

const collectStatePairs = async (p: DataflowProgram, root: Node): Promise<StatePair[]> => {
  const { ts } = p
  const out: StatePair[] = []
  const visit = async (n: Node): Promise<void> => {
    if (ts.isTypeNode(n)) return
    if (
      ts.isVariableDeclaration(n) &&
      n.initializer &&
      ts.isArrayBindingPattern(n.name) &&
      n.name.elements.length >= 2 &&
      (await isReactHookCall(p, n.initializer, new Set(["useState"])))
    ) {
      const [first, second] = n.name.elements
      if (first && second && ts.isBindingElement(first) && ts.isBindingElement(second) && ts.isIdentifier(first.name) && ts.isIdentifier(second.name)) {
        const stateSym = await p.symbolOf(first.name)
        const setterSym = await p.symbolOf(second.name)
        if (stateSym && setterSym) out.push({ stateSym, stateName: first.name.text, setterSym, setterName: second.name.text })
      }
    }
    await forEachChildAsync(n, visit)
  }
  await visit(root)
  return out
}

const resolveLocalFn = async (p: DataflowProgram, expr: Expression): Promise<FnLike | undefined> => {
  const { ts } = p
  const e = unwrapExpr(ts, expr)
  if (ts.isArrowFunction(e) || ts.isFunctionExpression(e)) return e
  if (!ts.isIdentifier(e)) return undefined
  const sym = await p.symbolOf(e)
  const decl = sym?.valueDeclaration ?? sym?.declarations?.[0]
  if (!decl) return undefined
  if (ts.isFunctionDeclaration(decl)) return decl
  if (ts.isVariableDeclaration(decl) && decl.initializer) {
    const init = unwrapExpr(ts, decl.initializer)
    if (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) return init
  }
  return undefined
}

const collectDepFields = async (p: DataflowProgram, depsNode: Expression, pair: StatePair): Promise<Set<string>> => {
  const { ts } = p
  const fields = new Set<string>()
  const deps = unwrapExpr(ts, depsNode)
  if (!ts.isArrayLiteralExpression(deps)) return fields
  for (const el of deps.elements) {
    const e = unwrapExpr(ts, el)
    if (ts.isIdentifier(e) && (await p.symbolOf(e)) === pair.stateSym) fields.add("*")
    else if (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression) && (await p.symbolOf(e.expression)) === pair.stateSym) fields.add(e.name.text)
  }
  return fields
}

const isStateFieldAccess = async (p: DataflowProgram, expr: Expression, stateSym: TsSymbol): Promise<string | undefined> => {
  const { ts } = p
  const e = unwrapExpr(ts, expr)
  if (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression) && (await p.symbolOf(e.expression)) === stateSym) return e.name.text
  return undefined
}

const readNumericLiteral = (ts: typeof import("../../../lang/ts"), raw: Expression): number | undefined => {
  const e = unwrapExpr(ts, raw)
  if (ts.isNumericLiteral(e)) {
    const n = Number(e.text)
    return Number.isSafeInteger(n) ? n : undefined
  }
  return undefined
}

const extractGuardsFromTest = async (p: DataflowProgram, raw: Expression, stateSym: TsSymbol, out: GuardFact[]): Promise<void> => {
  const { ts } = p
  const e = unwrapExpr(ts, raw)
  if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
    await extractGuardsFromTest(p, e.left, stateSym, out)
    await extractGuardsFromTest(p, e.right, stateSym, out)
    return
  }
  if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) {
    const op = unwrapExpr(ts, e.operand)
    if (ts.isCallExpression(op) && ts.isPropertyAccessExpression(op.expression) && op.expression.name.text === "has") {
      const field = await isStateFieldAccess(p, op.expression.expression, stateSym)
      if (field !== undefined) out.push({ field, kind: "not-has" })
      return
    }
    const flag = await isStateFieldAccess(p, op, stateSym)
    if (flag !== undefined) out.push({ field: flag, kind: "not-flag" })
    return
  }
  if (ts.isBinaryExpression(e) && [ts.SyntaxKind.LessThanToken, ts.SyntaxKind.LessThanEqualsToken].includes(e.operatorToken.kind)) {
    const field = await isStateFieldAccess(p, e.left, stateSym)
    const rhs = readNumericLiteral(ts, e.right)
    if (field !== undefined && rhs !== undefined) {
      out.push({ field, kind: "lt-bound", bound: e.operatorToken.kind === ts.SyntaxKind.LessThanToken ? rhs : rhs + 1 })
    }
  }
}

// Extract ONLY controlling entry guards: `.filter(...)` predicates feeding the
// async work and top-level `if` guards that control reachability. Never scan
// arbitrary non-controlling expressions such as `console.log(!state.x.has(id))`.
const collectControllingEntryGuards = async (p: DataflowProgram, root: Node, stateSym: TsSymbol): Promise<GuardFact[]> => {
  const { ts } = p
  const guards: GuardFact[] = []
  const visit = async (n: Node): Promise<void> => {
    if (ts.isTypeNode(n)) return
    if (ts.isIfStatement(n)) {
      await extractGuardsFromTest(p, n.expression, stateSym, guards)
    } else if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "filter" && n.arguments.length >= 1) {
      const cb = await resolveLocalFn(p, n.arguments[0]!)
      if (cb?.body) {
        if (!ts.isBlock(cb.body)) await extractGuardsFromTest(p, cb.body, stateSym, guards)
        else {
          for (const st of cb.body.statements) {
            if (ts.isReturnStatement(st) && st.expression) await extractGuardsFromTest(p, st.expression, stateSym, guards)
          }
        }
      }
    }
    await forEachChildAsync(n, visit)
  }
  await visit(root)
  return guards
}

const analyzeUpdaterCall = async (p: DataflowProgram, call: CallExpression): Promise<UpdaterEffect> => {
  const { ts } = p
  const updates = new Map<string, FieldUpdate>()
  let freshIdentity = false
  const arg = call.arguments[0] && unwrapExpr(ts, call.arguments[0])
  if (!arg || (!ts.isArrowFunction(arg) && !ts.isFunctionExpression(arg)) || !arg.body) return { call, updates, freshIdentity }
  const paramSym = arg.parameters[0]?.name && ts.isIdentifier(arg.parameters[0].name) ? await p.symbolOf(arg.parameters[0].name) : undefined
  const clonedFrom = new Map<TsSymbol, string>()
  const cloneOps = new Map<TsSymbol, "add" | "delete">()
  const scanClones = async (n: Node): Promise<void> => {
    if (ts.isTypeNode(n)) return
    if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer && paramSym) {
      const init = unwrapExpr(ts, n.initializer)
      if (ts.isNewExpression(init) && init.arguments?.length === 1) {
        const srcField = await isStateFieldAccess(p, init.arguments[0]!, paramSym)
        const cloneSym = await p.symbolOf(n.name)
        if (srcField !== undefined && cloneSym) clonedFrom.set(cloneSym, srcField)
      }
    }
    if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ts.isIdentifier(n.expression.expression)) {
      const recvSym = await p.symbolOf(n.expression.expression)
      if (recvSym && clonedFrom.has(recvSym)) {
        const method = n.expression.name.text
        if (method === "delete") cloneOps.set(recvSym, "delete")
        else if (method === "add" || method === "set") cloneOps.set(recvSym, "add")
      }
    }
    await forEachChildAsync(n, scanClones)
  }
  if (ts.isBlock(arg.body)) await scanClones(arg.body)

  const recordReturnObject = async (ret: Expression): Promise<void> => {
    const obj = unwrapExpr(ts, ret)
    if (ts.isArrayLiteralExpression(obj) || ts.isNewExpression(obj)) {
      freshIdentity = true
      return
    }
    if (!ts.isObjectLiteralExpression(obj)) return
    freshIdentity = true
    for (const prop of obj.properties) {
      if (ts.isShorthandPropertyAssignment(prop)) {
        const key = prop.name.text
        const valSym = await p.symbolOf(prop.name)
        if (valSym && clonedFrom.get(valSym) === key) {
          const op = cloneOps.get(valSym)
          if (op === "delete") updates.set(key, { kind: "set-const", value: 0 })
          else if (op === "add") updates.set(key, { kind: "set-const", value: 1 })
        }
        continue
      }
      if (!ts.isPropertyAssignment(prop) || !ts.isIdentifier(prop.name)) continue
      const key = prop.name.text
      const val = unwrapExpr(ts, prop.initializer)
      // A mutated clone ONLY updates the state field when actually assigned back to that same field.
      if (ts.isIdentifier(val)) {
        const valSym = await p.symbolOf(val)
        if (valSym && clonedFrom.get(valSym) === key) {
          const op = cloneOps.get(valSym)
          if (op === "delete") updates.set(key, { kind: "set-const", value: 0 })
          else if (op === "add") updates.set(key, { kind: "set-const", value: 1 })
        }
      } else if (val.kind === ts.SyntaxKind.TrueKeyword) {
        updates.set(key, { kind: "set-const", value: 1 })
      } else if (val.kind === ts.SyntaxKind.FalseKeyword) {
        updates.set(key, { kind: "set-const", value: 0 })
      } else if (ts.isBinaryExpression(val) && paramSym && (val.operatorToken.kind === ts.SyntaxKind.PlusToken || val.operatorToken.kind === ts.SyntaxKind.MinusToken)) {
        const leftField = await isStateFieldAccess(p, val.left, paramSym)
        const delta = readNumericLiteral(ts, val.right)
        if (leftField === key && delta !== undefined) updates.set(key, { kind: "inc", delta: val.operatorToken.kind === ts.SyntaxKind.PlusToken ? delta : -delta })
      } else {
        const num = readNumericLiteral(ts, val)
        if (num !== undefined) updates.set(key, { kind: "set-const", value: num })
      }
    }
  }
  if (!ts.isBlock(arg.body)) await recordReturnObject(arg.body)
  else {
    const walkRet = async (n: Node): Promise<void> => {
      if (ts.isReturnStatement(n) && n.expression) await recordReturnObject(n.expression)
      await forEachChildAsync(n, walkRet)
    }
    await walkRet(arg.body)
  }
  return { call, updates, freshIdentity }
}

const stmtMayExit = (ts: typeof import("../../../lang/ts"), st: Statement): boolean => {
  if (ts.isReturnStatement(st) || ts.isThrowStatement(st)) return true
  if (ts.isBlock(st)) return st.statements.some((inner) => stmtMayExit(ts, inner))
  if (ts.isIfStatement(st)) return stmtMayExit(ts, st.thenStatement) || (st.elseStatement !== undefined && stmtMayExit(ts, st.elseStatement))
  return false
}

// Return true ONLY if an `if` actually guards `target` (either encloses it
// or precedes it with a conditional return/throw). `if (debug) console.log(e)`
// before `setState(...)` returns false!
const isGuardedInCatch = (ts: typeof import("../../../lang/ts"), catchBlock: Block, target: Node): boolean => {
  for (let cur: Node | undefined = target.parent; cur && cur !== catchBlock; cur = cur.parent) {
    if (ts.isIfStatement(cur)) return true
  }
  const targetStart = target.pos
  for (const st of catchBlock.statements) {
    if (st.pos >= targetStart) break
    if (ts.isIfStatement(st) && stmtMayExit(ts, st)) return true
  }
  return false
}

const hasAwait = (p: DataflowProgram, root: Node): boolean => {
  const { ts } = p
  let found = false
  const visit = (n: Node): void => {
    if (found || ts.isTypeNode(n)) return
    if (ts.isAwaitExpression(n)) {
      found = true
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return found
}

const guardAssert = (g: GuardFact, step: number): string => {
  const v = `f_${g.field}_${step}`
  if (g.kind === "not-has" || g.kind === "not-flag") return `(= ${v} 0)`
  return `(< ${v} ${g.bound ?? 1})`
}

const updateAssert = (field: string, upd: FieldUpdate | undefined, fromStep: number, toStep: number): string => {
  const prev = `f_${field}_${fromStep}`
  const next = `f_${field}_${toStep}`
  if (!upd) return `(= ${next} ${prev})`
  if (upd.kind === "set-const") return `(= ${next} ${upd.value})`
  return `(= ${next} (+ ${prev} ${upd.delta}))`
}

// Lower the ACTUAL extracted state fields, entry guards, pre-await updates,
// catch updates, frame conditions, and re-entry predicate into Z3 QF_LIA.
const solveRetryTransition = async (
  opts: ReactTreeDeepOptions,
  compName: string,
  guards: readonly GuardFact[],
  preUpdates: ReadonlyMap<string, FieldUpdate>,
  preFresh: boolean,
  catchUpdates: ReadonlyMap<string, FieldUpdate>,
  catchFresh: boolean
): Promise<{ status: "sat" | "unsat" | "inconclusive"; receipt?: import("../../../receipt").EngineReceipt }> => {
  const fields = [...new Set([...guards.map((g) => g.field), ...preUpdates.keys(), ...catchUpdates.keys()])]
  if (fields.length === 0) return { status: "inconclusive" }
  const lines: string[] = [`; Lowered async effect retry transition for ${compName}`, "(set-logic QF_LIA)"]
  for (const field of fields) for (const s of [0, 1, 2]) lines.push(`(declare-const f_${field}_${s} Int)`)
  for (const s of [0, 1, 2]) lines.push(`(declare-const ver_${s} Int)`)
  lines.push("(assert (= ver_0 0))")
  for (const g of guards) lines.push(`(assert ${guardAssert(g, 0)})`)
  for (const field of fields) lines.push(`(assert ${updateAssert(field, preUpdates.get(field), 0, 1)})`)
  lines.push(`(assert (= ver_1 ${preFresh ? "(+ ver_0 1)" : "ver_0"}))`)
  for (const field of fields) lines.push(`(assert ${updateAssert(field, catchUpdates.get(field), 1, 2)})`)
  lines.push(`(assert (= ver_2 ${catchFresh ? "(+ ver_1 1)" : "ver_1"}))`)
  for (const g of guards) lines.push(`(assert ${guardAssert(g, 2)})`)
  lines.push("(assert (> ver_2 ver_0))", "(check-sat)")
  const res = await runZ3Smt2(lines.join("\n"), {
    logic: "QF_LIA",
    ruleId: ruleId(CODE),
    ...(opts.z3Path === undefined ? {} : { z3Path: opts.z3Path }),
    ...(opts.timeoutMs === undefined ? {} : { timeoutMs: opts.timeoutMs }),
    ...(opts.cache === undefined ? {} : { cache: opts.cache }),
    ...(opts.signal === undefined ? {} : { signal: opts.signal }),
  })
  if (res.status === "sat" || res.status === "unsat") return { status: res.status, ...(res.receipt ? { receipt: res.receipt } : {}) }
  return { status: "inconclusive" }
}

const checkEffectCall = async (
  p: DataflowProgram,
  compName: string,
  effectCall: CallExpression,
  pairs: readonly StatePair[],
  evidence: DeepEvidence,
  opts: ReactTreeDeepOptions
) => {
  const { ts } = p
  const [rawCb, rawDeps] = effectCall.arguments
  if (!rawCb || !rawDeps) return
  const cb = await resolveLocalFn(p, rawCb)
  if (!cb?.body) return
  const watched = new Map<StatePair, Set<string>>()
  for (const pair of pairs) {
    const fields = await collectDepFields(p, rawDeps, pair)
    if (fields.size > 0) watched.set(pair, fields)
  }
  if (watched.size === 0) return

  const visited = new Set<Node>()
  const inspectBody = async (fn: FnLike): Promise<void> => {
    if (!fn.body || visited.has(fn)) return
    visited.add(fn)
    const tries: TryStatement[] = []
    const walk = (n: Node): void => {
      if (ts.isTypeNode(n)) return
      if (ts.isTryStatement(n) && n.catchClause && hasAwait(p, n.tryBlock)) tries.push(n)
      ts.forEachChild(n, walk)
    }
    walk(fn.body)
    for (const tryStmt of tries) {
      const catchBlock = tryStmt.catchClause!.block
      const catchCalls: CallExpression[] = []
      const walkCatch = (n: Node): void => {
        if (ts.isTypeNode(n)) return
        if (ts.isCallExpression(n)) catchCalls.push(n)
        ts.forEachChild(n, walkCatch)
      }
      walkCatch(catchBlock)
      for (const c of catchCalls) {
        const sym = await p.symbolOf(unwrapExpr(ts, c.expression))
        const entry = [...watched.entries()].find(([pair]) => pair.setterSym === sym)
        if (!entry) continue
        const [pair, depFields] = entry
        const catchEffect = await analyzeUpdaterCall(p, c)
        if (!catchEffect.freshIdentity || catchEffect.updates.size === 0) continue
        const guards = await collectControllingEntryGuards(p, fn.body, pair.stateSym)
        const restored = [...catchEffect.updates].find(
          ([field, upd]) =>
            upd.kind === "set-const" && upd.value === 0 && (depFields.has("*") || depFields.has(field)) && guards.some((g) => g.field === field && g.kind === "not-has")
        )?.[0]
        if (!restored) continue
        if (isGuardedInCatch(ts, catchBlock, c)) {
          // An unmodeled `if` actually guards the catch setState (e.g., `if (err.status === 404) return`).
          // Never claim smt-proved safe or falsely refute without modeling the exception predicate.
          evidence.incomplete(CODE, c, compName, `Catch-block update to "${pair.stateName}.${restored}" is guarded by an unmodeled condition.`)
          continue
        }
        // Extract actual pre-await updater(s) on the same setter in `fn.body` outside `tryStmt.catchClause`.
        const preUpdates = new Map<string, FieldUpdate>()
        let preFresh = false
        const preCalls: CallExpression[] = []
        const walkPre = (n: Node): void => {
          if (ts.isTypeNode(n) || n === tryStmt.catchClause) return
          if (ts.isCallExpression(n) && n.pos < tryStmt.pos) preCalls.push(n)
          ts.forEachChild(n, walkPre)
        }
        walkPre(fn.body)
        for (const pc of preCalls) {
          if ((await p.symbolOf(unwrapExpr(ts, pc.expression))) !== pair.setterSym) continue
          const eff = await analyzeUpdaterCall(p, pc)
          if (eff.freshIdentity) preFresh = true
          for (const [k, v] of eff.updates) preUpdates.set(k, v)
        }
        const relevantGuards = guards.filter((g) => depFields.has("*") || depFields.has(g.field) || preUpdates.has(g.field) || catchEffect.updates.has(g.field))
        const proved = await solveRetryTransition(opts, compName, relevantGuards, preUpdates, preFresh, catchEffect.updates, catchEffect.freshIdentity)
        if (proved.receipt && !evidence.receipts.includes(proved.receipt)) evidence.receipts.push(proved.receipt)
        if (proved.status === "sat") {
          evidence.violation(CODE, effectCall, compName, "smt-proved", {
            location: c,
            message: `Catch block restores "${pair.stateName}.${restored}" and returns a fresh state object without blocking re-entry, retriggering the same effect.`,
            counterexample: `Guard !${pair.stateName}.${restored}.has(id) holds -> pre-await update -> await rejects -> catch resets ${restored} and returns fresh ${pair.stateName} object -> effect reruns.`,
            witness: [
              `Effect enters because !${pair.stateName}.${restored}.has(id)`,
              `Marks id in ${pair.stateName}.${restored} and awaits request`,
              `Request rejects; catch resets ${pair.stateName}.${restored} and returns a new object`,
              `Z3 QF_LIA proved step-2 re-satisfies every controlling entry guard with a fresh dependency identity`,
            ],
          })
        } else if (proved.status === "unsat") {
          evidence.safe(
            CODE,
            effectCall,
            compName,
            "smt-proved",
            `Z3 QF_LIA proved the lowered catch transition falsifies at least one controlling entry guard on "${pair.stateName}".`,
            "ping-pong-termination"
          )
        }
      }
    }
    for (const stmt of ts.isBlock(fn.body) ? fn.body.statements : []) {
      if (ts.isVariableStatement(stmt)) {
        for (const d of stmt.declarationList.declarations) {
          if (d.initializer) {
            const inner = await resolveLocalFn(p, d.initializer)
            if (inner) await inspectBody(inner)
          }
        }
      } else if (ts.isFunctionDeclaration(stmt)) await inspectBody(stmt)
    }
  }
  await inspectBody(cb)
}

export const checkAsyncRetryCycles = async (source: SourceTree, evidence: DeepEvidence, opts: ReactTreeDeepOptions): Promise<void> => {
  const { ts } = source.program
  for (const root of source.roots) {
    const fn = root.rt.component.fn
    const pairs = await collectStatePairs(source.program, fn)
    if (pairs.length === 0) continue
    const effects: CallExpression[] = []
    const visit = async (n: Node): Promise<void> => {
      if (ts.isTypeNode(n)) return
      if (ts.isCallExpression(n) && (await isReactHookCall(source.program, n, new Set(["useEffect", "useLayoutEffect"])))) effects.push(n)
      await forEachChildAsync(n, visit)
    }
    await visit(fn)
    for (const effectCall of effects) await checkEffectCall(source.program, root.rt.component.name, effectCall, pairs, evidence, opts)
  }
}
