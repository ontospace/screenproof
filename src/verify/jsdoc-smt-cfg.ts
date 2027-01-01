// Cleanup CFG lowering, Dafny method emission, symbolic evaluation, and counterexample formatting for JSDoc contracts.
import { lineOf, unwrapExpr, type TsModule, type TsNode, type TsStatement } from "./ast-utils"

type Expr = import("typescript").Expression
type CallExpr = import("typescript").CallExpression

export interface CleanupObligation {
  readonly fileName: string
  readonly line: number
  readonly fnName: string
  readonly handleName?: string
  readonly kind: "discarded" | "direct-safe" | "using-safe" | "cfg"
  readonly scope?: TsNode
  readonly startAfterNode?: TsNode
  readonly registrars: ReadonlySet<string>
  readonly effectHooks: ReadonlySet<string>
}

type CNode =
  | { readonly kind: "dispose" }
  | { readonly kind: "exit"; readonly line: number; readonly label: string }
  | { readonly kind: "if"; readonly bVar: string; readonly cond: string; readonly line: number; readonly thenB: readonly CNode[]; readonly elseB: readonly CNode[] }
  | {
      readonly kind: "try"
      readonly excVar: string
      readonly line: number
      readonly tryB: readonly CNode[]
      readonly catchB: readonly CNode[]
      readonly finallyB: readonly CNode[]
    }

interface CleanupBranch {
  readonly varName: string
  readonly cond: string
  readonly line: number
}
export interface CleanupCfg {
  readonly nodes: readonly CNode[]
  readonly branches: readonly CleanupBranch[]
}

const MAX_CFG_BRANCHES = 10

const getCallee = (ts: TsModule, expr: Expr): string | undefined => {
  const u = unwrapExpr(ts, expr)
  if (ts.isIdentifier(u)) return u.text
  if (ts.isPropertyAccessExpression(u)) {
    const base = getCallee(ts, u.expression)
    return base !== undefined ? `${base}.${u.name.text}` : undefined
  }
  return undefined
}

const subtreeDisposes = (ts: TsModule, root: TsNode, handle: string, registrars: ReadonlySet<string>, effectHooks: ReadonlySet<string>, inEffect: boolean): boolean => {
  let hit = false
  const checkCall = (call: CallExpr): boolean => {
    const callee = getCallee(ts, call.expression)
    if (callee === handle) return true
    if (callee !== undefined && (registrars.has(callee) || callee.endsWith(".onDestroy"))) {
      return call.arguments.some((a) => {
        const u = unwrapExpr(ts, a)
        if (ts.isIdentifier(u) && u.text === handle) return true
        return (ts.isArrowFunction(u) || ts.isFunctionExpression(u)) && subtreeDisposes(ts, u.body, handle, registrars, effectHooks, false)
      })
    }
    if (callee !== undefined && effectHooks.has(callee)) {
      const cb = call.arguments[0]
      return cb !== undefined && (ts.isArrowFunction(cb) || ts.isFunctionExpression(cb)) && subtreeDisposes(ts, cb.body, handle, registrars, effectHooks, true)
    }
    return false
  }
  const visit = (n: TsNode): void => {
    if (hit) return
    if (ts.isCallExpression(n) && checkCall(n)) {
      hit = true
      return
    }
    if (inEffect && ts.isReturnStatement(n) && n.expression !== undefined) {
      const u = unwrapExpr(ts, n.expression)
      if (ts.isIdentifier(u) && u.text === handle) {
        hit = true
        return
      }
    }
    ts.forEachChild(n, visit)
  }
  visit(root)
  return hit
}

export const lowerCleanupCfg = (ts: TsModule, ob: CleanupObligation): CleanupCfg => {
  const sf = ob.scope?.getSourceFile()
  if (ob.scope === undefined || sf === undefined || ob.handleName === undefined) return { nodes: [], branches: [] }
  const handle = ob.handleName
  const branches: CleanupBranch[] = []
  const alloc = (cond: string, line: number): string => {
    const varName = `b${branches.length}`
    branches.push({ varName, cond, line })
    return varName
  }
  const flatCond = (n: TsNode): string => n.getText(sf).replace(/\s+/g, " ").trim().slice(0, 48)
  const lowerStmt = (s: TsStatement): CNode[] => {
    if (ts.isBlock(s)) return s.statements.flatMap(lowerStmt)
    if (ts.isIfStatement(s)) {
      const bVar = alloc(flatCond(s.expression), lineOf(sf, s.expression))
      return [
        {
          kind: "if",
          bVar,
          cond: flatCond(s.expression),
          line: lineOf(sf, s.expression),
          thenB: lowerStmt(s.thenStatement),
          elseB: s.elseStatement !== undefined ? lowerStmt(s.elseStatement) : [],
        },
      ]
    }
    if (ts.isSwitchStatement(s)) {
      const def = s.caseBlock.clauses.find((c) => ts.isDefaultClause(c))
      let acc: CNode[] = def !== undefined ? def.statements.flatMap(lowerStmt) : []
      for (const cl of [...s.caseBlock.clauses].reverse()) {
        if (ts.isDefaultClause(cl)) continue
        const label = `case ${flatCond(cl.expression)}`
        const bVar = alloc(label, lineOf(sf, cl))
        acc = [{ kind: "if", bVar, cond: label, line: lineOf(sf, cl), thenB: cl.statements.flatMap(lowerStmt), elseB: acc }]
      }
      return acc
    }
    if (ts.isTryStatement(s)) {
      const excVar = alloc("exception thrown in try", lineOf(sf, s))
      return [
        {
          kind: "try",
          excVar,
          line: lineOf(sf, s),
          tryB: s.tryBlock.statements.flatMap(lowerStmt),
          catchB: s.catchClause !== undefined ? s.catchClause.block.statements.flatMap(lowerStmt) : [],
          finallyB: s.finallyBlock !== undefined ? s.finallyBlock.statements.flatMap(lowerStmt) : [],
        },
      ]
    }
    if (ts.isReturnStatement(s)) {
      const out: CNode[] = []
      if (s.expression !== undefined && subtreeDisposes(ts, s.expression, handle, ob.registrars, ob.effectHooks, true)) out.push({ kind: "dispose" })
      out.push({ kind: "exit", line: lineOf(sf, s), label: "return" })
      return out
    }
    if (ts.isThrowStatement(s)) {
      const out: CNode[] = []
      if (subtreeDisposes(ts, s.expression, handle, ob.registrars, ob.effectHooks, false)) out.push({ kind: "dispose" })
      out.push({ kind: "exit", line: lineOf(sf, s), label: "throw" })
      return out
    }
    return subtreeDisposes(ts, s, handle, ob.registrars, ob.effectHooks, false) ? [{ kind: "dispose" }] : []
  }

  const allStmts: readonly TsStatement[] = ts.isBlock(ob.scope) ? ob.scope.statements : ts.isSourceFile(ob.scope) ? ob.scope.statements : []
  const startIdx = ob.startAfterNode !== undefined ? allStmts.findIndex((st) => ob.startAfterNode!.pos >= st.pos && ob.startAfterNode!.end <= st.end) : -1
  const tail = startIdx >= 0 ? allStmts.slice(startIdx + 1) : allStmts
  return { nodes: tail.flatMap(lowerStmt), branches: branches.slice(0, MAX_CFG_BRANCHES) }
}

const emitCleanupNodes = (nodes: readonly CNode[], indent: string, deferLeak: boolean, branchNames: ReadonlySet<string>): string[] => {
  const out: string[] = []
  for (const n of nodes) {
    if (n.kind === "dispose") {
      out.push(`${indent}if !exited { handleLive := false; }`)
    } else if (n.kind === "exit") {
      out.push(deferLeak ? `${indent}exited := true;` : `${indent}if !exited && handleLive { handleLeaked := true; }`, `${indent}exited := true;`)
    } else if (n.kind === "if" && branchNames.has(n.bVar)) {
      out.push(`${indent}if !exited {`, `${indent}  if ${n.bVar} {`, ...emitCleanupNodes(n.thenB, `${indent}    `, deferLeak, branchNames))
      if (n.elseB.length > 0) out.push(`${indent}  } else {`, ...emitCleanupNodes(n.elseB, `${indent}    `, deferLeak, branchNames))
      out.push(`${indent}  }`, `${indent}}`)
    } else if (n.kind === "try") {
      const hasFinally = n.finallyB.length > 0
      const innerDefer = deferLeak || hasFinally
      out.push(`${indent}if !exited {`)
      if (branchNames.has(n.excVar) && (n.catchB.length > 0 || hasFinally)) {
        out.push(`${indent}  if ${n.excVar} {`, ...emitCleanupNodes(n.catchB, `${indent}    `, innerDefer, branchNames))
        if (n.catchB.length === 0) out.push(`${indent}    exited := true;`)
        out.push(`${indent}  } else {`, ...emitCleanupNodes(n.tryB, `${indent}    `, innerDefer, branchNames), `${indent}  }`)
      } else {
        out.push(...emitCleanupNodes(n.tryB, `${indent}  `, innerDefer, branchNames))
      }
      if (hasFinally) {
        out.push(`${indent}  var saved_${n.excVar}: bool := exited;`, `${indent}  exited := false;`, ...emitCleanupNodes(n.finallyB, `${indent}  `, deferLeak, branchNames))
        out.push(`${indent}  exited := exited || saved_${n.excVar};`)
        if (!deferLeak) out.push(`${indent}  if exited && handleLive { handleLeaked := true; }`)
      }
      out.push(`${indent}}`)
    }
  }
  return out
}

export const emitCleanupMethod = (name: string, ob: CleanupObligation, cfg: CleanupCfg): string => {
  if (ob.kind === "discarded") {
    return [
      `  method ${name}() returns (handleLeaked: bool)`,
      `    ensures !handleLeaked`,
      `  {`,
      `    var handleLive: bool := true;`,
      `    handleLeaked := handleLive;`,
      `  }`,
    ].join("\n")
  }
  if (ob.kind === "direct-safe" || ob.kind === "using-safe") {
    return [
      `  method ${name}() returns (handleLeaked: bool)`,
      `    ensures !handleLeaked`,
      `  {`,
      `    var handleLive: bool := true;`,
      `    handleLive := false;`,
      `    handleLeaked := handleLive;`,
      `  }`,
    ].join("\n")
  }
  const branchNames = new Set(cfg.branches.map((b) => b.varName))
  const params = cfg.branches.map((b) => `${b.varName}: bool`).join(", ")
  const body = emitCleanupNodes(cfg.nodes, "    ", false, branchNames)
  return [
    `  method ${name}(${params}) returns (handleLeaked: bool)`,
    `    ensures !handleLeaked`,
    `  {`,
    `    var handleLive: bool := true;`,
    `    var exited: bool := false;`,
    `    handleLeaked := false;`,
    ...body,
    `    if !exited && handleLive { handleLeaked := true; }`,
    `  }`,
  ].join("\n")
}

export const evalCleanupCfg = (cfg: CleanupCfg): { readonly leaks: boolean; readonly witness?: string } => {
  const n = cfg.branches.length
  const total = 1 << Math.min(n, MAX_CFG_BRANCHES)
  for (let mask = 0; mask < total; mask += 1) {
    const env = new Map<string, boolean>()
    cfg.branches.forEach((b, i) => env.set(b.varName, ((mask >> i) & 1) === 1))
    let live = true
    let exited = false
    let leaked = false
    const run = (nodes: readonly CNode[], defer: boolean): void => {
      for (const node of nodes) {
        if (exited) return
        if (node.kind === "dispose") live = false
        else if (node.kind === "exit") {
          if (!defer && live) leaked = true
          exited = true
        } else if (node.kind === "if") run((env.get(node.bVar) ?? false) ? node.thenB : node.elseB, defer)
        else if (node.kind === "try") {
          const innerDefer = defer || node.finallyB.length > 0
          if (env.get(node.excVar) === true) {
            if (node.catchB.length > 0) run(node.catchB, innerDefer)
            else exited = true
          } else run(node.tryB, innerDefer)
          if (node.finallyB.length > 0) {
            const saved = exited
            exited = false
            run(node.finallyB, defer)
            exited = exited || saved
            if (!defer && exited && live) leaked = true
          }
        }
      }
    }
    run(cfg.nodes, false)
    if (!exited && live) leaked = true
    if (leaked) {
      const steps = cfg.branches.filter((b) => env.has(b.varName)).map((b) => `"${b.cond}" (line ${b.line}) is ${env.get(b.varName) ? "true" : "false"}`)
      return { leaks: true, ...(steps.length > 0 ? { witness: `When ${steps.join(" and ")}, the handle can exit without being disposed.` } : {}) }
    }
  }
  return { leaks: false }
}

export const formatCleanupCounterexample = (ob: CleanupObligation, cfg: CleanupCfg, rawCe: string | undefined): string => {
  if (ob.kind === "discarded") return `Return value of "${ob.fnName}()" is discarded, so its disposer can never be called.`
  const handle = ob.handleName ?? ob.fnName
  if (rawCe !== undefined) {
    const assigns = new Map<string, boolean>()
    for (const m of rawCe.matchAll(/\b(b\d+)\s*=\s*(true|false)\b/g)) {
      if (m[1] !== undefined) assigns.set(m[1], m[2] === "true")
    }
    const parts = cfg.branches.filter((b) => assigns.has(b.varName)).map((b) => `"${b.cond}" (line ${b.line}) is ${assigns.get(b.varName) ? "true" : "false"}`)
    if (parts.length > 0) return `When ${parts.join(" and ")}, "${handle}" is not disposed before the function exits.`
  }
  const sim = evalCleanupCfg(cfg)
  if (sim.witness !== undefined) return sim.witness
  return `Handle "${handle}" acquired from "${ob.fnName}()" can exit without being disposed.`
}
