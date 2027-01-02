// A second, explicitly conditional query at a public function's entry.
// It cannot establish module initialization, suppress a thrown startup or
// certify a path in the ordinary module store. Start again with a fresh
// environment; re-execute each needed declaration instead of reading any
// effects, heap or values from the abandoned startup prefix.
import { SYNTHETIC_LIB_PATH } from "../ts-dataflow/lib-source"
import { compatibleStartup, type Retention } from "./float-retained-store"
import { createHash } from "node:crypto"
import type { Declaration, Statement } from "../../lang/ts"
import { forEachChildAsync } from "../../lang/ts/async"
import { unwrapExpr, type TsNode, type TsSourceFile } from "../ast-utils"
import { cloneFlow, type FloatModel, type FlowState, type Fn } from "./float-model"
import { runStatement, type StatementHost } from "./float-stmt"

const declaration = (m: FloatModel, node: Declaration): Statement | undefined => {
  const t = m.ts
  if (t.isFunctionDeclaration(node) || t.isClassDeclaration(node) || t.isEnumDeclaration(node)) return node
  const d = t.isVariableDeclaration(node) ? node : t.isArrowFunction(node) || t.isFunctionExpression(node) ? node.parent : undefined
  if (!d || !t.isVariableDeclaration(d) || !t.isVariableDeclarationList(d.parent) || !t.isVariableStatement(d.parent.parent)) return
  return d.parent.parent
}

// This is a demand analysis, not evidence. Any missed value remains an
// unresolved binding when the body tries to read it.
const demand = async (m: FloatModel, fn: Fn, files: readonly TsSourceFile[]) => {
  const { ts, prog } = m
  const graph = new Set(files)
  const live = new Set<Statement>()
  const add = (decl: Declaration | undefined) => {
    const stmt = decl && declaration(m, decl)
    if (stmt && ts.isSourceFile(stmt.parent) && graph.has(stmt.parent)) live.add(stmt)
  }
  const visit = async (x: TsNode): Promise<void> => {
    if (ts.isTypeNode(x) || m.opts.signal?.aborted) return
    if (ts.isIdentifier(x)) {
      if (ts.isPropertyAccessExpression(x.parent) && x.parent.name === x) return
      const symbol = ts.isShorthandPropertyAssignment(x.parent) ? await prog.checker.getShorthandAssignmentValueSymbol(x.parent) : await prog.symbolOf(x)
      add(symbol?.valueDeclaration)
      return
    }
    await forEachChildAsync(x, visit)
  }
  add(fn)
  for (const stmt of live) await visit(stmt)
  return live
}

export const retainedEntry = async (
  host: StatementHost,
  files: readonly TsSourceFile[],
  fn: Fn,
  initial: FlowState,
  { reason, prior }: Retention
): Promise<FlowState | undefined> => {
  const m = host.model
  const { ts } = m
  if (m.hasCommonJs || !m.replayingInput || !files.every((sf) => ts.isExternalModule(sf))) return
  const active = await demand(m, fn, files)
  const globals = new Set([...prior.cells.keys()].filter((key) => key.startsWith(SYNTHETIC_LIB_PATH + ":")))
  let state: FlowState = { ...initial, startupProjection: globals }
  const digest = createHash("sha256")
  let count = 0
  for (const file of files) {
    if (m.opts.signal?.aborted) return
    digest.update(JSON.stringify([file.fileName, file.text]))
    m.steps = m.loopCount = 0
    for (const stmt of file.statements) {
      if (!active.has(stmt)) continue
      if (ts.isFunctionDeclaration(stmt)) continue // already hoisted
      if (ts.isVariableStatement(stmt)) {
        if (!(stmt.declarationList.flags & ts.NodeFlags.Const)) continue
        // A standalone mutable container at module scope can have additional
        // startup writes. Its last store is not given by the constructor.
        if (stmt.declarationList.declarations.some((d) => d.initializer && ts.isNewExpression(unwrapExpr(ts, d.initializer)))) continue
      }
      const exits = await runStatement(host, stmt, cloneFlow(state))
      if (m.exhausted || exits.some((p) => p.completion === "throw" && !p.state.gaps.size && p.state.concrete)) return
      const first = exits[0]
      if (exits.length !== 1 || !first || first.completion !== "next" || !first.state.concrete || first.state.gaps.size || first.state.effects || first.state.unresolvedImports)
        continue
      state = first.state
      count++
      digest.update(JSON.stringify([stmt.pos, stmt.end]))
    }
  }
  if (!compatibleStartup(prior, state)) return
  state.notes.push(
    "This result assumes that all " +
      files.length +
      " runtime modules initialize successfully and retain the hoisted functions and " +
      count +
      " evaluated declarations, including their objects and captures, as initialized. Binding digest " +
      digest.digest("hex") +
      ". Ordinary module initialization remains incomplete (" +
      reason +
      ")."
  )
  return state
}
