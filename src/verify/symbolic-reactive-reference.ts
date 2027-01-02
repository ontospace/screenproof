import { flatMapAsync } from "../lang/ts/async"
import type { TsNode } from "./ast-utils"
import type { ReactiveCheck } from "./symbolic-reactive-analysis"
import { walkReactiveAst } from "./symbolic-reactive-bindings"
import { reactiveFootprint } from "./symbolic-reactive-effects"
import type { ReactiveFunction, ReactiveProgram } from "./symbolic-reactive-program"

export interface ReferenceCheckSite {
  readonly node: TsNode
  readonly subject: string
  readonly check: ReactiveCheck
}

/** Select callback entries whose lowered read/write or heap effects can reach a ref-observed slot. */
export const referenceCheckSites = async (program: ReactiveProgram): Promise<readonly ReferenceCheckSite[]> => {
  const { ts, sf } = program.bindings
  const cellKinds = new Set([...program.cells.values()].flatMap((c) => (c.referenceRule === undefined ? [] : [c.referenceRule])))
  if (cellKinds.size === 0) return []
  const out: ReferenceCheckSite[] = []
  const add = (node: TsNode, subject: string, fn: ReactiveFunction) => {
    const access = reactiveFootprint(program, fn)
    for (const referenceRule of cellKinds) {
      const ids = [...program.cells].filter(([, cell]) => cell.referenceRule === referenceRule).map(([id]) => id)
      if (!ids.some((id) => access.writes.has(id) || (access.heapMutation && access.reads.has(id)))) continue
      out.push({ node, subject, check: { kind: "reference-update", program, fn, referenceRule } })
    }
  }
  if (program.bindings.framework === "svelte") {
    const top = sf.statements.filter((n) => ts.isExpressionStatement(n) && !program.callbacks.some((s) => s.node === n.expression))
    add(sf, "<script>", { params: [], body: await flatMapAsync(top, program.lower.statement) })
    for (const site of program.callbacks) if (site.kind === "effect") add(site.node, site.nodeName, site.fn)
  }
  await walkReactiveAst(ts, sf, async (n) => {
    if (!(ts.isMethodDeclaration(n) || ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n)) || !n.body) return
    if (program.bindings.framework === "angular" && !ts.isMethodDeclaration(n)) return
    if (program.callbacks.some((site) => site.node.arguments.some((arg) => arg === n))) return
    const parent = n.parent
    if (program.bindings.framework === "svelte" && !ts.isFunctionDeclaration(n) && !ts.isVariableDeclaration(parent)) return
    const name = n.name?.getText(sf) ?? (ts.isVariableDeclaration(parent) ? parent.name.getText(sf) : "callback")
    add(n, name, await program.lower.lowerFunction(n))
  })
  return out
}
