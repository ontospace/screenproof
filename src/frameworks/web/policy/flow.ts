import type { FunctionLikeDeclaration, Node, SourceFile } from "../../../lang/ts"
import { buildCfg, type CfgOp, type DataflowProgram } from "../../../verify/ts-dataflow"
import { VM, type Host } from "../nav/vm"
import type { Scheduler } from "../nav/schedule"
import { location, type SiteOf } from "./model"

type Owner = FunctionLikeDeclaration | SourceFile
interface Operation {
  readonly block: number
  readonly kind: CfgOp["kind"]
  readonly node: Node
}

interface Checkpoint {
  readonly function: string
  readonly source: string
  readonly block: number
  readonly operation: CfgOp["kind"]
}

const cache = new WeakMap<DataflowProgram, WeakMap<Owner, ReadonlyMap<Node, Operation[]>>>()

const operations = async (program: DataflowProgram, owner: Owner): Promise<ReadonlyMap<Node, Operation[]>> => {
  const { ts } = program
  const graphs = cache.get(program) ?? new WeakMap<Owner, ReadonlyMap<Node, Operation[]>>()
  cache.set(program, graphs)
  const previous = graphs.get(owner)
  if (previous !== undefined) return previous
  const root = ts.isSourceFile(owner)
    ? ts.factory.createFunctionExpression(undefined, undefined, undefined, undefined, [], undefined, ts.factory.createBlock(owner.statements))
    : owner
  const graph = await buildCfg(program, root)
  const indexed = new Map<Node, Operation[]>()
  const index = (block: number, ops: readonly CfgOp[]): void => {
    for (const operation of ops) {
      const entries = indexed.get(operation.node) ?? []
      entries.push({ block, kind: operation.kind, node: operation.node })
      indexed.set(operation.node, entries)
      if (operation.kind === "concurrent") for (const child of operation.branches) index(block, child)
    }
  }
  for (const block of graph.blocks) index(block.id, block.ops)
  graphs.set(owner, indexed)
  return indexed
}

/** The VM executes actual branch arms and host effects. Record the reached
 * shared CFG operations alongside the browser transitions for source replay. */
export class PolicyVM extends VM {
  private readonly flow: Checkpoint[] = []
  private total = 0

  constructor(program: DataflowProgram, schedule: Scheduler, host: Host, site: SiteOf) {
    super(program, schedule, host, site, 9000)
  }

  override async step(node: Node): Promise<void> {
    await super.step(node)
    let parent: Node | undefined = node
    while (parent && !this.ts.isSourceFile(parent) && !this.ts.isFunctionLike(parent)) parent = parent.parent
    if (parent === undefined) return
    const owner = parent as Owner
    const entries = (await operations(this.program, owner)).get(node)
    if (entries === undefined) return
    for (const { block, kind } of entries) {
      // A source node can describe both CFG assumptions. The actual branch
      // outcome is recorded by the executed operations in the successor.
      if (kind === "assume") continue
      this.total += 1
      if (this.flow.length >= 96) this.flow.shift()
      this.flow.push({ function: location(this.site(owner)), source: location(this.site(node)), block, operation: kind })
    }
  }

  controlPath(): { readonly operations: readonly Checkpoint[]; readonly total: number } {
    return { operations: this.flow.slice(), total: this.total }
  }
}
