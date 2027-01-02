import { forEachChildAsync } from "../../../lang/ts/async"
import type { ReceiptFinding, TrustBoundaryItem } from "../../../receipt"
import { loadTypeScript, type TsNode } from "../../ast-utils"
import { createDataflowProgram } from "../../ts-dataflow"
import { missingSystemEvidence } from "./evidence"
import { verifyResourceFlow } from "./resource-explore"
import { lowerResourceFlow } from "./resource-flow"
import { checkSharedBufferAccesses } from "./resource-shared-buffer"
import type { ResourceTypestateFinding, ResourceTypestateInput, ResourceTypestateReport } from "./resource-types"

export type { ResourceTypestateFinding, ResourceTypestateFindingCode, ResourceTypestateInput, ResourceTypestateReport } from "./resource-types"

const TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Browser resource ownership and callbacks",
    reason:
      "Resource operations follow browser API contracts in a finite control-flow state space. External calls borrow handles, transfers through returned objects relinquish ownership, and effects release through their returned cleanup functions. Await rejection, mutation and detachment are modeled within each analyzed source unit.",
    mitigation: "Verify external resource contracts and worker sharing at integration boundaries.",
  },
]
const CODES = [
  "resource-leak-early-return",
  "resource-leak-throw-path",
  "resource-leak-missing-cleanup",
  "resource-leak-use-effect",
  "transferable-use-after-detach",
  "sab-wait-on-main-thread",
  "sab-non-atomic-shared-write",
] as const

export const verifyResourceTypestate = async (input: ResourceTypestateInput): Promise<ResourceTypestateReport> => {
  const fileName = input.fileName ?? "module.ts"
  const findings: ResourceTypestateFinding[] = []
  const incomplete: ReceiptFinding[] = []
  let checked = false
  const ts = await loadTypeScript()
  if (!ts || input.signal?.aborted) {
    for (const code of CODES)
      incomplete.push(missingSystemEvidence(fileName, 1, code, !ts ? "TypeScript source parser is unavailable." : "Resource graph evaluation was interrupted."))
  } else {
    const program = await createDataflowProgram(ts, [{ path: fileName, code: input.source }])
    const sf = program.getSourceFile(fileName)
    if (sf) {
      const deadline = Date.now() + (input.timeoutMs ?? 4_000)
      const stop = () =>
        input.signal?.aborted ? "Resource graph evaluation was interrupted." : Date.now() > deadline ? "Resource graph evaluation exceeded its time budget." : undefined
      const visit = async (n: TsNode): Promise<void> => {
        if ((ts.isFunctionDeclaration(n) || ts.isArrowFunction(n) || ts.isFunctionExpression(n) || ts.isMethodDeclaration(n)) && n.body) {
          const parent = n.parent
          const effect =
            ts.isCallExpression(parent) &&
            parent.arguments[0] === n &&
            ((ts.isIdentifier(parent.expression) && parent.expression.text === "useEffect") ||
              (ts.isPropertyAccessExpression(parent.expression) && parent.expression.name.text === "useEffect"))
          const graph = lowerResourceFlow(program, n)
          if (graph) checked = (await verifyResourceFlow(program, n, graph, effect, fileName, findings, incomplete, stop)) || checked
        }
        await forEachChildAsync(n, visit)
      }
      await visit(sf)
      checked = (await checkSharedBufferAccesses(program, sf, { fileName, input, findings, incomplete })) || checked
    }
  }
  return {
    ok: findings.every((f) => f.severity !== "error"),
    checked,
    proofLevel: checked ? "model-checked" : "unverified",
    findings,
    incomplete,
    receipts: [],
    trustBoundary: TRUST_BOUNDARY,
  }
}
