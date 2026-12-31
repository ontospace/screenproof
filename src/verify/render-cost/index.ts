// lemmascript-exempt(io-adapter): P32 RenderCostProof emitting QF_LRA DOM cardinality bounds and static-ir-proved memoization/context fan-out checks.
import { lAdd, lConst, linearConstraint, lScale, lVar, type LinearSpec } from "../../check/layout/constraints"
import type { EngineReceipt, ProofLevel, TrustBoundaryItem } from "../../receipt"
import { lineOf, loadTypeScript, parseSourceFile } from "../ast-utils"
import { solveLinearSpec, type LinearSolverBackend } from "../linear"

type TsNode = import("typescript").Node
type TsSourceFile = import("typescript").SourceFile

export interface RenderCostBudgetSpec {
  readonly name: string
  readonly virtualized: boolean
  /** Concrete minimum item height in px (keeps bound strictly inside QF_LRA). */
  readonly minItemHeight: number
  /** Concrete maximum viewport height in px (keeps bound strictly inside QF_LRA). */
  readonly maxViewportHeight: number
  readonly maxListLength: number
  readonly maxDomNodes: number
  readonly overscan?: number
  readonly headerNodes?: number
  readonly perItemNodes?: number
  readonly solverBackend?: LinearSolverBackend
  readonly z3Path?: string
  readonly bayleafPath?: string
  readonly timeoutMs?: number
}

export type RenderCostFindingCode = "dom-cardinality-exceeds-budget" | "broken-memo-inline-prop" | "context-provider-inline-value" | "nested-unvirtualized-map"

export interface RenderCostFinding {
  readonly code: RenderCostFindingCode
  readonly severity: "error" | "warning"
  readonly line: number
  readonly message: string
  readonly level: ProofLevel
  readonly counterexample?: string
}

export interface RenderCostReport {
  readonly ok: boolean
  readonly name: string
  readonly proofLevel: ProofLevel
  readonly linearQuery?: string
  readonly findings: readonly RenderCostFinding[]
  readonly receipts: readonly EngineReceipt[]
  readonly trustBoundary: readonly TrustBoundaryItem[]
}

const DEFAULT_COST_TRUST_BOUNDARY: readonly TrustBoundaryItem[] = [
  {
    surface: "Linear QF_LRA abstraction",
    reason: "Concrete minItemHeight and maxViewportHeight collapse the visible item ratio into a constant so bounds stay strictly linear in QF_LRA.",
    mitigation: "Keep item min-heights enforced via CSS constraints or measure in the browser oracle.",
  },
]

/**
 * Emit and solve a strictly linear `QF_LRA` DOM cardinality bound for a virtualized or unvirtualized list.
 * Concrete `minItemHeight` and `maxViewportHeight` keep the ratio constant so Z3/Bayleaf stays in `QF_LRA`.
 */
export const verifyRenderCostBudget = async (spec: RenderCostBudgetSpec): Promise<RenderCostReport> => {
  const headerNodes = spec.headerNodes ?? 4
  const perItemNodes = spec.perItemNodes ?? 3
  const overscan = spec.overscan ?? 2
  const maxVisibleItems = Math.ceil(spec.maxViewportHeight / Math.max(1, spec.minItemHeight)) + 2 * overscan

  const linearSpec: LinearSpec = {
    name: `render_cost_${spec.name.replaceAll(/[^A-Za-z0-9_]/g, "_")}`,
    logic: "QF_LRA",
    variables: [
      { name: "listLen", min: 0, max: spec.maxListLength },
      { name: "renderedItems", min: 0, max: spec.virtualized ? maxVisibleItems : spec.maxListLength },
      { name: "domNodes", min: 0 },
    ],
    constraints: [
      ...(spec.virtualized
        ? [linearConstraint("virt_cap", lVar("renderedItems"), "<=", lConst(maxVisibleItems))]
        : [linearConstraint("unvirt_eq", lVar("renderedItems"), "=", lVar("listLen"))]),
      linearConstraint("dom_formula", lVar("domNodes"), "=", lAdd(lConst(headerNodes), lScale(perItemNodes, lVar("renderedItems")))),
    ],
    property: linearConstraint("dom_budget", lVar("domNodes"), "<=", lConst(spec.maxDomNodes), `DOM nodes <= ${spec.maxDomNodes}`),
  }

  const solved = await solveLinearSpec(linearSpec, {
    ruleId: `screenproof/render-cost/${spec.name}`,
    backend: spec.solverBackend ?? "auto",
    ...(spec.z3Path !== undefined ? { z3Path: spec.z3Path } : {}),
    ...(spec.bayleafPath !== undefined ? { bayleafPath: spec.bayleafPath } : {}),
    ...(spec.timeoutMs !== undefined ? { timeoutMs: spec.timeoutMs } : {}),
  })

  const findings: RenderCostFinding[] = []
  const receipts: EngineReceipt[] = []
  const worstItems = spec.virtualized ? maxVisibleItems : spec.maxListLength
  const worstNodes = headerNodes + perItemNodes * worstItems
  if (solved.status === "proved" && solved.receipt !== undefined) {
    receipts.push(solved.receipt)
  } else if (solved.status === "refuted") {
    findings.push({
      code: "dom-cardinality-exceeds-budget",
      severity: "error",
      line: 1,
      level: "smt-proved",
      message: `${spec.virtualized ? "Virtualized" : "Unvirtualized"} list "${spec.name}" can mount up to ${worstNodes} DOM nodes (budget ${spec.maxDomNodes}).`,
      counterexample: solved.counterexample ?? `renderedItems=${worstItems} => domNodes=${worstNodes} > ${spec.maxDomNodes}`,
    })
  } else {
    const invalidBudget = !Number.isFinite(spec.maxDomNodes) || spec.maxDomNodes < 0 || !Number.isFinite(spec.maxListLength) || spec.maxListLength < 0
    if (invalidBudget || worstNodes > spec.maxDomNodes) {
      findings.push({
        code: "dom-cardinality-exceeds-budget",
        severity: "error",
        line: 1,
        level: "static-ir-proved",
        message: invalidBudget
          ? `Invalid render-cost budget for "${spec.name}" (solver status: ${solved.status}).`
          : `${spec.virtualized ? "Virtualized" : "Unvirtualized"} list "${spec.name}" can mount up to ${worstNodes} DOM nodes (budget ${spec.maxDomNodes}); solver status: ${solved.status}.`,
        counterexample: `renderedItems=${worstItems} => domNodes=${worstNodes} > ${spec.maxDomNodes}`,
      })
    } else if (solved.status !== "proved") {
      findings.push({
        code: "dom-cardinality-exceeds-budget",
        severity: "warning",
        line: 1,
        level: "static-ir-proved",
        message: `Render-cost SMT check for "${spec.name}" was inconclusive (solver status: ${solved.status}).`,
      })
    }
  }

  return {
    ok: solved.status === "proved" && findings.length === 0,
    name: spec.name,
    proofLevel: solved.status === "proved" || solved.status === "refuted" ? "smt-proved" : "static-ir-proved",
    linearQuery: solved.query,
    findings,
    receipts,
    trustBoundary: DEFAULT_COST_TRUST_BOUNDARY,
  }
}

/**
 * Statically inspect TSX source (`static-ir-proved`) for broken memoization (inline object/array/fn props
 * on `React.memo` components), inline `Context.Provider value={{ ... }}` fan-out, and nested unvirtualized `.map()`.
 */
export const verifyRenderCostSource = async (
  source: string,
  opts: { readonly fileName?: string; readonly sourceFile?: TsSourceFile; readonly budget?: Omit<RenderCostBudgetSpec, "name"> } = {}
): Promise<RenderCostReport> => {
  const fileName = opts.fileName ?? "component.tsx"
  const ts = await loadTypeScript()
  const findings: RenderCostFinding[] = []
  const receipts: EngineReceipt[] = []
  let linearQuery: string | undefined
  let proofLevel: ProofLevel = "static-ir-proved"
  let budgetOk = true

  if (ts !== undefined) {
    const sf = opts.sourceFile ?? parseSourceFile(ts, fileName, source)
    const memoNames = new Set<string>()
    const findMemo = (n: TsNode): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer !== undefined && ts.isCallExpression(n.initializer)) {
        const callee = n.initializer.expression.getText(sf)
        if (callee === "React.memo" || callee === "memo") memoNames.add(n.name.text)
      }
      ts.forEachChild(n, findMemo)
    }
    findMemo(sf)

    const visit = (n: TsNode, mapDepth: number): void => {
      if (ts.isJsxOpeningElement(n) || ts.isJsxSelfClosingElement(n)) {
        const tag = n.tagName.getText(sf)
        const line = lineOf(sf, n)
        if (tag.endsWith(".Provider")) {
          for (const prop of n.attributes.properties) {
            if (ts.isJsxAttribute(prop) && prop.name.getText(sf) === "value" && prop.initializer && ts.isJsxExpression(prop.initializer) && prop.initializer.expression) {
              const ex = prop.initializer.expression
              if (ts.isObjectLiteralExpression(ex) || ts.isArrayLiteralExpression(ex)) {
                findings.push({
                  code: "context-provider-inline-value",
                  severity: "error",
                  line,
                  level: "static-ir-proved",
                  message: `<${tag}> passes inline literal value={...}, forcing O(N) consumer re-renders on every parent render.`,
                  counterexample: `Object.is(prevValue, nextValue) === false on every render`,
                })
              }
            }
          }
        }
        if (memoNames.has(tag)) {
          for (const prop of n.attributes.properties) {
            if (ts.isJsxAttribute(prop) && prop.initializer && ts.isJsxExpression(prop.initializer) && prop.initializer.expression) {
              const ex = prop.initializer.expression
              if (ts.isObjectLiteralExpression(ex) || ts.isArrayLiteralExpression(ex) || ts.isArrowFunction(ex) || ts.isFunctionExpression(ex)) {
                findings.push({
                  code: "broken-memo-inline-prop",
                  severity: "error",
                  line,
                  level: "static-ir-proved",
                  message: `Inline ${ts.isArrowFunction(ex) || ts.isFunctionExpression(ex) ? "callback" : "literal"} prop "${prop.name.getText(sf)}" defeats React.memo on <${tag}>.`,
                  counterexample: `<${tag} ${prop.name.getText(sf)}={newAlloc} /> invalidates memo shallow equality`,
                })
              }
            }
          }
        }
      }
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "map") {
        if (mapDepth >= 1) {
          findings.push({
            code: "nested-unvirtualized-map",
            severity: "error",
            line: lineOf(sf, n),
            level: "static-ir-proved",
            message: "Nested .map() rendering without virtualization creates O(N^2) DOM fan-out.",
            counterexample: "outer(N) * inner(N) = N^2 mounted DOM nodes",
          })
        }
        for (const arg of n.arguments) visit(arg, mapDepth + 1)
        return
      }
      ts.forEachChild(n, (c) => visit(c, mapDepth))
    }
    visit(sf, 0)
  }

  if (opts.budget !== undefined) {
    const budgetRes = await verifyRenderCostBudget({ name: fileName, ...opts.budget })
    findings.push(...budgetRes.findings)
    receipts.push(...budgetRes.receipts)
    linearQuery = budgetRes.linearQuery
    if (budgetRes.proofLevel === "smt-proved") proofLevel = "smt-proved"
    if (!budgetRes.ok) budgetOk = false
  }

  return {
    ok: budgetOk && findings.every((f) => f.severity !== "error"),
    name: fileName,
    proofLevel,
    ...(linearQuery !== undefined ? { linearQuery } : {}),
    findings,
    receipts,
    trustBoundary: DEFAULT_COST_TRUST_BOUNDARY,
  }
}
