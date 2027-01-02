// css/unsatisfiable-condition: a condition, with the conditions around it, that no environment satisfies.
import type { ConditionSite, CssCondition, CssProject } from "../../extract/css-rules/model"
import { Environment } from "./environment"
import { decide, unsupportedText, Verdicts, type CssSolver, type CssVerdicts, type Decision } from "./solver"

const evaluate = async (chain: readonly CssCondition[], solve: CssSolver | undefined): Promise<{ readonly decision: Decision; readonly unsupported: string | undefined }> => {
  const environment = new Environment()
  const decision = await decide(solve, environment, [environment.applies(chain)])
  return { decision, unsupported: unsupportedText(environment) }
}

/** A smallest set of conditions that still conflict. Each removal is checked by the solver. */
const conflict = async (chain: readonly CssCondition[], solve: CssSolver | undefined): Promise<readonly CssCondition[]> => {
  let core = chain
  for (const condition of chain) {
    const rest = core.filter((item) => item !== condition)
    if (rest.length > 0 && (await evaluate(rest, solve)).decision.status === "unsat") core = rest
  }
  return core
}

/** The conditions of an imported rule include the conditions of its `@import`, which its own file does not show. */
const importedSites = ({ sheets }: CssProject): readonly ConditionSite[] =>
  sheets.flatMap((sheet) =>
    sheet.rules
      .filter(({ rule, conditions }) => rule.file !== sheet.entry && conditions.length > 0)
      .map(({ rule, conditions }) => ({ file: rule.file, line: rule.line, chain: conditions }))
  )

export const checkUnsatisfiable = async (project: CssProject, solve?: CssSolver): Promise<CssVerdicts> => {
  const out = new Verdicts()
  const dead = new Set<string>()
  const key = (chain: readonly CssCondition[]): string =>
    chain
      .map(({ text }) => text)
      .sort()
      .join("\n")
  const local = new Set(project.conditions.map(({ chain }) => key(chain)))
  const imported = new Map(importedSites(project).flatMap((site) => (local.has(key(site.chain)) ? [] : [[`${site.file}\n${key(site.chain)}`, site] as const])))
  for (const { file, line, chain } of [...project.conditions, ...imported.values()]) {
    // The enclosing rule already has the finding.
    if (chain.length > 1 && dead.has(`${file}\n${key(chain.slice(0, -1))}`)) {
      dead.add(`${file}\n${key(chain)}`)
      continue
    }
    const own = chain.at(-1)!
    const { decision, unsupported } = await evaluate(chain, solve)
    if (decision.status === "unsat") {
      dead.add(`${file}\n${key(chain)}`)
      const core = await conflict(chain, solve)
      out.report({
        file,
        line,
        subject: own.text,
        severity: "error",
        message: `No environment satisfies '${own.text}'${
          core.length > 1
            ? ` inside '${core
                .filter((item) => item !== own)
                .map(({ text }) => text)
                .join("' and '")}'`
            : ""
        }. Its rules never apply.`,
        witness: JSON.stringify({ conflict: core.map(({ text }) => text) }),
      })
    } else if (decision.status === "unknown" || unsupported !== undefined)
      out.report({
        file,
        line,
        subject: own.text,
        severity: "inconclusive",
        message: `Cannot decide whether '${own.text}' can hold: ${decision.status === "unknown" ? decision.reason : `it uses ${unsupported}`}.`,
      })
    else out.pass(file)
  }
  return out
}
