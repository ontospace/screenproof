// Whether some environment applies a use of a name but none of its definitions.
import type { CssCondition, CssProject } from "../../extract/css-rules/model"
import { either, Environment, negate } from "./environment"
import { decide, unsupportedText, type CssSolver, type Decision } from "./solver"

/** A definition with a condition that has no model counts as present. Then a witness holds for every meaning of that condition. */
const surelyAbsent = (environment: Environment, definitions: readonly (readonly CssCondition[])[]): string => {
  const terms = definitions.map((conditions) => {
    const probe = new Environment()
    probe.applies(conditions)
    return unsupportedText(probe) === undefined ? environment.applies(conditions) : "(not never)"
  })
  return negate(either(terms))
}

/** `absent` names that have no definition while the use applies. `guards` are names whose absence activates the use. */
export const findUndefined = async (
  use: readonly CssCondition[],
  definitions: readonly (readonly CssCondition[])[],
  guards: readonly (readonly (readonly CssCondition[])[])[],
  solve: CssSolver | undefined
): Promise<Decision> => {
  const environment = new Environment()
  const goals = [environment.applies(use), surelyAbsent(environment, definitions), ...guards.map((guard) => surelyAbsent(environment, guard))]
  const decision = await decide(solve, environment, goals)
  if (decision.status !== "unsat" || definitions.length === 0) return decision
  // The use needs a definition. Check that one holds for every meaning of the conditions without a model.
  const exact = new Environment()
  const missing = [
    exact.applies(use),
    negate(either(definitions.map((conditions) => exact.applies(conditions)))),
    ...guards.map((guard) => negate(either(guard.map((item) => exact.applies(item))))),
  ]
  const complete = await decide(solve, exact, missing)
  return complete.status === "sat" ? { status: "unknown", reason: `a definition depends on ${unsupportedText(exact) ?? "its conditions"}` } : complete
}

/** Why an absent definition can still exist outside the modeled stylesheets. */
export const outsideDefinition = (project: CssProject, name: string): string | undefined => {
  const issue = project.sheets.flatMap((sheet) => sheet.issues)[0]
  if (issue !== undefined) return `${issue.file}:${issue.line} has a construct that can define it. ${issue.message}`
  const mention = project.mentionedIn(name)
  if (mention !== undefined) return `${mention} names '${name}' and can define it`
  return project.closed ? undefined : "the project can load stylesheets outside this snapshot"
}
