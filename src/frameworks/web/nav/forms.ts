import { FORM, seq, term, type Issue, type Observation, type Site } from "./model"

interface SubmitFacts {
  readonly mode: "DirectSubmit" | "InteractiveSubmit"
  readonly connected: boolean
  readonly valid: boolean
  readonly noValidate: boolean
  readonly cancelled: boolean
}

interface Action {
  readonly kind: "StartAction" | "FinishAction"
  readonly attempt: number
  readonly id: number
  readonly at: number
  readonly site: Site
  readonly action: string
}

export class Forms {
  private attempt = 0
  private action = 0
  private readonly operations = new Map<number, Action[]>()

  constructor(
    readonly rows: Observation[],
    readonly issues: Issue[],
    readonly enabled: boolean
  ) {}

  newAttempt(): number {
    return ++this.attempt
  }

  protocol(form: number, attempt: number, site: Site, facts: SubmitFacts): void {
    if (!this.enabled) return
    this.rows.push({
      rule: FORM,
      site,
      obligation: "HTML form submission protocol",
      proposition: term("SubmitUsesFormProtocol", term("SubmitTransition", facts.mode, facts.connected, facts.noValidate, facts.valid, facts.cancelled)),
      property: "A form submission that proceeds goes through the interactive submission protocol.",
      violation: "The form submission bypasses the submit event and interactive constraint validation.",
      model: {
        form,
        attempt,
        ...facts,
        validation: facts.mode === "DirectSubmit" || facts.noValidate ? "skipped" : "interactive",
        valid: facts.mode === "DirectSubmit" ? null : facts.valid,
      },
    })
  }

  startAction(form: number, attempt: number, site: Site, name: string, at: number): (finishedAt: number) => void {
    if (!this.enabled) return () => undefined
    const id = ++this.action
    const operations = this.operations.get(form) ?? []
    this.operations.set(form, operations)
    operations.push({ kind: "StartAction", attempt, id, site, at, action: name })
    if (operations.length <= 24) {
      this.rows.push({
        rule: FORM,
        site,
        obligation: "overlapping form submission",
        proposition: term("SingleSubmissionInFlight", seq(operations.map((op) => (op.kind === "StartAction" ? term(op.kind, op.attempt, op.id) : term(op.kind, op.id)))), id),
        property: "No earlier submission of this form has an action still in flight.",
        violation: "A second submission starts an action while an earlier submission of the same form is in flight.",
        model: { form, attempt, action: name, operations: [...operations] },
      })
    } else this.issues.push({ rule: FORM, site, reason: "The form has more than 24 projected submission actions." })
    return (finishedAt) => operations.push({ kind: "FinishAction", attempt, id, site, at: finishedAt, action: name })
  }
}
