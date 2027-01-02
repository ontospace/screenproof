import type { Node } from "../../../lang/ts"
import { Boundary, type Site } from "./model"
import { ElementValue } from "./elements"
import { Events, EventValue } from "./events"
import type { Forms } from "./forms"
import type { Scheduler } from "./schedule"
import { JavaScriptThrow, type Value } from "./values"

const controls = new Set(["input", "button", "select", "textarea"])
const textInput = new Set(["", "text", "search", "password", "tel", "url", "email", "number", "hidden", "submit", "button", "checkbox", "radio", "reset", "image"])

export class FormHost {
  constructor(
    readonly document: ElementValue,
    readonly events: Events,
    readonly forms: Forms,
    readonly queue: Scheduler,
    readonly site: (node: Node) => Site
  ) {}

  owner(control: ElementValue): ElementValue | undefined {
    const formId = control.attrs.get("form")
    if (typeof formId === "string") return this.document.descendants.find((element) => element.attrs.get("id") === formId && element.tag === "form")
    return control.ancestors.find((part) => part.tag === "form")
  }

  associated(form: ElementValue): readonly ElementValue[] {
    return this.document.descendants.filter((element) => controls.has(element.tag) && this.owner(element) === form)
  }

  named(form: ElementValue, key: string): ElementValue | undefined {
    return this.associated(form).find((element) => element.attrs.get("name") === key || element.attrs.get("id") === key)
  }

  submitter(control: ElementValue): boolean {
    const type = String(control.attrs.get("type") ?? "").toLowerCase()
    return (control.tag === "button" && (type === "" || type === "submit")) || (control.tag === "input" && (type === "submit" || type === "image"))
  }

  disabled(element: ElementValue): boolean {
    if (element.attrs.has("disabled")) return true
    for (const owner of element.ancestors) {
      if (owner.tag !== "fieldset" || !owner.attrs.has("disabled")) continue
      const legend = owner.children.find((child) => child.tag === "legend")
      if (legend === undefined || !element.ancestors.includes(legend)) return true
    }
    return false
  }

  private invalid(control: ElementValue, node: Node): boolean {
    if (this.disabled(control) || control.attrs.has("readonly")) return false
    const type = String(control.attrs.get("type") ?? "").toLowerCase()
    if (control.tag === "button" || (control.tag === "input" && ["hidden", "button", "submit", "reset", "image"].includes(type))) return false
    if (["pattern", "min", "max", "step", "minlength", "maxlength"].some((key) => control.attrs.has(key)))
      throw new Boundary("The form has a validation constraint outside the required-field projection.", node)
    const value = control.fields.get("value") ?? control.attrs.get("value") ?? ""
    if (control.tag === "select" || (control.tag === "input" && (!textInput.has(type) || ["url", "email", "number", "radio"].includes(type)))) {
      if (control.attrs.has("required") || value !== "") throw new Boundary("This form control needs type-specific constraint validation.", node)
      return false
    }
    if (control.fields.get("customValidity")) return true
    if (!control.attrs.has("required")) return false
    if (type === "checkbox") return !(control.fields.get("checked") ?? control.attrs.has("checked"))
    return value === ""
  }

  async valid(form: ElementValue, node: Node): Promise<boolean> {
    const invalid = this.associated(form).filter((part) => this.invalid(part, node))
    for (const part of invalid) await this.events.dispatch(part, new EventValue("invalid", false, true), node)
    return invalid.length === 0
  }

  async request(form: ElementValue, input: Value, node: Node): Promise<void> {
    if (input !== undefined && (!(input instanceof ElementValue) || !this.submitter(input))) throw new JavaScriptThrow(undefined, "TypeError")
    if (input instanceof ElementValue && this.owner(input) !== form) throw new JavaScriptThrow(undefined, "NotFoundError")
    await this.submit(form, input instanceof ElementValue ? input : undefined, false, node)
  }

  async submit(form: ElementValue, submitter: ElementValue | undefined, direct: boolean, node: Node, activationSite?: Site): Promise<void> {
    const site = activationSite ?? this.site(node)
    const connected = form.connected
    const noValidate = form.attrs.has("novalidate") || (submitter?.attrs.has("formnovalidate") ?? false)
    const attempt = this.queue.context.form === form.id && this.queue.context.attempt !== undefined && direct ? this.queue.context.attempt : this.forms.newAttempt()
    if (!connected || direct) {
      this.forms.protocol(form.id, attempt, site, { mode: direct ? "DirectSubmit" : "InteractiveSubmit", connected, noValidate, valid: true, cancelled: false })
      return
    }
    if (form.submitDispatch) return
    await this.queue.within({ ...this.queue.context, form: form.id, attempt }, async () => {
      form.submitDispatch = true
      let valid: boolean
      let cancelled = false
      try {
        valid = noValidate || (await this.valid(form, node))
        if (valid) {
          const event = new EventValue("submit", true, true)
          event.fields.set("submitter", submitter ?? null)
          cancelled = !(await this.events.dispatch(form, event, node))
        }
      } finally {
        form.submitDispatch = false
      }
      this.forms.protocol(form.id, attempt, site, { mode: "InteractiveSubmit", connected, valid, noValidate, cancelled })
    })
  }
}
