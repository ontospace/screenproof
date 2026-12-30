// lemmascript-exempt(io-adapter): P3 cross-component and multi-state ViewIR soundness verifier.
import type { RuleDiagnostic } from "../../kernel/types"

/** Interactive HTML tags recognized as interactive roots even without an explicit `role`. */
const INTERACTIVE_TAGS = new Set(["button", "a", "input", "select", "textarea", "summary"])

/** Interactive ARIA roles that must not be nested inside another interactive control. */
const INTERACTIVE_ROLES = new Set([
  "button",
  "link",
  "checkbox",
  "radio",
  "switch",
  "textbox",
  "combobox",
  "listbox",
  "menuitem",
  "menuitemcheckbox",
  "menuitemradio",
  "tab",
  "slider",
  "spinbutton",
])

/** Semantic view state classification used for `refused !== empty` distinguishability. */
export type ViewStateKind = "data" | "empty" | "refused" | "loading" | "error"

/** Composable ViewIR node representing one rendered element or component instance. */
export interface ViewNode {
  readonly id?: string
  readonly componentName?: string
  readonly tag: string
  readonly role?: string
  readonly interactive?: boolean
  readonly disabled?: boolean
  readonly href?: string
  readonly text?: string
  readonly ariaControls?: string
  readonly ariaLabelledBy?: string
  readonly ariaDescribedBy?: string
  readonly actionId?: string
  /** Optional guard expression or boolean result governing whether `actionId` is permitted. */
  readonly guard?: boolean | string
  readonly guardSatisfied?: boolean
  readonly listKey?: string
  readonly children?: readonly ViewNode[]
}

/** Multi-state ViewIR specification for one screen or composed component. */
export interface ViewStateSpec {
  readonly name: string
  readonly kind: ViewStateKind
  readonly root: ViewNode
}

/** Input specification for P3 ViewIR soundness verification. */
export interface ViewSoundnessSpec {
  readonly screen: string
  readonly states: readonly ViewStateSpec[]
  /** Action guard truth table per state name: `guards[stateName][actionId] = allowed`. */
  readonly guards?: Readonly<Record<string, Readonly<Record<string, boolean>>>>
}

const isInteractiveNode = (node: ViewNode): boolean => {
  if (node.interactive === true) return true
  const tag = node.tag.toLowerCase()
  if (tag === "a") return node.href !== undefined || node.interactive !== false
  if (INTERACTIVE_TAGS.has(tag)) return true
  if (node.role !== undefined && INTERACTIVE_ROLES.has(node.role.toLowerCase())) return true
  return false
}

const splitIdRefs = (raw: string | undefined): readonly string[] =>
  raw === undefined
    ? []
    : raw
        .trim()
        .split(/\s+/)
        .filter((s) => s.length > 0)

const nodeSignature = (node: ViewNode): string => {
  const self = `${node.tag.toLowerCase()}|${node.role ?? ""}|${node.text?.trim() ?? ""}|${node.disabled === true ? "disabled" : "enabled"}`
  const kids = (node.children ?? []).map(nodeSignature).join(",")
  return `${self}[${kids}]`
}

const nodeLabel = (node: ViewNode): string => (node.componentName !== undefined ? `<${node.componentName} (${node.tag})>` : `<${node.tag}>`)

/**
 * P3: Cross-component and multi-state ViewIR soundness check.
 * Checks nested interactive elements across composed components, duplicate IDs (including lists),
 * dangling `aria-controls`/`aria-labelledby`/`aria-describedby` IDREFs, `refused !== empty` distinguishability,
 * and action-guard consistency.
 */
export const checkViewSoundness = (spec: ViewSoundnessSpec): { readonly ok: boolean; readonly diagnostics: readonly RuleDiagnostic[] } => {
  const diagnostics: RuleDiagnostic[] = []
  const signaturesByKind = new Map<ViewStateKind, { state: string; sig: string }[]>()

  for (const state of spec.states) {
    const locPrefix = `${spec.screen}:${state.name}`
    const sig = nodeSignature(state.root)
    const bucket = signaturesByKind.get(state.kind) ?? []
    bucket.push({ state: state.name, sig })
    signaturesByKind.set(state.kind, bucket)

    const seenIds = new Map<string, string>()
    const idRefsToCheck: { source: string; attr: string; targetId: string }[] = []
    const stateGuards = spec.guards?.[state.name]

    const visit = (node: ViewNode, interactiveAncestors: readonly string[], path: readonly string[]): void => {
      const label = nodeLabel(node)
      const currentPath = [...path, label]
      const currentLoc = `${locPrefix}:${currentPath.join(">")}`

      if (node.id !== undefined && node.id.trim().length > 0) {
        const prev = seenIds.get(node.id)
        if (prev !== undefined) {
          diagnostics.push({
            ruleId: "screenproof/view-duplicate-id",
            severity: "error",
            location: currentLoc,
            message: `Duplicate id '${node.id}' in state '${state.name}' (first seen at ${prev}).`,
            proofLevel: "static-ir-proved",
          })
        } else {
          seenIds.set(node.id, currentPath.join(">"))
        }
      }

      for (const ref of splitIdRefs(node.ariaControls)) idRefsToCheck.push({ source: currentLoc, attr: "aria-controls", targetId: ref })
      for (const ref of splitIdRefs(node.ariaLabelledBy)) idRefsToCheck.push({ source: currentLoc, attr: "aria-labelledby", targetId: ref })
      for (const ref of splitIdRefs(node.ariaDescribedBy)) idRefsToCheck.push({ source: currentLoc, attr: "aria-describedby", targetId: ref })

      const interactive = isInteractiveNode(node)
      if (interactive && interactiveAncestors.length > 0) {
        diagnostics.push({
          ruleId: "screenproof/view-nested-interactive",
          severity: "error",
          location: currentLoc,
          message: `Nested interactive element ${label} inside composed ancestor ${interactiveAncestors.join(" > ")}.`,
          proofLevel: "static-ir-proved",
        })
      }

      if (node.actionId !== undefined) {
        const tableAllowed = stateGuards?.[node.actionId]
        const guardBool = node.guardSatisfied ?? (typeof node.guard === "boolean" ? node.guard : tableAllowed)
        if (guardBool === false && node.disabled !== true) {
          diagnostics.push({
            ruleId: "screenproof/view-action-guard-mismatch",
            severity: "error",
            location: currentLoc,
            message: `Action '${node.actionId}' is enabled while its guard is false in state '${state.name}'.`,
            proofLevel: "static-ir-proved",
          })
        }
        if (typeof node.guard === "boolean" && tableAllowed !== undefined && node.guard !== tableAllowed) {
          diagnostics.push({
            ruleId: "screenproof/view-action-guard-conflict",
            severity: "error",
            location: currentLoc,
            message: `Action '${node.actionId}' inline guard (${String(node.guard)}) conflicts with state guard table (${String(tableAllowed)}).`,
            proofLevel: "static-ir-proved",
          })
        }
      }

      const nextAncestors = interactive ? [...interactiveAncestors, label] : interactiveAncestors
      for (const child of node.children ?? []) visit(child, nextAncestors, currentPath)
    }

    visit(state.root, [], [])

    for (const ref of idRefsToCheck) {
      if (!seenIds.has(ref.targetId)) {
        diagnostics.push({
          ruleId: "screenproof/view-dangling-idref",
          severity: "error",
          location: ref.source,
          message: `Dangling ${ref.attr}="${ref.targetId}" references no element id in state '${state.name}'.`,
          proofLevel: "static-ir-proved",
        })
      }
    }
  }

  const refused = signaturesByKind.get("refused") ?? []
  const empty = signaturesByKind.get("empty") ?? []
  for (const r of refused) {
    for (const e of empty) {
      if (r.sig === e.sig) {
        diagnostics.push({
          ruleId: "screenproof/view-refused-equals-empty",
          severity: "error",
          location: `${spec.screen}:${r.state}==${e.state}`,
          message: `Refused state '${r.state}' renders identically to empty state '${e.state}' (violates refused != empty).`,
          proofLevel: "static-ir-proved",
        })
      }
    }
  }

  return { ok: diagnostics.length === 0, diagnostics }
}
