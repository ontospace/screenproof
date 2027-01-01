import { validateTemporalProperty } from "../check/statechart/property-schema"
// Runtime shapes for the portable JSON interfaces, shared with the standalone chart CLI.
import { arrayOf, bool, either, enumOf, model, num, object, recordOf, str, strings, variant, type Check, type Fields, type Schema } from "./model-schema"

const chartFields: Fields = {
  id: str,
  initial: str,
  "expectedActions?": strings,
  "errorStates?": strings,
  nodes: arrayOf(
    object({
      id: str,
      kind: enumOf("root", "compound", "parallel", "atomic"),
      "parent?": str,
      "initialChild?": str,
      "history?": enumOf("deep", "shallow"),
      "regions?": strings,
      "tags?": strings,
      "requiredControls?": strings,
      "isTerminal?": bool,
      "isRecoveryTarget?": bool,
    }),
    1
  ),
  transitions: arrayOf(
    object({
      id: str,
      from: str,
      to: str,
      event: str,
      kind: enumOf("normal", "global", "recovery", "external"),
      "guard?": str,
      "actionKey?": str,
    })
  ),
}
const chart = object(chartFields)
export const chartSchema = model({ ...chartFields, "properties?": arrayOf(validateTemporalProperty) })

const constraints = arrayOf(object({ clock: str, "minusClock?": str, op: enumOf("<", "<=", "==", ">=", ">"), value: num }))
const timing = model({
  automaton: object({
    id: str,
    clocks: strings,
    initial: str,
    locations: arrayOf(
      object({
        id: str,
        "invariants?": constraints,
        "tags?": strings,
        "isTerminal?": bool,
        "isCleanup?": bool,
        "activeTimers?": strings,
        "urgent?": bool,
        "committed?": bool,
      }),
      1
    ),
    transitions: arrayOf(object({ id: str, from: str, to: str, event: str, "guards?": constraints, "resets?": strings })),
  }),
  "properties?": arrayOf(
    variant(
      {
        invariant: { forbiddenTag: str },
        liveness: { triggerTag: str, targetTag: str },
        af: { targetTag: str },
        deadline: { tag: str, clock: str, maxValue: num },
        timerCleanup: { cleanupTag: str, timerClocks: strings },
      },
      { id: str }
    )
  ),
})

const role = object({
  name: str,
  initial: str,
  states: arrayOf(str, 1),
  terminalStates: strings,
  steps: arrayOf(object({ "id?": str, from: str, to: str, direction: enumOf("send", "recv"), message: str, "payloadType?": str })),
})
const focus = model({
  initialFocusId: str,
  nodes: arrayOf(
    object({
      id: str,
      kind: enumOf("control", "modal", "dialog", "drawer", "roving-group", "body"),
      "parent?": str,
      "scope?": str,
      "focusable?": bool,
      "inert?": bool,
      "returnTarget?": str,
      "triggerId?": str,
      "restoresFocusInternally?": bool,
    }),
    1
  ),
  edges: arrayOf(object({ from: str, to: str, kind: enumOf("tab", "shift-tab", "arrow", "escape", "close", "open", "programmatic") })),
  "unmounts?": arrayOf(object({ id: str, unmountedNodeId: str, currentlyFocusedId: str, "fallbackFocusId?": str, "reason?": str })),
})

const viewNode: Check = (v, at) =>
  object({
    tag: str,
    "id?": str,
    "componentName?": str,
    "role?": str,
    "interactive?": bool,
    "disabled?": bool,
    "href?": str,
    "text?": str,
    "ariaControls?": str,
    "ariaLabelledBy?": str,
    "ariaDescribedBy?": str,
    "actionId?": str,
    "guard?": either(str, bool),
    "guardSatisfied?": bool,
    "listKey?": str,
    "children?": arrayOf(viewNode),
  })(v, at)
const view = model({
  screen: str,
  states: arrayOf(object({ name: str, kind: enumOf("data", "empty", "refused", "loading", "error"), root: viewNode }), 1),
  "guards?": recordOf(recordOf(bool)),
})

const expr: Check = (v, at) => {
  const binary = { left: expr, right: expr }
  return variant({ const: { value: num }, var: { name: str }, scale: { factor: num, expr }, add: binary, sub: binary, mul: binary })(v, at)
}
export const linearExpression = expr
const dim = either(num, expr)
export const layoutDomain = {
  "variables?": arrayOf(object({ name: str, "min?": num, "max?": num, "description?": str })),
  "extraConstraints?": arrayOf(object({ id: str, op: enumOf("<", "<=", "=", ">=", ">"), lhs: expr, rhs: expr, "description?": str })),
}
const layout = model({
  ...layoutDomain,
  boxes: arrayOf(
    object({
      id: str,
      x: dim,
      y: dim,
      width: dim,
      height: dim,
      "role?": str,
      "isPopover?": bool,
      "pointerEvents?": enumOf("auto", "none"),
      "ariaHidden?": bool,
      "overflow?": enumOf("visible", "hidden", "clip", "auto", "scroll"),
      "containerId?": str,
    }),
    1
  ),
  "viewport?": object({ minWidth: num, maxWidth: num, "minHeight?": num, "maxHeight?": num, "zoomFactor?": num }),
})
const routes = model({
  routes: arrayOf(
    object({
      id: str,
      pattern: str,
      "requiresAuth?": bool,
      "authRedirect?": str,
      "redirectTo?": str,
      "isAuthPage?": bool,
      "routeGroup?": str,
      "groupGated?": bool,
    }),
    1
  ),
  "allowedRedirectOrigins?": strings,
  "loginRouteId?": str,
})
const i18nSite = object({ file: str, line: num, callee: str, "column?": num })
const i18nString = object({ input: str, excludes: strings })
const i18n = model({
  sourceLocale: str,
  catalogs: recordOf(recordOf(either(str, recordOf(str)))),
  "dynamicKeys?": arrayOf(object({ prefix: str, "suffix?": str, "states?": strings, "chart?": chart })),
  "keyUses?": arrayOf(
    object({
      keys: strings,
      "symbolicKeys?": arrayOf(arrayOf(either(str, i18nString), 1)),
      "site?": i18nSite,
      "inputs?": recordOf(str),
      "path?": strings,
      "locales?": strings,
      "provisional?": bool,
    })
  ),
  "allowHtmlKeys?": strings,
  "openObligations?": arrayOf(object({ location: str, reason: str, "site?": i18nSite })),
  "maxChartConfigurations?": num,
})

export const coreSchemas: Readonly<Record<string, Schema>> = {
  statechart: chartSchema,
  plasticity: model({ surfaceA: chart, surfaceB: chart }),
  protocol: model({ roleA: role, roleB: role }),
  timing,
  focus,
  layout,
  routes,
  view,
  "view-ir": view,
  i18n,
}
