import { layoutDomain, linearExpression } from "./model-core"
import { arrayOf, bool, either, enumOf, model, num, object, recordOf, str, strings, variant, type Schema } from "./model-schema"

const rect = { x: num, y: num, width: num, height: num }
const stack = { id: str, ...rect, zIndex: num, "stackingContextId?": str, "paintOrder?": num }
const interval = object({ lo: num, hi: num })
const opacity = either(num, interval)
const overlays = arrayOf(
  object({
    ...stack,
    "pointerEvents?": enumOf("auto", "none"),
    "ariaHidden?": bool,
    "opacity?": opacity,
    "isIntentionalDialog?": bool,
  })
)
const contexts = arrayOf(object({ id: str, zIndex: num, "parentId?": str, "paintOrder?": num }))
const clickjacking = model({
  "stackingContexts?": contexts,
  actions: arrayOf(object({ ...stack, "ancestorOpacities?": arrayOf(opacity), "minVisibleOpacity?": num }), 1),
  overlays,
  "frameAncestorsCsp?": str,
})
const obscured = model({
  viewportHeight: num,
  "viewportWidth?": num,
  "stackingContexts?": contexts,
  scrollPaddingTop: num,
  scrollPaddingBottom: num,
  fixedTopHeight: num,
  fixedBottomHeight: num,
  targets: arrayOf(object({ id: str, ...rect, "zIndex?": num, "stackingContextId?": str, "paintOrder?": num }), 1),
  "floatingOverlays?": overlays,
})
const position = object({ x: num, width: num })
const rtl = model({ pairs: arrayOf(object({ id: str, ltr: position, rtl: position, "symmetric?": bool }), 1), "viewportWidth?": num })
const cls = model({ pairs: arrayOf(object({ id: str, before: object(rect), after: object(rect), "isMedia?": bool }), 1) })
const color = either(str, either(object({ r: num, g: num, b: num, a: num }), object({ r: interval, g: interval, b: interval, a: interval })))
const contrast = model({
  "pairs?": arrayOf(object({ id: str, foreground: color, background: color, "isLargeText?": bool })),
  "cvdPairs?": arrayOf(object({ id: str, colorA: color, colorB: color, "hasNonColorIndicator?": bool })),
})
const reading = model({
  items: arrayOf(
    object({
      id: str,
      domIndex: num,
      "tabIndex?": num,
      visualRow: num,
      "readingOrder?": num,
      visualCol: num,
      "cssOrder?": num,
      "flexDirection?": enumOf("row", "row-reverse", "column", "column-reverse"),
      "gridPlacementExplicit?": bool,
    }),
    1
  ),
})
const politeness = enumOf("polite", "assertive", "off")
const live = model(
  {
    "automaton?": object({
      initial: str,
      states: arrayOf(str, 1),
      transitions: arrayOf(
        object({ from: str, to: str, event: enumOf("tick", "mount", "announce", "unmount"), "regionId?": str, "politeness?": politeness, "dtMs?": num, "message?": str }),
        1
      ),
    }),
    "regionId?": str,
    "policy?": object({
      "minPreMountLeadMs?": num,
      "minPostAnnouncePersistMs?": num,
      "windowMs?": num,
      "maxAnnouncementsPerWindow?": num,
      "maxAssertivePerWindow?": num,
      "dedupeWindowMs?": num,
      "disallowOffAnnounce?": bool,
    }),
    "events?": arrayOf(
      variant(
        {
          mount: { regionId: str, politeness },
          unmount: { regionId: str },
          announce: { regionId: str, message: str, "politeness?": politeness },
          tick: {},
        },
        { timeMs: num }
      ),
      1
    ),
  },
  either(object({ events: arrayOf(object({}), 1) }), object({ automaton: object({}) }))
)
const repeat = either(num, enumOf("infinite"))
const motion = model({
  name: str,
  durationMs: num,
  iterationCount: repeat,
  keyframes: arrayOf(object({ offset: num, "backgroundColor?": color, "color?": color, "luminance?": num }), 1),
  "styleRules?": arrayOf(
    object({
      selector: str,
      inReducedMotionMedia: bool,
      "important?": bool,
      "animation?": str,
      "animationDurationMs?": num,
      "animationIterationCount?": repeat,
    })
  ),
  "awaitsAnimationEnd?": bool,
  "hasReducedMotionFallback?": bool,
})

const symmetry = object({
  name: str,
  initial: str,
  positiveGoal: str,
  negativeGoal: str,
  positiveLabel: str,
  negativeLabel: str,
  transitions: arrayOf(object({ from: str, to: str, action: str })),
})
const metrics = object({ width: num, height: num, fontSizePx: num, contrastRatio: num })
const compliance = model({
  "consentFsm?": symmetry,
  "cancelFsm?": symmetry,
  "prominencePair?": object({ name: str, positive: metrics, negative: metrics, "maxRelativeDelta?": num }),
  "preConsentRequests?": strings,
  "preConsentCookies?": strings,
  "toggles?": arrayOf(object({ id: str, category: enumOf("essential", "analytics", "marketing", "personalization"), initialChecked: bool })),
  "pricing?": object({
    name: str,
    displayedTotalCents: num,
    chargeTotalCents: num,
    "lineItems?": arrayOf(object({ label: str, amountCents: num, disclosedUpfront: bool })),
  }),
})
const critical = model({
  "viewport?": object({ minWidth: num, maxWidth: num, "minHeight?": num, "maxHeight?": num, "zoomFactor?": num }),
  "textExpansionFactor?": num,
  ...layoutDomain,
  fields: arrayOf(object({ id: str, kind: enumOf("money", "id", "date"), minContentWidth: num, containerWidth: linearExpression, "clipsOverflow?": bool }), 1),
})
const headers = model({
  routes: arrayOf(
    object({
      route: str,
      sensitive: bool,
      "contentType?": enumOf("html", "json", "js", "image", "binary"),
      headers: recordOf(str),
      "enforcesSecFetchSite?": bool,
      "setsCookie?": bool,
    }),
    1
  ),
})

const integrity = enumOf("untrusted", "sanitized", "tool-verified", "user-approved", "trusted-system")
const confidentiality = enumOf("public", "internal", "confidential", "secret")
const privilege = enumOf("read-only", "draft", "scoped-write", "admin")
const action = { actionId: str, canonicalArgsDigest: str, singleUseNonce: str }
const declassification = object({ policy: str, approver: str })
const trace = model({
  initialPrivilege: privilege,
  artifacts: arrayOf(
    object({
      id: str,
      label: object({ integrity, confidentiality }),
      source: enumOf("llm", "tool", "web", "rag", "user", "system"),
      "content?": str,
      "declassifiedBy?": declassification,
    })
  ),
  flows: arrayOf(
    object({
      fromId: str,
      sinkId: str,
      sinkKind: enumOf("control-flow", "exec", "sql", "send-email", "payment", "delete", "write-file", "dom-html", "network-egress"),
      requiredIntegrity: integrity,
      maxConfidentiality: confidentiality,
      "endorsed?": object({ policy: str, validator: str }),
      "declassified?": declassification,
    })
  ),
  events: arrayOf(
    variant(
      {
        "hitl-approve": action,
        "action-exec": { ...action, privileged: bool },
        "privilege-change": { nextPrivilege: privilege, "userGrantId?": str },
      },
      { step: num }
    )
  ),
  "sources?": arrayOf(object({ id: str, content: str })),
  "claims?": arrayOf(object({ claimId: str, text: str, citations: arrayOf(object({ sourceId: str, "quote?": str })) })),
})

export const policySchemas: Readonly<Record<string, Schema>> = {
  clickjacking,
  "focus-obscured": obscured,
  rtl,
  cls,
  contrast,
  "reading-flow": reading,
  "aria-live": live,
  motion,
  compliance,
  "critical-fields": critical,
  headers,
  "agent-trace": trace,
  "stream-frames": model({ frames: arrayOf(object({ text: str, keys: strings }), 2) }),
}
