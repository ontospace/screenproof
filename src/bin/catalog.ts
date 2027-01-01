// Complete CLI rule catalog covering all 50 built-in plugin rules plus all jsx-audit, deep/*, effect/*, prove/*, and browser/* codes.
import type { PresetName, RuleCategory, RuleSeverity } from "../kernel/types"
import { ALL_BUILTIN_PLUGINS } from "../plugins/index"
import type { ProofLevel } from "../receipt"
import { EXTRA_CATALOG_ENTRIES } from "./catalog-extra"
import { isCatalogRuleInPresets } from "./presets-map"

/** Static rule metadata exposed by `screenproof rules`, `screenproof explain`, SARIF, and pretty help hints. */
export interface RuleCatalogEntry {
  readonly id: string
  readonly pack: string
  readonly title: string
  readonly category: RuleCategory
  readonly preset: PresetName
  readonly defaultSeverity: RuleSeverity
  readonly proofLevel: ProofLevel
  readonly trustBoundary: string
  readonly needs: readonly string[]
  readonly summary: string
  readonly remediation: string
}

const RULE_REMEDIATION: Readonly<Record<string, string>> = {
  "core/statechart": 'Add missing transitions/recovery paths for flagged dead-ends or unreachable nodes (e.g., `on: { RETRY: "loading" }`).',
  "core/layout-overlap": "Adjust constraint bounds or add flex/grid spacing so sibling control rectangles never intersect.",
  "core/view-soundness": "Ensure every rendered interactive trigger maps to a valid statechart event in that state.",
  "core/focus-trap": "Restore focus to the opener on close and keep Tab/Shift+Tab cycling inside the active dialog.",
  "core/algebra-laws": "Fix the reducer/formatter so declared roundtrip, idempotency, or commutativity laws hold for all inputs.",
  "core/session-types": "Align client/server message sequences with the declared session protocol branches.",
  "core/routing": "Resolve ambiguous, shadowed, or dead-end route patterns so every declared URL resolves uniquely.",
  "core/i18n-cldr": "Add missing locale keys and required plural categories (`zero`/`one`/`two`/`few`/`many`/`other`).",
  "core/timing-dbm": "Adjust timer guard bounds so debounce/retry/timeout state transitions cannot deadlock or race.",
  "core/plasticity": "Ensure the UI model preserves declared invariants under viewport and device-class resizing.",
  "core/postmessage-sandbox":
    'Validate `event.origin` against an exact origin allowlist (e.g. `new URL(event.origin).origin === "https://app.example.com"` or `ALLOWED_ORIGINS.has(event.origin)`), not `.includes()`/`.startsWith()`, and pass an explicit `targetOrigin` instead of `"*"` to `postMessage`.',
  "core/proto-clobber": "Reject `__proto__`, `constructor`, and `prototype` keys or use `Object.create(null)` / `Map` for untrusted keys.",
  "core/sanitizer-safety": "Sanitize untrusted HTML with an allowlist sanitizer at the sink right before DOM insertion.",
  "core/hydration-proof": "Avoid non-deterministic `Date.now()` / `Math.random()` / locale output during SSR initial render.",
  "core/signal-proof": "Break cyclic derived-signal dependencies or move side effects out of computed getters.",
  "core/streaming-crash-free": "Guard partial/malformed SSE/JSON stream chunks with defensive parsing and fallback UI.",
  "core/storage-lenses": "Preserve lossless get/set roundtrip behavior in storage codecs and handle schema migrations.",
  "react/lost-updates": "Before: `setCount(count + 1)` -> After: `setCount((prev) => prev + 1)` so batched updates compose safely.",
  "react/async-unmount-race": "Pass an `AbortController` signal to `fetch` and abort (or check an `active` flag) in the effect cleanup.",
  "react/strict-mode-idempotency": "Return a cleanup function from `useEffect` that removes listeners, timers, or subscriptions registered inside.",
  "react/effect-termination": "Remove self-updating dependencies from `useEffect` or derive the state during render instead.",
  "react/ref-purity": "Do not read or mutate `ref.current` during render; move mutations into effects or event handlers.",
  "react/sync-external-store-stability": "Return a cached/referentially stable snapshot from `useSyncExternalStore`'s `getSnapshot`.",
  "react/provider-key-composition": "Wrap consumers in the required Context Provider or pass a stable `key` on identity boundaries.",
  "a11y/text-expansion": "Allow labels/buttons to grow 30-40% without clipping or fixed pixel widths for localization.",
  "a11y/reflow": "Ensure content reflows cleanly at 320px width without horizontal scrolling or clipped controls.",
  "a11y/focus-not-obscured": "Add `scroll-padding-top` matching sticky/fixed header height so focused items stay visible.",
  "a11y/contrast": "Adjust foreground/background colors to meet WCAG AA (>= 4.5:1 normal text, >= 3:1 large text).",
  "a11y/reading-flow": "Align DOM source order with visual CSS flex/grid/absolute ordering for logical tab traversal.",
  "a11y/aria-live-anti-storm": "Throttle or debounce rapid updates inside `aria-live` regions so screen readers are not flooded.",
  "a11y/motion-flash": "Keep flashing animations below 3 flashes/sec and respect `@media (prefers-reduced-motion: reduce)`.",
  "a11y/rtl-bidi": "Replace physical `margin-left`/`padding-right` with logical `margin-inline-start`/`padding-inline-end`.",
  "security/incontext-clickjacking": "Set `frame-ancestors 'none'` in CSP and `X-Frame-Options: DENY` on sensitive routes.",
  "security/pii-taint": "Strip or redact PII fields before logging, sending to analytics, or persisting in client storage.",
  "security/xs-leak-headers": "Send COOP (`same-origin`), CORP (`same-origin`), and `X-Content-Type-Options: nosniff` on sensitive endpoints.",
  "security/trusted-types": "Enable `require-trusted-types-for 'script'` and route HTML sinks through a named Trusted Types policy.",
  "security/ocap": "Narrow module/action capabilities to the minimum required origins, storage keys, and permissions.",
  "security/css-exfil": "Disallow dynamic untrusted values in CSS `url()` or attribute-selector rules.",
  "compliance/consent-cancel-symmetry": "Make rejecting/canceling take the same number of clicks as accepting/subscribing.",
  "compliance/prominence-parity": "Give accept and reject consent buttons comparable visual contrast, size, and placement.",
  "compliance/pre-consent-silence": "Gate analytics/tracking network calls behind explicit prior user consent.",
  "compliance/zero-drip-pricing": "Display mandatory fees and total price upfront before checkout confirmation.",
  "compliance/critical-field-non-clipping": "Prevent truncation/clipping of legal, price, quantity, and consent summary fields.",
  "agentic/dual-lattice-ifc": "Do not flow untrusted tool/web data into privileged tool invocations without sanitization or approval.",
  "agentic/hitl-toctou": "Bind human approval tokens to the exact canonical action payload hash and revalidate before executing.",
  "agentic/monotonic-privilege": "Ensure agent sub-delegations never widen permissions beyond the parent grant.",
  "agentic/citation-grounding": "Verify every cited claim references a retrieved source ID present in the current context.",
  "performance/cls-zero": "Reserve explicit `width`/`height` or `aspect-ratio` on media and async containers to prevent shifts.",
  "performance/streaming-monotonicity": "Append or monotonically refine streamed UI states without regressing completed content.",
  "performance/dom-cardinality": "Virtualize long lists (> 1,000 rows) to keep rendered DOM node counts bounded.",
}

const inferNeeds = (pack: string, proofLevel: ProofLevel, declared: readonly string[]): readonly string[] => {
  if (declared.length > 0) return declared
  if (proofLevel === "smt-proved") return ["smt"]
  if (proofLevel === "interval-proved") return ["interval"]
  if (proofLevel === "model-checked") return ["model-checker"]
  if (proofLevel === "oracle-checked" && pack === "browser") return ["browser"]
  return ["ast"]
}

const stripMilestonePrefix = (title: string): string => title.replace(/^P\d+\s+/, "")

const PLUGIN_CATALOG: readonly RuleCatalogEntry[] = ALL_BUILTIN_PLUGINS.flatMap((plugin) => {
  const pack = plugin.name.replace(/^@ontoapp\/screenproof\//, "")
  return plugin.rules.map((rule) => {
    const title = stripMilestonePrefix(rule.title)
    return {
      id: rule.id,
      pack,
      title,
      category: rule.category,
      preset: rule.preset,
      defaultSeverity: rule.defaultSeverity,
      proofLevel: rule.proofLevel,
      trustBoundary: rule.trustBoundary,
      needs: inferNeeds(pack, rule.proofLevel, rule.needs),
      summary: title,
      remediation: RULE_REMEDIATION[rule.id] ?? `Resolve the ${title.toLowerCase()} violation and re-run \`screenproof check\`.`,
    }
  })
})

const dedupeCatalog = (entries: readonly RuleCatalogEntry[]): readonly RuleCatalogEntry[] => {
  const seen = new Set<string>()
  const out: RuleCatalogEntry[] = []
  for (const entry of entries) {
    if (seen.has(entry.id)) continue
    seen.add(entry.id)
    out.push(entry)
  }
  return out
}

/** Complete rule catalog covering all built-in plugins and all emitted verifier codes. */
export const RULE_CATALOG: readonly RuleCatalogEntry[] = dedupeCatalog([...PLUGIN_CATALOG, ...EXTRA_CATALOG_ENTRIES])

const RULE_MAP = new Map<string, RuleCatalogEntry>(RULE_CATALOG.map((r) => [r.id, r]))

/** Look up a rule entry by exact ID. */
export const findRuleById = (ruleId: string): RuleCatalogEntry | undefined => RULE_MAP.get(ruleId)

/** Filter rule entries matching a single named preset. */
export const filterRulesByPreset = (preset: PresetName): readonly RuleCatalogEntry[] =>
  preset === "all" ? RULE_CATALOG : RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set([preset])))

/** Filter rule entries matching a CLI profile (`fast`, `standard`, `strict`, `all`). */
export const filterRulesByProfile = (profile: "fast" | "standard" | "strict" | "all"): readonly RuleCatalogEntry[] => {
  if (profile === "all") return RULE_CATALOG
  if (profile === "strict") return RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set(["strict"])))
  if (profile === "fast") return RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set(["recommended"])) && !r.needs.includes("bayleaf") && !r.needs.includes("smt"))
  return RULE_CATALOG.filter((r) => isCatalogRuleInPresets(r, new Set(["recommended"])))
}
