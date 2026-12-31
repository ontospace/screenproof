<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="./assets/logo-dark.png" />
    <source media="(prefers-color-scheme: light)" srcset="./assets/logo-light.png" />
    <img alt="@ontoapp/screenproof" src="./assets/logo-light.png" width="276" height="72" />
  </picture>
</p>

<h3 align="center">Formal verification for TypeScript UIs.</h3>

<p align="center">
  Prove UI invariants with SMT solving, model checking, and static analysis, and catch the correctness, layout, security, and accessibility bugs your tests miss across React, Expo, Effect UI, Exact, and plain TypeScript.
</p>

```sh
bunx screenproof check src/
```

```text
Screenproof FAIL: src/ (11 claim(s), 3 finding(s))
  ...
  ERROR core/postmessage-sandbox (EmbedBridge.tsx:2): postMessage() uses wildcard targetOrigin "*". Specify an exact origin.
  ERROR react/lost-updates (CartButton.tsx:4): Direct update "setCount(count + 1)" risks lost updates under React batching; use functional updater "setCount((prev) => ...)".
  ERROR react/async-unmount-race (ProfileCard.tsx:4): Async useEffect updates state without an AbortController or cancelled flag; guard against post-unmount races.
```

## Install

```sh
bun add -d @ontoapp/screenproof
```

Or with npm:

```sh
npm install -D @ontoapp/screenproof
```

Requires Node `>= 22.5.0` or Bun `>= 1.4.0`. Framework and solver packages (`react`, `react-native`, `effect`, `eslint`, `@ontoapp/bayleaf`, `typescript`, `@anomaly/tear`) are optional peer dependencies. Install only the ones your project uses.

## Quick start

Run Screenproof directly on an existing codebase without a config file:

```sh
# Check source files for UI bugs
bunx screenproof check src/

# Crawl a running dev server for live layout, contrast, occlusion, and focus bugs
bunx screenproof crawl http://localhost:3000

# Formally verify pure UI state machines with Bayleaf and Z3
bunx screenproof prove src/

# Fuzz a UI machine with random message sequences
bunx screenproof fuzz src/machine.ts

# Create a screenproof.config.json file
bunx screenproof init
```

With npm, replace `bunx` with `npx`.

### Pair with ESLint or Oxlint

Screenproof works best when paired with `@ontoapp/screenproof/eslint`. Installing `@ontoapp/screenproof/eslint` alone does **not** run Screenproof's full formal verification engines — it adds fast, syntax-level checks inside your editor and linter, while `screenproof check`, `screenproof prove`, and `screenproof crawl` run the solver, model-checking, automata, data-flow, and browser engines.

```ts
import { withScreenproof } from "@ontoapp/screenproof/eslint"

export default withScreenproof({
  // your existing ESLint 9 flat config or Oxlint config
})
```

See [ESLint and Oxlint](./docs/eslint-and-oxlint.md) for preset options.

## How formal verification of UI works

Linters inspect one syntax pattern at a time. Unit and E2E tests check a handful of click paths, viewport widths, and timings. Real frontend failures hide in the combinations tests miss: a 347px viewport where a sticky bar hides a focused button, an `event.origin` regex fooled by `https://app.example.evil.com`, an async fetch resolving after unmount, or a modal focus loop with no Escape path.

Formal verification extracts a mathematical model from your code, checks **every** reachable state, input, or numeric range inside that model, and returns a concrete counterexample (a failing input, state trace, spoofed origin, or viewport width) when a property breaks:

1. **Extract a model** from TypeScript/TSX ASTs, reducers, routes, CSS tokens/keyframes, locale catalogs, and optional JSON specs.
2. **Verify every modeled case** using the right mathematical engine for the property.
3. **Return a proof or counterexample** recorded in a `VerificationReceipt` with an exact [proof level](./docs/proof-levels.md).

| UI problem                            | Technique                                    | What it proves                                                                                          |
| ------------------------------------- | -------------------------------------------- | ------------------------------------------------------------------------------------------------------- |
| State invariants & migrations         | SMT / Dafny solving (Bayleaf + Z3)           | Every `update(state, msg)` keeps your invariant true; storage `up`/`down` migrations round-trip         |
| Flows, routes, focus & protocols      | Exhaustive model checking (BFS, Tarjan SCC)  | No unreachable screens, dead ends, focus traps, shadowed routes, or protocol deadlocks                  |
| `postMessage`, retries & timers       | Finite & timed automata (NFA→DFA, DBM zones) | `event.origin` guards block spoofed origins; retries and debounces meet bounds without Zeno loops       |
| Contrast, opacity & responsive bounds | Interval arithmetic & `QF_LRA`               | Contrast ratios, clickjacking opacity, and layout bounds hold across full intervals and viewport widths |
| Taint, XSS, oCap & React effects      | Inter-procedural static analysis             | PII stays out of logs/URLs, HTML sinks require sanitization, globals stay confined, hooks stay safe     |

### What formal verification cannot prove

Static proofs do not execute Blink, WebKit, or Gecko's CSS layout engine, inspect remote third-party APIs, or judge whether product copy is deceptive. Every Screenproof run reports those gaps in `receipt.trustBoundary`. Pair `screenproof check` and `screenproof prove` with `screenproof crawl` (real rendered pixels and DOM geometry) and `@ontoapp/screenproof/eslint` (instant editor squiggles).

### Multi-file proofs beyond linters

On standard, strict, and full profiles, Screenproof also runs five deep verification suites that extract models straight from your TypeScript, TSX, and CSS:

- **Cross-component React lifecycle (`@ontoapp/screenproof/verify`)**: infinite parent/child effect ping-pong loops across props/callbacks/Context/Zustand, bottom-up `useLayoutEffect` ref-read races, missing `key={id}` state leaks across multi-level component trees, external-store tearing under `startTransition`, `useOptimistic` rollback clobbering, and `use(promise)` Suspense livelocks.
- **Async races, caches, and browser event loops**: TanStack Query/SWR prefix-key invalidation gaps and `onError` snapshot rollbacks that erase concurrent mutations, `blur` unmounting `onClick` targets, pre-commit double submits, `createPortal` synthetic bubbling, Shadow DOM `e.target` retargeting, unguarded IME input rewrites, stale async overwrites, premature `finally` spinner clears, IndexedDB auto-commit across non-IDB `await`s, and Service Worker `skipWaiting()` chunk skew.
- **Hyperproperty security and boundaries**: tenant-switch and logout state-purge leaks across stores/caches/in-flight requests, RSC `revalidateTag` completeness gaps and unauthenticated `"use server"` mutations, OAuth/PKCE/WebAuthn protocol flaws (Login CSRF, IdP mix-up, popup hijack), and SSR over-fetches before client-only auth guards.
- **Symbolic CSS, browser resources, billing, and form refinement**: stacking-context occlusion and `overflow: hidden` clipping solved over continuous `(vw, vh, fontScale)`, resource leaks across `await`-throw paths and Transferable use-after-detach, negative totals / display-vs-payload TOCTOU / regenerated idempotency keys, and Zod/JSON-Schema edit round-trip loss (`null` coerced to `""`).
- **Browser jank and CEGAR**: loop-carried forced synchronous reflow (`DirtyLayout` CFG typestate), non-compositor layout animations, Z3 `QF_LRA` worst-case frame-budget thresholds (`N*` items past `16.67ms`), live CDP `auditPageJank`, and `confirmWitnessInBrowser` to replay static counterexamples on real pixels.

## What bugs it can find

### React and rendering

- Batched state updates that overwrite each other (`setCount(count + 1)` instead of `setCount(c => c + 1)`)
- Async `useEffect` callbacks that update state after unmount
- Missing or broken cleanup when StrictMode double-mounts an effect
- Effects that trigger themselves in an infinite loop
- `useRef.current` reads or writes during render
- `useSyncExternalStore` snapshots that return new object references on every read
- Unstable list keys and missing Context providers
- SSR/CSR hydration mismatches and invalid HTML nesting
- Cyclic or glitchy reactive signal graphs

### Navigation, focus, and user flows

- Unreachable screens, dead-end flows, and error states with no exit or retry path
- Keyboard focus traps inside modals and lost focus after an active element unmounts
- Shadowed routes, broken route round-trips, and missing auth guards
- Conflicting async races across HTTP responses, WebSocket messages, timers, and browser tabs
- Async session protocol deadlocks and orphaned messages
- Timing bugs in debounces, timeouts, and polling loops
- Behavior differences between web and mobile versions of the same flow

### Layout, mobile, and localization

- Overlapping or clipped elements and horizontal overflow across viewport sizes
- Controls covered by sticky headers, footers, or overlays
- Mobile touch targets smaller than `44pt` on iOS or `48dp` on Android
- Safe-area and keyboard occlusion issues on Expo and React Native
- Missing locale keys, broken CLDR plural rules, mismatched `{placeholders}`, and unsafe BiDi overrides

### Security and state integrity

- Unsanitized HTML sinks and `javascript:` URLs
- `postMessage` handlers that don't check `event.origin`
- `iframe` sandboxes combining `allow-scripts` and `allow-same-origin`
- Prototype pollution and DOM clobbering patterns
- Lossy `localStorage` or IndexedDB schema migrations that fail round-trip checks
- Broken undo/redo, optimistic rollback, filter/sort/pagination conservation, or floating-point currency math
- Unchecked partial JSON shapes during streaming and SSE responses that ignore aborts

## Policies

Screenproof splits rules into two groups:

- **Default (`recommended`)**: universal correctness bugs enabled by default (`core` and `react`).
- **Opt-in policies**: stricter rules you enable explicitly (`a11yStrict`, `securityStrict`, `compliance`, `agentic`, and `performance`).

Enable policy presets and turn individual rules `"off"`, `"warn"`, or `"error"` in `screenproof.config.json`:

```json
{
  "extends": ["recommended", "a11yStrict", "securityStrict"],
  "rules": {
    "a11y/motion-flash": "warn",
    "react/ref-purity": "off"
  }
}
```

You can also write custom rules with `definePlugin` and `defineRule`. See [Config and presets](./docs/config-and-presets.md) and [Plugins and rules](./docs/plugins-and-rules.md).

### Preset summary

| Preset           | Enabled by default | Focus                                                      |
| ---------------- | ------------------ | ---------------------------------------------------------- |
| `recommended`    | Yes                | Core correctness and React rules                           |
| `a11yStrict`     | No                 | Contrast, zoom reflow, focus clearance, motion, RTL        |
| `securityStrict` | No                 | Clickjacking, PII taint, headers, Trusted Types, CSS exfil |
| `compliance`     | No                 | Consent symmetry, pricing transparency, legal field sizing |
| `agentic`        | No                 | AI tool-call boundaries, approval binding, grounding       |
| `performance`    | No                 | Layout shift, streaming stability, DOM size budgets        |
| `all`            | No                 | Turns on every built-in pack                               |

### Core rules (`recommended`)

| Rule                        | Default | What it checks                                                                           |
| --------------------------- | ------- | ---------------------------------------------------------------------------------------- |
| `core/statechart`           | `error` | Unreachable states, ambiguous transitions, dead ends, and unrecoverable error states     |
| `core/layout-overlap`       | `error` | Overlapping boxes and elements escaping container bounds                                 |
| `core/view-soundness`       | `error` | Views that miss reachable states or reference impossible states                          |
| `core/focus-trap`           | `error` | Keyboard traps, missing focus restoration, and focus lost on unmount                     |
| `core/algebra-laws`         | `error` | Idempotence, undo/redo, CRDT merge, collection filter/sort/page, and currency math laws  |
| `core/session-types`        | `error` | Deadlocks, orphaned messages, and role mismatches in client/server protocols             |
| `core/routing`              | `error` | Duplicate or shadowed routes, round-trip parsing, and auth guard coverage                |
| `core/i18n-cldr`            | `error` | Missing translation keys, CLDR plurals, placeholder parity, raw HTML, and BiDi overrides |
| `core/timing-dbm`           | `error` | Deadlocks and missed deadlines in timed transitions like debounces and retries           |
| `core/plasticity`           | `error` | Behavioral parity across web and mobile versions of the same flow                        |
| `core/postmessage-sandbox`  | `error` | Missing `event.origin` checks, unsafe `iframe` sandboxes, and OAuth redirect flaws       |
| `core/proto-clobber`        | `error` | Prototype pollution writes and DOM clobbering globals                                    |
| `core/sanitizer-safety`     | `error` | HTML and URL sinks reached without passing through a sanitizer                           |
| `core/hydration-proof`      | `error` | SSR/CSR hydration mismatches and invalid HTML element nesting                            |
| `core/signal-proof`         | `error` | Dependency cycles, update glitches, and side effects inside computed signals             |
| `core/streaming-crash-free` | `error` | Unsafe access to partial streamed JSON and SSE aborts that keep mutating state           |
| `core/storage-lenses`       | `error` | Round-trip failures in `localStorage` and IndexedDB schema migrations                    |

### React rules (`recommended`)

| Rule                                  | Default | What it checks                                                               |
| ------------------------------------- | ------- | ---------------------------------------------------------------------------- |
| `react/lost-updates`                  | `error` | Batched `setState` calls that read stale state instead of using an updater   |
| `react/async-unmount-race`            | `error` | Async `useEffect` callbacks that update state without unmount or abort guard |
| `react/strict-mode-idempotency`       | `error` | Effect setups that leak timers, listeners, or subscriptions on double-mount  |
| `react/effect-termination`            | `error` | `useEffect` hooks that trigger their own dependencies in a loop              |
| `react/ref-purity`                    | `warn`  | Reading or mutating `useRef.current` directly during render                  |
| `react/sync-external-store-stability` | `error` | Unstable `useSyncExternalStore` snapshots and missing SSR snapshot functions |
| `react/provider-key-composition`      | `error` | Unstable list keys and components missing required Context providers         |

### Accessibility policy (`a11yStrict`)

| Rule                        | Default | What it checks                                                                 |
| --------------------------- | ------- | ------------------------------------------------------------------------------ |
| `a11y/text-expansion`       | `error` | Clipping or overflow when translated text expands by 40%                       |
| `a11y/reflow`               | `error` | Horizontal scroll or broken layout at 320px width and 400% zoom                |
| `a11y/focus-not-obscured`   | `error` | Focused controls hidden behind sticky headers, footers, or floating bars       |
| `a11y/contrast`             | `error` | WCAG 2.1/2.2 contrast (default), opt-in APCA, and color-only status indicators |
| `a11y/reading-flow`         | `error` | Mismatches between visual reading order, DOM order, and keyboard tab order     |
| `a11y/aria-live-anti-storm` | `error` | Unmounted live regions and rapid repeated announcements that flood readers     |
| `a11y/motion-flash`         | `error` | Flashes above 3 Hz and animations that ignore `prefers-reduced-motion`         |
| `a11y/rtl-bidi`             | `error` | Directional CSS properties that break mirroring under `dir="rtl"`              |

### Security policy (`securityStrict`)

| Rule                              | Default | What it checks                                                                 |
| --------------------------------- | ------- | ------------------------------------------------------------------------------ |
| `security/incontext-clickjacking` | `error` | Transparent overlays and click targets vulnerable to clickjacking              |
| `security/pii-taint`              | `error` | PII or secrets flowing into logs, URLs, analytics, or unguarded storage        |
| `security/xs-leak-headers`        | `error` | Missing `COOP`, `CORP`, `frame-ancestors`, or `nosniff` response headers       |
| `security/trusted-types`          | `error` | Missing Trusted Types CSP directives and raw DOM injection sinks               |
| `security/ocap`                   | `error` | Untrusted modules accessing ambient browser globals like `fetch` or `document` |
| `security/css-exfil`              | `error` | CSS attribute selectors paired with external `url()` or `@import` calls        |

### Compliance policy (`compliance`)

| Rule                                     | Default | What it checks                                                                  |
| ---------------------------------------- | ------- | ------------------------------------------------------------------------------- |
| `compliance/consent-cancel-symmetry`     | `error` | Cancellation or opt-out paths that take more steps than signup or consent       |
| `compliance/prominence-parity`           | `error` | Accept buttons made more prominent in size or contrast than reject buttons      |
| `compliance/pre-consent-silence`         | `error` | Tracking requests or non-essential cookies fired before the user grants consent |
| `compliance/zero-drip-pricing`           | `error` | Mandatory fees added late in checkout instead of shown upfront                  |
| `compliance/critical-field-non-clipping` | `error` | Prices, fees, legal terms, or consent text clipped or truncated on screen       |

### Agentic UI policy (`agentic`)

| Rule                          | Default | What it checks                                                               |
| ----------------------------- | ------- | ---------------------------------------------------------------------------- |
| `agentic/dual-lattice-ifc`    | `error` | Untrusted model or tool output flowing directly into sensitive actions       |
| `agentic/hitl-toctou`         | `error` | Approved tool calls whose arguments change between approval and execution    |
| `agentic/monotonic-privilege` | `error` | Agent flows that gain permissions without an explicit user grant             |
| `agentic/citation-grounding`  | `error` | Claims or citations shown to users without matching retrieved source records |

### Performance policy (`performance`)

| Rule                                 | Default | What it checks                                                          |
| ------------------------------------ | ------- | ----------------------------------------------------------------------- |
| `performance/cls-zero`               | `error` | Layout shifts and images or embeds without explicit width and height    |
| `performance/streaming-monotonicity` | `error` | Streamed output that reorders or removes previously rendered items      |
| `performance/dom-cardinality`        | `error` | Unvirtualized lists and nested render loops that blow up DOM node count |

## Docs

- [Getting started](./docs/getting-started.md)
- [Config and presets](./docs/config-and-presets.md)
- [Plugins and rules](./docs/plugins-and-rules.md)
- [CLI reference](./docs/cli-reference.md)
- [Browser oracle](./docs/browser-oracle.md)
- [ESLint and Oxlint](./docs/eslint-and-oxlint.md)
- [React](./docs/react.md)
- [Expo and React Native](./docs/expo.md)
- [Effect UI](./docs/effect-ui.md)
- [Exact contracts](./docs/exact.md)
- [Proof levels](./docs/proof-levels.md)
- [CI and release](./docs/ci-and-release.md)
- [AGENTS.md](./AGENTS.md)

## License

MIT. See [LICENSE](./LICENSE).
