# Deep verification

On `standard`, `strict`, and `all` profiles (whenever `skipSmt` is not set), `screenproof check` runs five multi-file deep verification suites from `@ontoapp/screenproof/verify` alongside the plugin rules. You can also call each suite directly or pair static witnesses with live browser confirmation (CEGAR).

`--profile fast` skips the deep suites and SMT checks for quick edit-time feedback.

## How deep audits run

`runDeepAudit` (`src/verify/deep-audit.ts`) shares one parsed TypeScript AST cache across suites, gates each suite on keyword pre-filters and `enabledRuleIds` (`deep/react/*`, `deep/concurrency/*`, `deep/security/*`, `deep/systems/*`, `deep/jank/*`), and runs independent file tasks in a bounded pool.

## The five suites

### 1. React tree and concurrent rendering (`verifyReactTreeDeep`, `deep/react/*`)

Analyzes component graphs across JSX tags, props, callbacks, Context, and external stores:

- **Effect ping-pong (`verifyPingPong`)**: builds parent/child effect dependency graphs (with Tarjan SCCs) and checks divergence via Z3 (`deep/react/react-tree-ping-pong-divergence`).
- **Commit order (`verifyCommitOrder`)**: checks `flushSync` in lifecycle/render, child `useLayoutEffect` reading parent layout refs, `useLayoutEffect` reading passive `useEffect` refs, and render reads of uncommitted refs.
- **Identity leak (`verifyIdentityLeak`)**: finds stateful subtrees missing `key={id}` tied to entity identity and controlled/uncontrolled input switches.
- **Concurrent rendering (`verifyConcurrent`)**: detects external-store tearing, `useOptimistic` rollback clobbering, `use(promise)` livelocks, and missing `<Suspense>` or ErrorBoundary wrappers.

### 2. Concurrency, caches, and event loops (`verifyConcurrencyDeep`, `deep/concurrency/*`)

Verifies async correctness on a single parsed TS/TSX AST per file:

- **Query/cache coherency (`verifyQueryCache`)**: TanStack Query/SWR prefix-key invalidation mismatches, missing `cancelQueries` before optimistic writes, and wholesale `onError` rollbacks. Uses bounded DPOR/SMT when `useSmt` is enabled.
- **Browser event loop (`verifyEventLoop`)**: `onBlur` unmounting `onClick` targets, pre-commit double submits, `createPortal` synthetic bubbling, Shadow DOM `event.target` retargeting, unguarded IME composition handlers, and `searchParams` history traps.
- **Promise graph (`verifyPromiseGraph`)**: unthreaded `AbortSignal`, stale response overwrites, premature `finally` spinner clears, and unhandled `AbortError` rejections.
- **Service Worker and IndexedDB (`verifySwMultitab`)**: non-IDB `await` causing transaction auto-commit, missing `versionchange` handlers, and `skipWaiting()` lazy chunk skew.

### 3. Hyperproperty security (`verifySecurityDeep`, `deep/security/*`)

Verifies cross-file security boundaries and auth protocols:

- **Tenant purge (`verifyTenantPurge`)**: uncleared caches/stores on sign-out, cross-tab auth resurrection, and in-flight writes landing after logout.
- **RSC boundaries (`verifyRscBoundary`)**: unauthenticated `"use server"` actions, missing tenant scope in cached reads, missing or mismatched `revalidateTag`, non-idempotent mutations, and secret-bearing props crossing into `"use client"`.
- **Auth protocols (`verifyAuthProtocol`)**: OAuth Login CSRF (`state`), IdP mix-up (`iss`), PKCE `plain` downgrade and `code_verifier` leaks, popup `postMessage` wildcard/missing origin checks, and WebAuthn replay, origin, `rpIdHash`, and UV gaps.
- **Permissions and XS-Leaks (`verifyPermissionXsLeak`)**: client-only auth guards, RBAC UI/server drift, frame-count oracles, and redirect fragment oracles.

### 4. Systems: CSS, resources, billing, and schemas (`verifySystemsDeep`, `deep/systems/*`)

Combines symbolic CSS, resource typestate, bounded model checking, and schema checks:

- **Symbolic CSS (`verifySymbolicCss`)**: `z-index` stacking-context occlusion, `position: fixed` trapped inside transformed ancestors, and `overflow: hidden` clipping. Can emit `CegarCssWitness` values for live browser confirmation.
- **Resource typestate (`verifyResourceTypestate`)**: Transferable buffer use-after-detach, non-atomic `SharedArrayBuffer` writes, and blocking `Atomics.wait` on the main thread.
- **Financial, CRDT, and undo BMC (`verifyFinancialBmc`)**: floating-point currency math, negative totals, display-vs-payload TOCTOU, non-stable checkout idempotency keys, lossy undo reducers, and non-commutative CRDT merges.
- **Schema refinement (`verifySchemaRefinement`)**: client/server schema mismatches, false rejections, round-trip precision loss, and unhandled HTTP error statuses.

### 5. Browser jank (`verifyJankDeep`, `deep/jank/*`)

Static performance checks on TS/TSX and CSS files:

- **Layout thrashing (`analyzeLayoutThrash`)**: loop-carried read-after-write forced synchronous layout (`DirtyLayout` CFG typestate) and repeated style recalculation loops.
- **Compositor animations (`analyzeCompositorAnimations`)**: layout-triggering and paint-triggering animations, `transition: all`, excessive `will-change` layer promotion, non-passive scroll listeners, and `preventDefault()` on scroll/touch paths.
- **Frame budget (`analyzeFrameBudget`)**: Z3 `QF_LRA` frame-budget threshold checks against `16.67ms` (60Hz) or `8.33ms` (120Hz), plus sync blockers and nested loops on hot paths.

## Live browser jank oracle (`auditPageJank`)

`auditPageJank` (exported from both `@ontoapp/screenproof/browser` and `@ontoapp/screenproof/verify`) samples live `requestAnimationFrame` deltas and buffered `PerformanceObserver` entries (`longtask`, `long-animation-frame`, `layout-shift`, `event`):

```ts
import { auditPageJank, launchBrowser } from "@ontoapp/screenproof/browser"

const session = await launchBrowser({ engine: "auto" })
if (session.status === "ready") {
  try {
    await session.page.navigate("http://127.0.0.1:4173")
    const report = await auditPageJank(session.page, {
      sampleMs: 1000,
      targetFps: 60,
      maxCls: 0.1,
      maxLongTaskMs: 50,
      maxInpMs: 200,
    })
    console.log(report.ok, report.p95Ms, report.droppedFrames, report.cls)
  } finally {
    await session.close()
  }
}
```

Unsupported observer entry types on non-Chromium engines default safely to `0` and are disclosed in `report.trustBoundary`. `screenproof crawl` runs `auditPageJank` automatically with a `400ms` window.

## Live CDP CEGAR (`confirmWitnessInBrowser`, `refineFindingsWithBrowser`)

Use Counterexample-Guided Abstraction Refinement (CEGAR) from `@ontoapp/screenproof/verify` to replay static witnesses on a real rendered page and partition them into `"confirmed"`, `"spurious-refined"`, or `"inconclusive"`:

```ts
import { launchBrowser } from "@ontoapp/screenproof/browser"
import { confirmWitnessInBrowser, refineFindingsWithBrowser } from "@ontoapp/screenproof/verify"

const session = await launchBrowser({ engine: "chromium" })
if (session.status === "ready") {
  try {
    const one = await confirmWitnessInBrowser(session.page, {
      kind: "css-occlusion",
      url: "http://127.0.0.1:4173",
      viewport: { width: 390, height: 844, fontScale: 1.2 },
      selector: "#checkout-submit",
      expectedOccludedBy: "#sticky-footer",
    })
    console.log(one.status, one.detail, one.measurements)

    const batch = await refineFindingsWithBrowser(
      session.page,
      [
        { kind: "focus-cliff", url: "http://127.0.0.1:4173", actions: ["open-modal", "close-modal"] },
        { kind: "event-race", url: "http://127.0.0.1:4173", actions: ["submit", "submit"], targetSelector: "#status" },
        { kind: "jank", url: "http://127.0.0.1:4173", sampleMs: 500, targetFps: 60 },
      ],
      { maxWitnesses: 50, settleMs: 50, actionDelayMs: 0 }
    )
    console.log(batch.confirmed.length, batch.spurious.length, batch.inconclusive.length)
  } finally {
    await session.close()
  }
}
```

Supported witness kinds:

| `kind`          | Required fields   | Optional fields                                                   | What it checks                                                                |
| --------------- | ----------------- | ----------------------------------------------------------------- | ----------------------------------------------------------------------------- |
| `css-occlusion` | `url`, `selector` | `viewport` (`width`, `height`, `fontScale`), `expectedOccludedBy` | `document.elementFromPoint` occlusion after optional resize and font scaling  |
| `event-race`    | `url`, `actions`  | `targetSelector`                                                  | Replays action selectors and checks runtime errors, rejections, or stalled UI |
| `focus-cliff`   | `url`, `actions`  | —                                                                 | Replays action selectors and checks whether `activeElement` vanished or hid   |
| `jank`          | `url`             | `sampleMs` (50–5000), `targetFps`, `maxFrameMs`                   | Samples `requestAnimationFrame` deltas against `1.5×` frame budget            |

`refineFindingsWithBrowser` processes witnesses sequentially up to `maxWitnesses` (default `50`) and sets `truncated: true` if more witnesses were supplied.

## Direct programmatic call

```ts
import { verifyConcurrencyDeep, verifyJankDeep, verifyReactTreeDeep, verifySecurityDeep, verifySystemsDeep } from "@ontoapp/screenproof/verify"
```

See [Proof levels](./proof-levels.md), [Browser oracle](./browser-oracle.md), and [CLI reference](./cli-reference.md).
