import { describe, expect, test } from "bun:test"
import { verifyEffectUi } from "../src/effect/ui-verifier"
import { compileExactContract } from "../src/exact/index"
import { verifyEffectSpecWithBayleaf } from "../src/frameworks/effect/compose"
import { extractExactMachinesFromSource, verifyExactContractWithBayleaf, verifyExactMachineWithBayleaf, verifyExactProductWithBayleaf } from "../src/frameworks/exact/compose"
import { exactFrameworkPlugin } from "../src/frameworks/exact/plugin"
import { detectExpoOfflineSyncInput, extractExpoDeepLinks, verifyExpoNavigationWithBayleaf, verifyExpoOfflineSyncWithBayleaf } from "../src/frameworks/expo/compose"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { createVcCache } from "../src/verify/cache"
import {
  verifyEffectCommandWithBayleaf,
  verifyEffectInfiniteWithBayleaf,
  verifyEffectQueryCacheKeyWithBayleaf,
  verifyEffectStreamWithBayleaf,
} from "../src/frameworks/effect/compose"

const GIBBERISH_RE = /DafnyDt!|poly!|\bv_\d+__|_module\.|\(define-fun|\$Is_|\$Heap|!val!|http:cmd\d/

const hasNativeBayleaf = findBayleafBinary() !== undefined
const describeProofs = hasNativeBayleaf ? describe : describe.skip

describe("framework-compose-multi (Effect, Expo, Exact)", () => {
  test("helpers detect Expo offline rollback and literal deep links", () => {
    const sync = detectExpoOfflineSyncInput("app/cart.tsx", `useMutation({ onError: (_e, _v, ctx) => { if (ctx?.prev) queryClient.setQueryData(["cart"], ctx.prev) } })`)
    expect(sync?.rollbackMode).toBe("wholesale")
    const links = extractExpoDeepLinks(`router.push("/orders/42"); router.replace("/profile?tab=1")`, 2)
    expect(links.map((l) => l.route)).toEqual(["/orders/42", "/profile"])
  })

  test("extractExactMachinesFromSource extracts real AST states and transitions instead of hardcoded stubs", async () => {
    const src = `
      export const init = () => ({ phase: "Draft" })
      export const update = (state: { phase: string }, msg: { type: string }) => {
        switch (msg.type) {
          case "SUBMIT":
            return [{ phase: "Submitting" }, SendRequest(1)]
          case "SAVED":
            return [{ phase: "Published" }, NoCmd]
          case "FAIL":
            return [{ phase: "Rejected" }, LogError(500)]
          default:
            return [state, NoCmd]
        }
      }
    `
    const extracted = await extractExactMachinesFromSource("src/editor.ts", src)
    expect(extracted).toHaveLength(1)
    expect(extracted[0]?.initial).toBe("Draft")
    expect(extracted[0]?.states).toEqual(["Draft", "Submitting", "Published", "Rejected"])
    expect(extracted[0]?.transitions.length).toBeGreaterThanOrEqual(3)
    expect(extracted[0]?.transitions.some((t) => t.event === "SUBMIT" && t.to === "Submitting" && t.emitsCmd === true)).toBe(true)
    expect(exactFrameworkPlugin.id).toBe("exact")
  })

  describeProofs("Effect Bayleaf kernel composition", () => {
    const cache = createVcCache()

    test("Command.Service proves and refutes switch, queue, drop, and exhaust", async () => {
      const switchOk = await verifyEffectCommandWithBayleaf({ id: "saveOk", concurrency: "switch", cancelsInFlight: true }, { backend: "native", cache })
      expect(switchOk.result.status).toBe("proved")
      expect(switchOk.result.ok).toBe(true)

      const switchBad = await verifyEffectCommandWithBayleaf({ id: "saveBad", concurrency: "switch", cancelsInFlight: false }, { backend: "native", cache })
      expect(switchBad.result.status).toBe("refuted")
      expect(switchBad.diagnostic?.message).toContain("older in-flight request")
      expect(switchBad.diagnostic?.message).not.toMatch(GIBBERISH_RE)

      const queueOk = await verifyEffectCommandWithBayleaf({ id: "qOk", concurrency: "queue", preservesOrder: true }, { backend: "native", cache })
      expect(queueOk.result.status).toBe("proved")

      const queueBad = await verifyEffectCommandWithBayleaf({ id: "qBad", concurrency: "queue", preservesOrder: false }, { backend: "native", cache })
      expect(queueBad.result.status).toBe("refuted")
      expect(queueBad.diagnostic?.message).toContain("FIFO")

      const dropOk = await verifyEffectCommandWithBayleaf({ id: "dOk", concurrency: "drop", tracksActiveFlight: true }, { backend: "native", cache })
      expect(dropOk.result.status).toBe("proved")

      const exhaustBad = await verifyEffectCommandWithBayleaf({ id: "eBad", concurrency: "exhaust", tracksActiveFlight: false }, { backend: "native", cache })
      expect(exhaustBad.result.status).toBe("refuted")
      expect(exhaustBad.diagnostic?.message).toContain("overlapping")
    }, 60_000)

    test("StreamService proves terminal Revoked absorption and refutes lifecycle bugs", async () => {
      const ok = await verifyEffectStreamWithBayleaf(
        { id: "liveOk", handlesDisconnectPause: true, handlesReconnect: true, handlesRevocationTerminal: true },
        { backend: "native", cache }
      )
      expect(ok.result.status).toBe("proved")

      const badRevoke = await verifyEffectStreamWithBayleaf(
        { id: "liveBadRevoke", handlesDisconnectPause: true, handlesReconnect: true, handlesRevocationTerminal: true, reconnectAfterRevocation: true },
        { backend: "native", cache }
      )
      expect(badRevoke.result.status).toBe("refuted")
      expect(badRevoke.diagnostic?.message).toContain("revocation")

      const badPause = await verifyEffectStreamWithBayleaf(
        { id: "liveBadPause", handlesDisconnectPause: false, handlesReconnect: true, handlesRevocationTerminal: true },
        { backend: "native", cache }
      )
      expect(badPause.result.status).toBe("refuted")
    }, 60_000)

    test("InfiniteService & QueryService prove epoch monotonicity and cache-key injectivity", async () => {
      const infOk = await verifyEffectInfiniteWithBayleaf(
        { id: "feedOk", kind: "infinite", cacheKey: (p) => ["feed", p.filter], resetsPageOnKeyChange: true, dedupesPages: true },
        { backend: "native", cache }
      )
      expect(infOk.result.status).toBe("proved")

      const infBad = await verifyEffectInfiniteWithBayleaf(
        { id: "feedBad", kind: "infinite", cacheKey: (p) => ["feed", p.filter], resetsPageOnKeyChange: false, dedupesPages: true },
        { backend: "native", cache }
      )
      expect(infBad.result.status).toBe("refuted")
      expect(infBad.diagnostic?.message).toContain("filter epoch")

      const infDup = await verifyEffectInfiniteWithBayleaf(
        { id: "feedDup", kind: "infinite", cacheKey: (p) => ["feed", p.filter], resetsPageOnKeyChange: true, dedupesPages: false },
        { backend: "native", cache }
      )
      expect(infDup.result.status).toBe("refuted")

      const keyOk = await verifyEffectQueryCacheKeyWithBayleaf(
        {
          id: "qKeyOk",
          kind: "query",
          cacheKey: (p) => ["user", p.org, p.id],
          paramSamples: [
            { org: "a", id: 1 },
            { org: "b", id: 1 },
            { org: "a", id: 2 },
          ],
        },
        { backend: "native", cache }
      )
      expect(keyOk?.result.status).toBe("proved")

      const keyBad = await verifyEffectQueryCacheKeyWithBayleaf(
        {
          id: "qKeyBad",
          kind: "query",
          cacheKey: (p) => ["user", p.org],
          paramSamples: [
            { org: "a", id: 1 },
            { org: "a", id: 2 },
          ],
        },
        { backend: "native", cache }
      )
      expect(keyBad?.result.status).toBe("refuted")
      expect(keyBad?.diagnostic?.message).toContain("cache key")

      const spec = { name: "combined", commands: [{ id: "saveOk", concurrency: "switch" as const, cancelsInFlight: true }] }
      const combined = await verifyEffectSpecWithBayleaf(spec, { backend: "native", cache })
      expect(combined.ok).toBe(true)
      expect(verifyEffectUi(spec).ok).toBe(true)
      expect(combined.obligations[0]?.result.cached).toBe(true)
    }, 60_000)
  })

  describeProofs("Expo Bayleaf kernel composition", () => {
    const cache = createVcCache()

    test("NavigationLifecycle proves valid graph/deep links and refutes unsafe pops, multi-focus, and bad links", async () => {
      const ok = await verifyExpoNavigationWithBayleaf(
        { name: "appTabs", knownRoutes: ["/", "/orders/:id", "/settings"], tabCount: 2, deepLinks: [{ tabIdx: 1, route: "/orders/42" }] },
        { backend: "native", cache }
      )
      expect(ok.result.status).toBe("proved")

      const badLink = await verifyExpoNavigationWithBayleaf(
        { name: "badLinkTabs", knownRoutes: ["/", "/home"], tabCount: 1, deepLinks: [{ tabIdx: 0, route: "/missing" }] },
        { backend: "native", cache }
      )
      expect(badLink.result.status).toBe("refuted")
      expect(badLink.diagnostic?.message).toContain("/missing")

      const badPop = await verifyExpoNavigationWithBayleaf({ name: "badPop", knownRoutes: ["/"], tabCount: 1, allowEmptyStackPop: true }, { backend: "native", cache })
      expect(badPop.result.status).toBe("refuted")

      const badFocus = await verifyExpoNavigationWithBayleaf({ name: "badFocus", knownRoutes: ["/"], tabCount: 2, allowMultiFocus: true }, { backend: "native", cache })
      expect(badFocus.result.status).toBe("refuted")
    }, 60_000)

    test("OfflineSync proves per-id sync and refutes wholesale rollback, rotating keys, and unpersisted logs", async () => {
      const ok = await verifyExpoOfflineSyncWithBayleaf({ name: "cartOk", rollbackMode: "per-id", idempotencyKeyStable: true, persistsLog: true }, { backend: "native", cache })
      expect(ok.result.status).toBe("proved")

      const badRollback = await verifyExpoOfflineSyncWithBayleaf({ name: "cartWholesale", rollbackMode: "wholesale" }, { backend: "native", cache })
      expect(badRollback.result.status).toBe("refuted")
      expect(badRollback.diagnostic?.message).toContain("wholesale")

      const badKey = await verifyExpoOfflineSyncWithBayleaf({ name: "cartRotate", rollbackMode: "per-id", idempotencyKeyStable: false }, { backend: "native", cache })
      expect(badKey.result.status).toBe("refuted")

      const badLog = await verifyExpoOfflineSyncWithBayleaf({ name: "cartVolatile", rollbackMode: "per-id", persistsLog: false }, { backend: "native", cache })
      expect(badLog.result.status).toBe("refuted")
    }, 60_000)
  })

  describeProofs("Exact Bayleaf kernel composition", () => {
    const cache = createVcCache()

    test("UiMachineKernel proves valid contracts/machines and refutes stale response, unauthorized Cmd, and peer leak", async () => {
      const compiled = compileExactContract(`
contract Checkout 0.1
initial idle
state idle
state loading
state ready [terminal]
transition submit: idle -> loading on SUBMIT [action: api.submit]
transition done: loading -> ready on OK
`)
      const contractOk = await verifyExactContractWithBayleaf(compiled.contract, { backend: "native", cache }, "checkout.contract")
      expect(contractOk.result.status).toBe("proved")

      const staleBad = await verifyExactMachineWithBayleaf(
        { name: "staleMachine", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [], bypassesStaleGuard: true },
        { backend: "native", cache }
      )
      expect(staleBad.result.status).toBe("refuted")
      expect(staleBad.diagnostic?.message).toContain("stale response")

      const cmdBad = await verifyExactMachineWithBayleaf(
        { name: "cmdMachine", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [], emitsUnauthorizedCmd: true },
        { backend: "native", cache }
      )
      expect(cmdBad.result.status).toBe("refuted")
      expect(cmdBad.diagnostic?.message).toContain("unauthorized")

      const prodOk = await verifyExactProductWithBayleaf(
        { name: "editor", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [] },
        { name: "modal", states: ["Closed", "Open"], initial: "Closed", transitions: [] },
        { backend: "native", cache }
      )
      expect(prodOk.result.status).toBe("proved")

      const prodBad = await verifyExactProductWithBayleaf(
        { name: "editor", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [] },
        { name: "modal", states: ["Closed", "Open"], initial: "Closed", transitions: [], mutatesPeerState: true },
        { backend: "native", cache }
      )
      expect(prodBad.result.status).toBe("refuted")
      expect(prodBad.diagnostic?.message).toContain("frame isolation")
    }, 60_000)
  })
})
