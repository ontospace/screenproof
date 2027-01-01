import { describe, expect, test } from "bun:test"
import { verifyEffectUi } from "../src/effect/ui-verifier"
import { effectFrameworkPlugin } from "../src/frameworks/effect/plugin"
import { verifyEffectSpecWithBayleaf } from "../src/frameworks/effect/compose"
import {
  detectExpoOfflineSyncInput,
  extractExpoDeepLinks,
  extractExpoNavActions,
  verifyExpoNavigationWithBayleaf,
  verifyExpoOfflineSyncWithBayleaf,
} from "../src/frameworks/expo/compose"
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

describe("framework-compose-multi (Effect, Expo)", () => {
  test("Expo helpers resolve framework bindings and preserve hrefs without inventing a tab selector", async () => {
    const source = `import { router as nav } from "expo-router";
      const href = "/orders/42";
      nav.push(href); nav.replace("/profile?tab=1"); nav.back(); nav.dismissAll();`
    const actions = await extractExpoNavActions(source)
    expect(actions.map((action) => [action.kind, action.route])).toEqual([
      ["push", "/orders/42"],
      ["replace", "/profile?tab=1"],
      ["pop", undefined],
      ["reset", undefined],
    ])
    expect(await extractExpoDeepLinks(source, 2)).toEqual([])
    expect(await extractExpoNavActions('const router = { push() {} }; router.push("/ghost");')).toEqual([])
    const unrelated = 'const offlineQueue = { enqueue() {}, retry() {} }; AsyncStorage.setItem("q", "1");'
    expect(await detectExpoOfflineSyncInput("app/settings.ts", unrelated)).toBeUndefined()
    const modeled = await detectExpoOfflineSyncInput(
      "app/send.ts",
      `
      import { useMutation } from "@tanstack/react-query";
      export const useSave = () => useMutation({
        retry: 2,
        mutationFn: (variables: { token: string }) => fetch("/api/save", {headers: {"Idempotency-Key": variables.token}})
      });
    `
    )
    expect(modeled?.obligations).toMatchObject([{ kind: "retry", endpoint: "/api/save" }])
  })

  test("Effect propagates definition lines", async () => {
    const effectCode = `import { Query } from "effect/ui"
import { Schema } from "effect"

class Feed extends Query.InfiniteService<Feed>()("feed-items", {
  args: { filter: DynamicSchema }, page: Schema.Array(Schema.String), items: (page) => page,
  key: (record) => record, cursor: Schema.Number, next: () => null, staleTime: 0,
}) {}
`
    const effOut = await effectFrameworkPlugin.verify({
      project: { rootDir: "/tmp", files: ["src/feed.ts"], readFile: () => effectCode },
      codeFiles: [{ path: "src/feed.ts", code: effectCode }],
      tsxFiles: [],
      allProjectPaths: ["src/feed.ts"],
    })
    expect(effOut.findings.length).toBeGreaterThan(0)
    expect(effOut.findings.some((f) => f.location === "src/feed.ts:4")).toBe(true)
    expect(effOut.findings.some((f) => f.location === "src/feed.ts:1")).toBe(false)
  })

  describeProofs("Effect Bayleaf kernel composition", () => {
    const cache = createVcCache()

    test("Command receipts require actual scheduling semantics and keep mode separate from the body", async () => {
      const legacy = await verifyEffectCommandWithBayleaf({ id: "saveLegacy", concurrency: "switch", cancelsInFlight: true }, { backend: "native", cache })
      expect(legacy.result.status).toBe("unknown")
      expect(legacy.diagnostic?.severity).toBe("inconclusive")

      const switchSpec = {
        id: "save",
        concurrency: "switch" as const,
        cancelsInFlight: true,
        dispatcher: { mode: "switch" as const, grouped: true, groupFields: ["record"] },
      }
      const switchOk = await verifyEffectCommandWithBayleaf(switchSpec, { backend: "native", cache })
      expect(switchOk.result.status).toBe("proved")
      expect(switchOk.result.level).toBe("smt-proved")
      expect(switchOk.dafnySource).toContain("DecideUISubmit(UISwitch, UserGroupKey(a) == UserGroupKey(b)")

      const switchBad = await verifyEffectCommandWithBayleaf(
        {
          ...switchSpec,
          dispatcher: { ...switchSpec.dispatcher, mode: "concurrent" },
        },
        { backend: "native", cache }
      )
      expect(switchBad.result.status).toBe("refuted")

      const combined = await verifyEffectSpecWithBayleaf({ name: "combined", commands: [switchSpec] }, { backend: "native", cache })
      expect(combined.ok).toBe(true)
      expect(verifyEffectUi({ name: "combined", commands: [switchSpec] }).ok).toBe(true)
      expect(combined.obligations[0]?.result.cached).toBe(true)
    }, 60_000)

    test("unbound lifecycle flags and field-coverage assertions cannot mint proof", async () => {
      const stream = await verifyEffectStreamWithBayleaf(
        {
          id: "liveLegacy",
          handlesDisconnectPause: true,
          handlesReconnect: true,
          handlesRevocationTerminal: true,
        },
        { backend: "native", cache }
      )
      expect(stream.result.status).toBe("unknown")

      const infinite = await verifyEffectInfiniteWithBayleaf(
        {
          id: "feedLegacy",
          kind: "infinite",
          cacheKey: (p) => ["feed", p.filter],
          resetsPageOnKeyChange: true,
          dedupesPages: true,
        },
        { backend: "native", cache }
      )
      expect(infinite.result.status).toBe("unknown")

      const assertedDimensions = await verifyEffectQueryCacheKeyWithBayleaf(
        {
          id: "qDimensions",
          kind: "query",
          cacheKey: (p) => ["doc", p.docId],
          paramDimensions: ["tenantId", "docId"],
          keyDimensions: ["tenantId", "docId"],
        },
        { backend: "native", cache }
      )
      expect(assertedDimensions?.result.status).toBe("unknown")
    }, 60_000)
  })

  describeProofs("Expo Bayleaf kernel composition", () => {
    const cache = createVcCache()

    test("NavigationLifecycle proves valid graph/deep links and refutes unsafe pops, multi-focus, and bad links", async () => {
      const ok = await verifyExpoNavigationWithBayleaf(
        {
          name: "appTabs",
          knownRoutes: ["/", "/orders/:id", "/settings"],
          tabCount: 2,
          deepLinks: [{ tabIdx: 1, route: "/orders/42" }],
          actions: [{ kind: "push", route: "/settings" }, { kind: "replace", route: "/orders/7" }, { kind: "pop" }, { kind: "reset", route: "/" }],
        },
        { backend: "native", cache }
      )
      expect(ok.result.status).toBe("proved")
      expect(ok.result.level).toBe("smt-proved")

      const badAction = await verifyExpoNavigationWithBayleaf(
        { name: "badActTabs", knownRoutes: ["/", "/home"], tabCount: 1, actions: [{ kind: "push", route: "/ghost" }] },
        { backend: "native", cache }
      )
      expect(badAction.result.status).toBe("refuted")
      expect(badAction.diagnostic?.proofLevel).toBe("smt-proved")
      expect(badAction.diagnostic?.message).toContain("/ghost")
      expect(badAction.diagnostic?.message).not.toMatch(GIBBERISH_RE)

      const badLink = await verifyExpoNavigationWithBayleaf(
        { name: "badLinkTabs", knownRoutes: ["/", "/home"], tabCount: 1, deepLinks: [{ tabIdx: 0, route: "/missing" }] },
        { backend: "native", cache }
      )
      expect(badLink.result.status).toBe("refuted")
      expect(badLink.diagnostic?.proofLevel).toBe("smt-proved")
      expect(badLink.diagnostic?.message).toContain("/missing")

      const badPop = await verifyExpoNavigationWithBayleaf({ name: "badPop", knownRoutes: ["/"], tabCount: 1, allowEmptyStackPop: true }, { backend: "native", cache })
      expect(badPop.result.status).toBe("refuted")
      expect(badPop.diagnostic?.proofLevel).toBe("smt-proved")

      const badFocus = await verifyExpoNavigationWithBayleaf({ name: "badFocus", knownRoutes: ["/"], tabCount: 2, allowMultiFocus: true }, { backend: "native", cache })
      expect(badFocus.result.status).toBe("refuted")
      expect(badFocus.diagnostic?.proofLevel).toBe("smt-proved")
    }, 60_000)

    test("OfflineSync proves per-id sync and refutes wholesale rollback, rotating keys, and unpersisted logs", async () => {
      const ok = await verifyExpoOfflineSyncWithBayleaf({ name: "cartOk", rollbackMode: "per-id", idempotencyKeyStable: true, persistsLog: true }, { backend: "native", cache })
      expect(ok.result.status).toBe("proved")
      expect(ok.result.level).toBe("smt-proved")

      const badRollback = await verifyExpoOfflineSyncWithBayleaf({ name: "cartWholesale", rollbackMode: "wholesale" }, { backend: "native", cache })
      expect(badRollback.result.status).toBe("refuted")
      expect(badRollback.diagnostic?.proofLevel).toBe("smt-proved")
      expect(badRollback.diagnostic?.message).toContain("wholesale")

      const badKey = await verifyExpoOfflineSyncWithBayleaf({ name: "cartRotate", rollbackMode: "per-id", idempotencyKeyStable: false }, { backend: "native", cache })
      expect(badKey.result.status).toBe("refuted")
      expect(badKey.diagnostic?.proofLevel).toBe("smt-proved")

      const badLog = await verifyExpoOfflineSyncWithBayleaf({ name: "cartVolatile", rollbackMode: "per-id", persistsLog: false }, { backend: "native", cache })
      expect(badLog.result.status).toBe("refuted")
      expect(badLog.diagnostic?.proofLevel).toBe("smt-proved")
    }, 60_000)
  })
})
