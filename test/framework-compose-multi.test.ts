import { describe, expect, test } from "bun:test"
import { verifyEffectUi } from "../src/effect/ui-verifier"
import { compileExactContract } from "../src/exact/index"
import { effectFrameworkPlugin } from "../src/frameworks/effect/plugin"
import { verifyEffectSpecWithBayleaf } from "../src/frameworks/effect/compose"
import {
  exactContractToKernelInput,
  extractExactMachinesFromSource,
  lowerExactMachineToDafny,
  verifyExactContractWithBayleaf,
  verifyExactMachineWithBayleaf,
  verifyExactProductWithBayleaf,
} from "../src/frameworks/exact/compose"
import { exactFrameworkPlugin } from "../src/frameworks/exact/plugin"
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

describe("framework-compose-multi (Effect, Expo, Exact)", () => {
  test("Expo helpers resolve framework bindings and preserve hrefs without inventing a tab selector", () => {
    const source = `import { router as nav } from "expo-router";
      const href = "/orders/42";
      nav.push(href); nav.replace("/profile?tab=1"); nav.back(); nav.dismissAll();`
    const actions = extractExpoNavActions(source)
    expect(actions.map((action) => [action.kind, action.route])).toEqual([
      ["push", "/orders/42"],
      ["replace", "/profile?tab=1"],
      ["pop", undefined],
      ["reset", undefined],
    ])
    expect(extractExpoDeepLinks(source, 2)).toEqual([])
    expect(extractExpoNavActions('const router = { push() {} }; router.push("/ghost");')).toEqual([])
    const unrelated = 'const offlineQueue = { enqueue() {}, retry() {} }; AsyncStorage.setItem("q", "1");'
    expect(detectExpoOfflineSyncInput("app/settings.ts", unrelated)).toBeUndefined()
    const modeled = detectExpoOfflineSyncInput(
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

  test("Exact fails closed on solver limits, skips headerless .contract files, and Effect propagates definition lines", async () => {
    const manyStates = Array.from({ length: 18 }, (_, i) => `s${i}`)
    const manyTx = Array.from({ length: 49 }, (_, i) => ({ id: `t${i}`, from: "s0", to: i === 48 ? "UNDECLARED" : "s1", event: "e0" }))
    const overLimit = await verifyExactMachineWithBayleaf({ name: "tooBig", states: manyStates, initial: "s0", transitions: manyTx }, { backend: "native" })
    expect(overLimit.ok).toBe(false)
    expect(overLimit.result.status).toBe("unknown")
    expect(overLimit.result.level).toBe("unverified")
    expect(overLimit.diagnostic?.severity).toBe("inconclusive")

    const skipOut = await exactFrameworkPlugin.verify({
      project: { rootDir: "/tmp", files: ["types.contract"], readFile: () => 'use LegalDocument from "./legal.contract"\nshape Time { ms: number }\n' },
      codeFiles: [],
      tsxFiles: [],
      allProjectPaths: ["types.contract"],
    })
    expect(skipOut.proved).toHaveLength(0)
    expect(skipOut.trustBoundary.length).toBeGreaterThan(0)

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

  test("Exact extraction takes the state and message domains from real declarations", async () => {
    const source = `
      import { Cmd } from "@ontoapp/exact";
      type Phase = "Draft" | "Submitting" | "Published" | "Rejected";
      type Message = { type: "SUBMIT" | "SAVED" | "FAIL" };
      export const init = (): Phase => "Draft";
      export const update = (state: Phase, msg: Message, allow: boolean) => {
        switch (msg.type) {
          case "SUBMIT": return allow ? ["Submitting", Cmd.of("send")] : [state, Cmd.none];
          case "SAVED": return ["Published", Cmd.none];
          case "FAIL": return ["Rejected", Cmd.none];
        }
      };
    `
    const [machine] = await extractExactMachinesFromSource("src/editor.ts", source)
    expect(machine?.initial).toBe("Draft")
    expect(machine?.states).toEqual(["Draft", "Submitting", "Published", "Rejected"])
    expect(machine?.extractionIssues).toBeUndefined()
    expect(machine?.transitions.some((t) => t.event === "SUBMIT" && t.to === "Submitting" && t.emitsCmd === true)).toBe(true)
    expect(exactFrameworkPlugin.id).toBe("exact")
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

  describeProofs("Exact Bayleaf kernel composition", () => {
    const cache = createVcCache()

    test("UiMachineKernel proves valid contracts/machines and refutes stale response, unauthorized Cmd, and peer leak", async () => {
      const compiled = compileExactContract(`
contract Checkout 0.1
initial idle
state idle
state loading
state ready [terminal]
transition submit: idle -> loading on SUBMIT [action: api.submit] [guard: authorized]
transition done: loading -> ready on OK [response] [guard: reqId == pendingReq]
`)
      const cleanDafny = lowerExactMachineToDafny(exactContractToKernelInput(compiled.contract, "checkout.contract"))
      expect(cleanDafny).not.toContain("Step(s, msg)")
      expect(cleanDafny).toContain("AuthorizedExactDispatch(UserStepCmd_0")
      expect(cleanDafny).toContain("if ExactEqual(v0, v1) then")

      const contractOk = await verifyExactContractWithBayleaf(compiled.contract, { backend: "native", cache }, "checkout.contract")
      expect(contractOk.result.status).toBe("proved")
      expect(contractOk.result.level).toBe("smt-proved")

      const undeclaredBad = await verifyExactMachineWithBayleaf(
        { name: "undeclaredMachine", states: ["Idle", "Loading"], initial: "Idle", transitions: [{ id: "t1", from: "Idle", to: "Ghost", event: "GO" }] },
        { backend: "native", cache }
      )
      expect(undeclaredBad.result.status).toBe("refuted")
      expect(undeclaredBad.diagnostic?.proofLevel).toBe("smt-proved")
      expect(undeclaredBad.diagnostic?.message).toContain("undeclared state")

      const nondetBad = await verifyExactMachineWithBayleaf(
        {
          name: "nondetMachine",
          states: ["Idle", "Loading", "Ready"],
          initial: "Idle",
          transitions: [
            { id: "t1", from: "Idle", to: "Loading", event: "GO" },
            { id: "t2", from: "Idle", to: "Ready", event: "GO" },
          ],
        },
        { backend: "native", cache }
      )
      expect(nondetBad.result.status).toBe("refuted")
      expect(nondetBad.diagnostic?.proofLevel).toBe("smt-proved")
      expect(nondetBad.diagnostic?.message).toContain("nondeterministic")

      const staleBad = await verifyExactMachineWithBayleaf(
        {
          name: "staleMachine",
          states: ["Idle", "Loading", "Ready"],
          initial: "Loading",
          transitions: [{ id: "stale", from: "Loading", to: "Ready", event: "REPLY", guardMatchesPending: false }],
        },
        { backend: "native", cache }
      )
      expect(staleBad.result.status).toBe("refuted")
      expect(staleBad.diagnostic?.proofLevel).toBe("smt-proved")
      expect(staleBad.diagnostic?.message).toContain("stale response")

      const cmdBad = await verifyExactMachineWithBayleaf(
        {
          name: "cmdMachine",
          states: ["Idle", "Loading", "Ready"],
          initial: "Idle",
          transitions: [{ id: "untrusted", from: "Idle", to: "Loading", event: "SUBMIT", emitsCmd: true, cmdKind: "SendRequest" }],
        },
        { backend: "native", cache }
      )
      expect(cmdBad.result.status).toBe("refuted")
      expect(cmdBad.diagnostic?.proofLevel).toBe("smt-proved")
      expect(cmdBad.diagnostic?.message).toContain("without authorization")

      const prodOk = await verifyExactProductWithBayleaf(
        { name: "editor", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [] },
        { name: "modal", states: ["Closed", "Open"], initial: "Closed", transitions: [] },
        { backend: "native", cache }
      )
      expect(prodOk.result.status).toBe("proved")
      expect(prodOk.result.level).toBe("smt-proved")

      const prodBad = await verifyExactProductWithBayleaf(
        { name: "editor", states: ["Idle", "Loading", "Ready"], initial: "Idle", transitions: [] },
        { name: "modal", states: ["Closed", "Open"], initial: "Closed", transitions: [{ id: "open", from: "Closed", to: "Open", event: "OPEN", mutatesPeer: true }] },
        { backend: "native", cache }
      )
      expect(prodBad.result.status).toBe("refuted")
      expect(prodBad.diagnostic?.proofLevel).toBe("smt-proved")
      expect(prodBad.diagnostic?.message).toContain("frame isolation")

      const pluginOut = await exactFrameworkPlugin.verify({
        project: {
          rootDir: "/tmp",
          files: ["checkout.contract"],
          readFile: (p) =>
            p === "checkout.contract"
              ? "contract Checkout 0.1\ninitial idle\nstate idle\nstate loading\ntransition submit: idle -> loading on SUBMIT [action: api.submit] [guard: authorized]\n"
              : undefined,
        },
        codeFiles: [],
        tsxFiles: [],
        allProjectPaths: ["checkout.contract"],
        cache,
        bayleafBackend: "native",
      })
      expect(pluginOut.proved.some((p) => p.level === "smt-proved")).toBe(true)
    }, 60_000)

    test("mutating Exact transition, guard, or auth check changes lowered Dafny and flips Bayleaf verdict", async () => {
      const baseSrc = `
contract Order 0.1
initial idle
state idle
state loading
state ready [terminal]
transition submit: idle -> loading on SUBMIT [action: api.submit] [guard: authorized]
transition done: loading -> ready on OK [response] [guard: reqId == pendingReq]
`
      const baseDafny = lowerExactMachineToDafny(exactContractToKernelInput(compileExactContract(baseSrc).contract))
      expect((await verifyExactContractWithBayleaf(compileExactContract(baseSrc).contract, { backend: "native", cache })).result.status).toBe("proved")

      // Removing authorization changes the dispatch guard.
      const noAuthSrc = baseSrc.replace(" [guard: authorized]", "")
      const noAuthDafny = lowerExactMachineToDafny(exactContractToKernelInput(compileExactContract(noAuthSrc).contract))
      expect(noAuthDafny).not.toBe(baseDafny)
      expect(noAuthDafny).toContain("if true then ExactDispatch")
      expect((await verifyExactContractWithBayleaf(compileExactContract(noAuthSrc).contract, { backend: "native", cache })).result.status).toBe("refuted")

      // 2. Negate auth guard -> Bayleaf refutes.
      const negAuthSrc = baseSrc.replace("[guard: authorized]", "[guard: !authorized]")
      const negAuthDafny = lowerExactMachineToDafny(exactContractToKernelInput(compileExactContract(negAuthSrc).contract))
      expect(negAuthDafny).not.toBe(baseDafny)
      expect((await verifyExactContractWithBayleaf(compileExactContract(negAuthSrc).contract, { backend: "native", cache })).result.status).toBe("refuted")

      // The explicit response event must still match a pending request.
      const noPendingSrc = baseSrc.replace(" [guard: reqId == pendingReq]", "")
      const noPendingDafny = lowerExactMachineToDafny(exactContractToKernelInput(compileExactContract(noPendingSrc).contract))
      expect(noPendingDafny).not.toBe(baseDafny)
      expect(noPendingDafny).not.toContain("if ExactEqual(v0, v1) then")
      expect((await verifyExactContractWithBayleaf(compileExactContract(noPendingSrc).contract, { backend: "native", cache })).result.status).toBe("refuted")

      // A reachable action must reference a declared state.
      const badTargetSrc = baseSrc.replace("idle -> loading", "idle -> missing")
      const badTargetDafny = lowerExactMachineToDafny(exactContractToKernelInput(compileExactContract(badTargetSrc).contract))
      expect(badTargetDafny).not.toBe(baseDafny)
      expect(badTargetDafny).toContain('ExactDispatch("missing", "api.submit"')
      expect((await verifyExactContractWithBayleaf(compileExactContract(badTargetSrc).contract, { backend: "native", cache })).result.status).toBe("refuted")

      // A source state also needs a declaration.
      const badSourceSrc = baseSrc.replace("idle -> loading", "missing -> loading")
      const badSourceDafny = lowerExactMachineToDafny(exactContractToKernelInput(compileExactContract(badSourceSrc).contract))
      expect(badSourceDafny).not.toBe(baseDafny)
      expect((await verifyExactContractWithBayleaf(compileExactContract(badSourceSrc).contract, { backend: "native", cache })).result.status).toBe("refuted")

      // 6. Unparseable guard emits inconclusive (never defaults to Step or authorized: true).
      const badGuard = compileExactContract(`
contract Broken 0.1
initial idle
state idle
state loading
transition submit: idle -> loading on SUBMIT [action: api.submit] [guard: (((broken]
`)
      const badGuardRes = await verifyExactContractWithBayleaf(badGuard.contract, { backend: "native", cache })
      expect(badGuardRes.result.status).toBe("unknown")
      expect(badGuardRes.result.level).toBe("unverified")
      expect(badGuardRes.diagnostic?.severity).toBe("inconclusive")

      // Shadowing the caller's authorization input must not authorize a command.
      const cleanTs = `
        import { SendRequest, NoCmd } from "@ontoapp/exact";
        type State = { phase: "Idle" | "Ready"; pendingReq: null } | { phase: "Loading"; pendingReq: string };
        type Msg = { type: "SUBMIT"; reqId: string } | { type: "OK"; responseTo: string };
        export const init = (): State => ({ phase: "Idle", pendingReq: null });
        export function update(state: State, msg: Msg, authorized: boolean) {
          switch (msg.type) {
            case "SUBMIT": {
              if (state.phase === "Idle" && authorized) return [{ phase: "Loading", pendingReq: msg.reqId }, SendRequest(msg.reqId)];
              return [state, NoCmd];
            }
            case "OK":
              if (state.phase === "Loading" && msg.responseTo === state.pendingReq) return [{ phase: "Ready", pendingReq: null }, NoCmd];
              return [state, NoCmd];
          }
        }
      `
      const [cleanMachine] = await extractExactMachinesFromSource("src/clean.ts", cleanTs)
      expect(cleanMachine).toBeDefined()
      expect((await verifyExactMachineWithBayleaf(cleanMachine!, { backend: "native", cache })).result.status).toBe("proved")

      const shadowedTs = cleanTs.replace('case "SUBMIT": {', 'case "SUBMIT": { const authorized = true;')
      const [shadowedMachine] = await extractExactMachinesFromSource("src/shadow.ts", shadowedTs)
      expect((await verifyExactMachineWithBayleaf(shadowedMachine!, { backend: "native", cache })).result.status).toBe("refuted")

      const customCmdTs = cleanTs.replace("SendRequest(msg.reqId)", "UnknownEffect()")
      const [customMachine] = await extractExactMachinesFromSource("src/custom.ts", customCmdTs)
      const customRes = await verifyExactMachineWithBayleaf(customMachine!, { backend: "native", cache })
      expect(customRes.result.status).toBe("unknown")
      expect(customRes.diagnostic?.severity).toBe("inconclusive")
    }, 60_000)
  })
})
