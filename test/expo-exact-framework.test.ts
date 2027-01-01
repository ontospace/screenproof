import { afterAll, describe, expect, test } from "bun:test"
import { mkdtempSync, rmSync, writeFileSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { verifyRouteTable } from "../src/check/routing"
import { compileExactContract } from "../src/exact"
import { extractRoutes } from "../src/extract/routes"
import { verifyExactContractWithBayleaf } from "../src/frameworks/exact/compose"
import { exactFrameworkPlugin } from "../src/frameworks/exact/plugin"
import { verifyExpoNavigationWithBayleaf } from "../src/frameworks/expo/compose"
import { expoFrameworkPlugin } from "../src/frameworks/expo/plugin"
import { exactRule, navigationRule, offlineRule } from "../src/frameworks/expo/proof"
import type { FrameworkVerifyContext } from "../src/frameworks/types"
import { createVcCache } from "../src/verify/cache"

const work = mkdtempSync(join(tmpdir(), "screenproof-expo-exact-"))
afterAll(() => rmSync(work, { recursive: true, force: true }))
const cache = createVcCache({ diskDir: work })
const opts = { backend: "native" as const, cache }

const browserRoutes = ["app/index.tsx", "app/work/[id].tsx", "app/(settings)/preferences.tsx"]
const makeContext = (input: Readonly<Record<string, string>>, enabled: string, routePaths: readonly string[] = []): FrameworkVerifyContext => {
  const files = [...new Set([...Object.keys(input), ...routePaths])]
  const codeFiles = Object.entries(input)
    .filter(([path]) => !path.endsWith(".contract"))
    .map(([path, code]) => ({ path, code }))
  return {
    codeFiles,
    tsxFiles: codeFiles.filter((item) => item.path.endsWith(".tsx")),
    allProjectPaths: files,
    project: { rootDir: work, files, readFile: (path) => input[path] },
    enabledRuleIds: new Set([enabled]),
    bayleafBackend: "native",
    cache,
  }
}

describe("Expo Router source model", () => {
  test("uses protected layout membership and preserves real parallel-group collisions", async () => {
    const paths = ["app/_layout.tsx", "app/(sign-in)/_layout.tsx", "app/(main)/_layout.tsx", "app/(sign-in)/index.tsx", "app/(main)/index.tsx"]
    const layout = `
      import * as Router from "expo-router";
      import { useSession as source } from "fixture-session";
      const Nav = Router.Stack;
      export default function Container() {
        const { session: token } = source();
        const signedIn = Boolean(token);
        return <Nav><Nav.Protected guard={signedIn}><Nav.Screen name="(main)"/></Nav.Protected>
          <Nav.Protected guard={!signedIn}><Nav.Screen name="(sign-in)"/></Nav.Protected></Nav>;
      }
    `
    const get = (source: string) => extractRoutes({ filePaths: paths, files: [{ filePath: paths[0]!, source }] })
    const good = await get(layout)
    expect(good.entries.filter((entry) => entry.pattern === "/")).toHaveLength(2)
    expect(good.entries.every((entry) => entry.activeWhen !== undefined)).toBe(true)
    expect(verifyRouteTable(good.routeTable).findings).toEqual([])
    const bothActive = await get(layout.replace("guard={!signedIn}", "guard={signedIn}"))
    expect(verifyRouteTable(bothActive.routeTable).findings.map((finding) => finding.code)).toEqual(["duplicate-route"])
    const unrelatedRedirect = await extractRoutes({
      filePaths: [...paths, "app/entry.tsx"],
      files: [{ filePath: "app/entry.tsx", source: 'import { Redirect as Jump } from "expo-router"; export default () => <Jump href="/(main)" />' }],
    })
    expect(unrelatedRedirect.entries.find((entry) => entry.file === "app/entry.tsx")?.redirectTo).toBe("/(main)")
    expect(verifyRouteTable(unrelatedRedirect.routeTable).findings.some((finding) => finding.code === "duplicate-route")).toBe(true)
  })

  test("checks concrete screen exports and platform layouts", async () => {
    const paths = ["app/_layout.tsx", "app/_layout.web.tsx", "app/(main)/index.tsx", "app/(guest)/index.tsx", "app/helper.ts", "app/lone.ios.tsx"]
    const render = (guest: boolean, main: boolean) => `
      import { Stack } from "expo-router";
      export default () => <Stack>
        <Stack.Protected guard={${guest}}><Stack.Screen name="(guest)/index" /></Stack.Protected>
        <Stack.Protected guard={${main}}><Stack.Screen name="(main)/index" /></Stack.Protected>
      </Stack>;
    `
    const read = (web: string) =>
      extractRoutes({
        filePaths: paths,
        files: [
          { filePath: "app/_layout.tsx", source: render(false, true) },
          { filePath: "app/_layout.web.tsx", source: web },
          { filePath: "app/helper.ts", source: "export const helper = true" },
          { filePath: "app/lone.ios.tsx", source: "export default function Page() { return null }" },
        ],
      })
    const distinct = await read(render(true, false))
    expect(distinct.entries.map((route) => route.pattern)).toEqual(["/", "/"])
    expect(verifyRouteTable(distinct.routeTable).findings).toEqual([])
    const bothOnWeb = await read(render(true, true))
    expect(verifyRouteTable(bothOnWeb.routeTable).findings.map((finding) => finding.code)).toEqual(["duplicate-route"])
  })

  test("verifies aliased actions and excludes unreachable branches, while resolving actual route segments", async () => {
    const source = `
      import { useRouter as getRouter, Link as Go } from "expo-router";
      const go = (nav: any, href: string) => nav.navigate(href);
      export default function Page() {
        const client = getRouter();
        const details = { pathname: "/work/[id]", params: { id: "42" } };
        if (false) client.replace("/ghost");
        return <Go href={details} onPress={() => go(client, "/(settings)/preferences")} />;
      }
    `
    const file = "app/index.tsx"
    const verify = (body: string) => expoFrameworkPlugin.verify(makeContext({ [file]: body }, navigationRule, browserRoutes))
    const good = await verify(source)
    expect(good.findings).toEqual([])
    expect(good.proved).toMatchObject([{ ruleId: navigationRule, subject: file, level: "smt-proved" }])
    expect(good.coveredRuleIds.has(navigationRule)).toBe(true)
    const bad = await verify(source.replace("if (false)", "if (true)"))
    const refuted = bad.findings.find((item) => item.code === navigationRule)
    expect(refuted).toMatchObject({ code: navigationRule, level: "smt-proved", severity: "error" })
    expect(JSON.parse(refuted?.counterexample ?? "")).toMatchObject({ action: "replace", route: "/ghost" })
    const unknown = await verify(source.replace("function Page()", "function Page(props: { href: string })").replace("href={details}", "href={props.href}"))
    expect(unknown.findings).toEqual(expect.arrayContaining([expect.objectContaining({ code: navigationRule, level: "unverified", severity: "inconclusive" })]))
    expect(unknown.proved).toEqual([])
    expect(unknown.coveredRuleIds.has(navigationRule)).toBe(false)
  }, 45_000)

  test("refuses a route value that a separate callback can overwrite", async () => {
    const context = makeContext(
      {
        "app/index.tsx": `import { router } from "expo-router";
        const paths = { current: "/work/1" };
        export function open() { router.push(paths.current); }
        export function select(next: string) {
          const alias = paths;
          alias.current = next;
        }`,
      },
      navigationRule,
      browserRoutes
    )
    const report = await expoFrameworkPlugin.verify(context)
    expect(report.proved).toEqual([])
    expect(report.findings).toEqual(expect.arrayContaining([expect.objectContaining({ code: navigationRule, severity: "inconclusive", level: "unverified" })]))
  })

  test("checks React Navigation tab dispatch and reset against the Expo Tabs layout", async () => {
    const layout = "app/(tabs)/_layout.tsx"
    const file = "app/(tabs)/index.tsx"
    const screens = [file, "app/(tabs)/settings.tsx"]
    const source = `
      import { TabActions as Tabs, CommonActions, useNavigation as useNav } from "@react-navigation/native";
      export default function Page() {
        const nav = useNav();
        const jump = Tabs.jumpTo("settings");
        nav.dispatch(jump);
        const plan = { index: 1, routes: [{ name: "index" }, { name: "settings" }] };
        nav.dispatch(CommonActions.reset(plan));
        return null;
      }
    `
    const verify = (body: string) =>
      expoFrameworkPlugin.verify(
        makeContext(
          {
            [layout]: 'import { Tabs } from "expo-router"; export default () => <Tabs />;',
            [file]: body,
          },
          navigationRule,
          screens
        )
      )
    const good = await verify(source)
    expect(good.findings).toEqual([])
    expect(good.proved).toMatchObject([{ ruleId: navigationRule, subject: file, level: "smt-proved" }])
    const invalid = await verify(source.replace("index: 1", "index: 2"))
    expect(invalid.findings).toMatchObject([{ code: navigationRule, severity: "error", level: "smt-proved" }])
    const witness = JSON.parse(invalid.findings[0]?.counterexample ?? "") as { tabOperation: { kind: string; index: number; declared: string[] } }
    expect(witness.tabOperation).toMatchObject({ kind: "reset", index: 2 })
    expect(witness.tabOperation.declared.sort()).toEqual(["index", "settings"])
  }, 45_000)

  test("checks each supplied action, tab index, and engine interruption", async () => {
    const input = { name: "targets", knownRoutes: ["/", "/work/:id"], tabCount: 2 }
    const actions = Array.from({ length: 17 }, (_, index) => ({ kind: "push" as const, route: index === 16 ? "/missing" : `/work/${index}` }))
    const failed = await verifyExpoNavigationWithBayleaf({ ...input, actions }, opts)
    expect(failed.result.status).toBe("refuted")
    expect(JSON.parse(failed.witness ?? "")).toMatchObject({ route: "/missing" })
    const invalidTab = await verifyExpoNavigationWithBayleaf({ ...input, deepLinks: [{ route: "/work/1", tabIdx: 2 }] }, opts)
    expect(invalidTab.result.status).toBe("refuted")
    expect(JSON.parse(invalidTab.witness ?? "")).toMatchObject({ tabIdx: 2 })
    const signal = AbortSignal.abort("test cancellation")
    const interrupted = await verifyExpoNavigationWithBayleaf({ ...input, name: "interrupted", actions: [{ kind: "push", route: "/work/99" }] }, { backend: "native", signal })
    expect(interrupted.ok).toBe(false)
    expect(interrupted.diagnostic).toMatchObject({ severity: "inconclusive", proofLevel: "unverified" })
  }, 60_000)
})

describe("Expo offline mutation source model", () => {
  const file = "app/cart.ts"
  const cart = `
    import { useMutation as register, useQueryClient as query } from "@tanstack/react-query";
    export function useCart() {
      const client = query();
      const key = ["cart"];
      const removeEntry = (id: string) => (rows: {id:string}[]) => rows.filter((line) => line.id !== id);
      return register({
        onMutate(vars: { id: string }) {
          const before = client.getQueryData(key);
          if (!before) return { before };
          client.setQueryData(key, (current: {id:string}[] = []) => [...current, { id: vars.id }]);
          return { before };
        },
        onError(_error: Error, failed: {id:string}, data: {before: {id:string}[]}) {
          const saved = data.before;
          if (!saved) return;
          client.setQueryData(key, removeEntry(failed.id));
        },
      });
    }
  `
  const verify = (body: string) => expoFrameworkPlugin.verify(makeContext({ [file]: body }, offlineRule, browserRoutes))

  test("solves the rollback transformer from the callbacks and replays a snapshot loss", async () => {
    const good = await verify(cart)
    expect(good.findings).toEqual([])
    expect(good.proved).toMatchObject([{ ruleId: offlineRule, subject: file, level: "smt-proved" }])
    const bad = await verify(cart.replace("removeEntry(failed.id)", "saved"))
    expect(bad.proved).toEqual([])
    expect(bad.findings).toEqual(expect.arrayContaining([expect.objectContaining({ code: offlineRule, severity: "error", level: "smt-proved" })]))
    const witness = JSON.parse(bad.findings[0]?.counterexample ?? "") as { snapshot: number[]; concurrentCommit: number; beforeRollback: number[] }
    const setQueryData = (updater: number[] | ((state: number[]) => number[])) => (typeof updater === "function" ? updater(witness.beforeRollback) : updater)
    expect(setQueryData(witness.snapshot)).not.toContain(witness.concurrentCommit)
    expect(setQueryData((rows) => rows.filter((id) => id !== 1))).toContain(witness.concurrentCommit)
    const absent = await verify(cart.replace("if (!before) return { before };", ""))
    expect(absent.findings).toMatchObject([{ code: offlineRule, severity: "error", level: "smt-proved" }])
    expect(JSON.parse(absent.findings[0]?.counterexample ?? "")).toMatchObject({ failed: 1, afterRollback: [1, 2] })
    const unknown = await verify(cart.replace("removeEntry(failed.id)", "runtimeRollback(failed.id)"))
    expect(unknown.findings).toEqual(expect.arrayContaining([expect.objectContaining({ code: offlineRule, severity: "inconclusive", level: "unverified" })]))
    expect(unknown.proved).toEqual([])
  }, 45_000)

  test("checks explicit retries through loop back edges and rejected awaits", async () => {
    const source = `
      export async function retry(payload: { token: string }) {
        const body = JSON.stringify(payload);
        for (let attempt = 0; attempt < 3; attempt++) {
          const key = payload.token;
          const headers = new Headers();
          const alias = headers;
          alias.set("Idempotency-Key", key);
          try {
            await fetch("/queued", { method: "POST", headers, body });
            return;
          } catch {
            if (attempt === 2) throw new Error("retry limit");
          }
        }
      }
    `
    const modeledSource = source.replace('throw new Error("retry limit")', 'throw "retry limit"')
    const good = await verify(modeledSource)
    expect(good.findings).toEqual([])
    expect(good.proved).toMatchObject([{ ruleId: offlineRule, subject: file, level: "smt-proved" }])
    const rotated = await verify(modeledSource.replace("const key = payload.token", "const key = crypto.randomUUID()"))
    expect(rotated.findings).toMatchObject([{ code: offlineRule, severity: "error", level: "smt-proved" }])
    const replay = JSON.parse(rotated.findings[0]?.counterexample ?? "") as { first: string; retry: string }
    expect(replay.first).toMatch(/^[0-9a-f-]{36}$/)
    expect(replay.retry).not.toBe(replay.first)
  }, 45_000)

  test("tracks retry keys through arguments and awaits the AsyncStorage journal", async () => {
    const source = `
      import { useMutation as mutation } from "@tanstack/react-query";
      export const useSend = () => mutation({
        retry: 2,
        async mutationFn(variables: { token: string }) {
          const key = variables.token;
          return await fetch("/save", { method: "POST", headers: {"Idempotency-Key": key} });
        },
      });
    `
    const stable = await verify(source)
    expect(stable.proved).toMatchObject([{ ruleId: offlineRule, subject: file, level: "smt-proved" }])
    const rotating = await verify(source.replace("variables.token", "crypto.randomUUID()"))
    expect(rotating.findings).toMatchObject([{ code: offlineRule, severity: "error", level: "smt-proved" }])
    const keys = JSON.parse(rotating.findings[0]?.counterexample ?? "") as { first: string; retry: string }
    expect(keys.first).not.toBe(keys.retry)
    const journal = `
      import storage from "@react-native-async-storage/async-storage";
      const key = "outbox";
      export async function append(queue: string[], value: string) {
        const pending = [...queue, value];
        await storage.setItem(key, JSON.stringify(pending));
        return pending;
      }
      export async function resume() {
        const saved = await storage.getItem(key);
        return saved === null ? [] : JSON.parse(saved);
      }
    `
    const durable = await verify(journal)
    expect(durable.findings).toEqual([])
    expect(durable.proved).toMatchObject([{ ruleId: offlineRule, subject: file, level: "smt-proved" }])
    const unacknowledged = await verify(journal.replace("await storage.setItem", "storage.setItem"))
    expect(unacknowledged.findings).toMatchObject([{ code: offlineRule, severity: "error", level: "smt-proved" }])
  }, 60_000)
})

describe("Exact source dispatch model", () => {
  test("checks guard overlap, authorization, and request freshness from one declared contract", async () => {
    const source = `contract Checkout 0.2
initial idle
state idle
state busy
state done [terminal]
state pending
transition start: idle -> busy on OPEN [action: api.open] [guard: authorized]
transition complete: busy -> done on RESP [response] [guard: reqId == pendingReq && primary]
transition hold: busy -> pending on RESP [response] [guard: reqId == pendingReq && !primary]
`
    const file = "checkout.contract"
    const composed = await verifyExactContractWithBayleaf(compileExactContract(source).contract, opts, file)
    expect(composed.result.status).toBe("proved")
    expect(composed.result.receipt?.ruleId).toBe(exactRule)
    expect(composed.dafnySource).toContain("ExactEqual")
    expect(composed.dafnySource).toContain("FreshExactDispatch")
    const verify = (body: string) => exactFrameworkPlugin.verify(makeContext({ [file]: body }, exactRule))
    const overlap = await verify(source.replace("&& !primary", "&& primary"))
    expect(overlap.findings).toMatchObject([{ code: exactRule, severity: "error", level: "smt-proved", location: file }])
    expect(JSON.parse(overlap.findings[0]?.counterexample ?? "")).toMatchObject({ state: "busy", event: "RESP", transitions: ["complete", "hold"] })
    const stale = await verify(source.replace("reqId == pendingReq && primary", "primary"))
    expect(stale.findings[0]?.message).toContain("stale")
    const opaque = await verify(source.replace("guard: authorized", "guard: canExecute()"))
    expect(opaque.findings).toMatchObject([{ code: exactRule, severity: "inconclusive", level: "unverified", location: file }])
    expect(opaque.proved).toEqual([])
  }, 60_000)

  test("follows aliases, early exits and request fields in a typed reducer, and replays a stale event", async () => {
    const source = `
      import { SendRequest as send, NoCmd as silence } from "@ontoapp/exact";
      type Model = { stage: "edit"; active: null } | { stage: "busy"; active: string } | { stage: "saved"; active: null };
      type Event = { kind: "save"; key: string } | { kind: "done"; target: string };
      export const init = (): Model => ({ stage: "edit", active: null });
      /** @screenproof-response done target active */
      export function update(raw: Model, event: Event, allow: boolean) {
        const state = raw;
        const mode = state.stage;
        switch (event.kind) {
          case "save":
            if (mode !== "edit" || !allow) return [state, silence];
            return [{ stage: "busy", active: event.key }, send(event.key)];
          case "done":
            const incoming = event.target;
            if (mode !== "busy" || state.active !== incoming) return [state, silence];
            return [{ stage: "saved", active: null }, silence];
        }
      }
    `
    const file = "machine.ts"
    const verify = (body: string) => exactFrameworkPlugin.verify(makeContext({ [file]: body }, exactRule))
    const good = await verify(source)
    expect(good.findings).toEqual([])
    expect(good.proved).toMatchObject([{ ruleId: exactRule, subject: file, level: "smt-proved" }])
    const mutant = source.replace('mode !== "busy" || state.active !== incoming', 'mode !== "busy"')
    const bad = await verify(mutant)
    expect(bad.findings).toMatchObject([{ code: exactRule, severity: "error", level: "smt-proved" }])
    const witness = JSON.parse(bad.findings[0]?.counterexample ?? "") as { state: string; event: string; inputs: Record<string, string> }
    expect(witness.state).toBe("busy")
    expect(witness.event).toBe("done")
    const fixture = mutant.replace(/import[^;]+;/, "const send = () => ({}), silence = null;")
    const compiled = new Bun.Transpiler({ loader: "ts" }).transformSync(fixture)
    const replayPath = join(work, "exact-replay.mjs")
    writeFileSync(replayPath, compiled)
    const actual = await import(replayPath)
    const replayed = actual.update({ stage: witness.state, active: witness.inputs["state.active"] }, { kind: witness.event, target: witness.inputs["event.target"] }, true)
    expect(replayed[0].stage).toBe("saved")
    const wrongPending = await verify(source.replace("active: event.key", 'active: "another-request"'))
    expect(wrongPending.findings[0]?.message).toContain("recording its identity")
    const unknown = await verify(source.replace('return [{ stage: "saved", active: null }, silence];', "return resolveRuntime(event);"))
    expect(unknown.findings).toMatchObject([{ code: exactRule, severity: "inconclusive", level: "unverified" }])
    expect(unknown.proved).toEqual([])
  }, 60_000)
})
