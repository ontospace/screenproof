import { expect, test } from "bun:test"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { runFetch, fetchRules } from "../src/frameworks/web/fetch"
import { ABORT, BODY, CORS, LOCK, ORIGIN, STATUS, TEXT, type FetchRule } from "../src/frameworks/web/fetch/model"
import { verifyEngineReceipt } from "../src/receipt"
import { sourceBatch } from "../src/standard/define"

const execute = sourceBatch("test-web-fetch", fetchRules, "source", runFetch).rules[0]!.analysis!.run
const run = async (
  id: FetchRule,
  source: string | Readonly<Record<string, string>>,
  config: Readonly<Record<string, unknown>> = {},
  overrides: Partial<AnalysisInput> = {}
): Promise<AnalysisReport> => {
  const files = typeof source === "string" ? { "main.ts": source } : source
  return execute({
    project: { rootDir: "/web-fetch-fixture", files: Object.keys(files), readFile: (path) => files[path] },
    enabledRuleIds: new Set([id]),
    options: new Map([[id, config]]),
    timeoutMs: 6000,
    bayleafBackend: "native",
    ...overrides,
  })
}
const failure = (report: AnalysisReport, id: FetchRule) => {
  const found = report.findings.find((row) => row.code === id && row.severity === "error")
  if (found === undefined) throw new Error(JSON.stringify(report, undefined, 2))
  expect(found.location).toMatch(/\.ts:\d+:\d+$/)
  expect(found.level).toBe("bounded-model-checked")
  expect(verifyEngineReceipt(found.receipt, id, ["bayleaf"]).ok).toBe(true)
  expect(found.receipt?.projection).toBe("violated")
  expect(found.meta?.replay).toEqual(expect.any(Object))
  return found
}
const pass = (report: AnalysisReport, id: FetchRule, relation: string) => {
  expect(report.findings).toEqual([])
  const match = report.proved.find((row) => row.ruleId === id && row.detail?.includes(relation))
  if (match === undefined) throw new Error(JSON.stringify(report, undefined, 2))
  expect(match.subject).toMatch(/\.ts:\d+:\d+$/)
  expect(match.level).toBe("bounded-model-checked")
  expect(verifyEngineReceipt(match.receipt, id, ["bayleaf"]).ok).toBe(true)
  expect(match.receipt?.projection).toBe("holds")
  expect(report.coveredRuleIds.has(id)).toBe(true)
  return match
}

test("Fetch body calls preserve receiver identity across branches, rejected JSON and local helpers", async () => {
  const common = `
    const once = async (input: Response) => input.json();
    export async function examine(branch: boolean) {
      const root = new Response("plain");
      const alias = { payload: root }.payload;
      try { if (branch) await once(root); } catch {}
      return await alias.text();
    }
  `
  const bad = failure(await run(BODY, common), BODY)
  expect(bad.location).toBe("main.ts:7:20")
  expect(bad.meta?.constraint).toContain("BodyAvailableAt(Body(")
  expect(bad.meta).toMatchObject({
    method: "text",
    disturbed: true,
    history: [expect.objectContaining({ op: "Consume", method: "json" })],
    replay: { error: "TypeError", disturbed: true, bodyOperations: [{ method: "json", outcome: "SyntaxError" }] },
    input: { args: { branch: true } },
  })
  const repaired = common.replace("once(root)", "once(root.clone())")
  pass(await run(BODY, repaired), BODY, "BodyAvailable")
  const renamed = common.replaceAll("root", "originBody").replace("alias.text()", 'alias["text"]()')
  failure(await run(BODY, renamed), BODY)
}, 65_000)

test("branch exits, bounded retry, cloned streams, and a null body retain distinct semantics", async () => {
  const retry = `export async function trial() {
    const response = new Response("bad");
    for (let i = 0; i < 2; i += 1) {
      try { return await response.json(); } catch {}
    }
  }`
  expect(failure(await run(BODY, retry), BODY).meta).toMatchObject({ method: "json", history: [expect.objectContaining({ op: "Consume", method: "json" })] })
  const fixed = retry.replace("response.json()", "response.clone().json()")
  pass(await run(BODY, fixed), BODY, "BodyAvailable")
  const empty = `export async function trial() {
    const empty = new Response(null, { status: 204 });
    await empty.text();
    return await empty.arrayBuffer();
  }`
  const proof = await run(BODY, empty)
  pass(proof, BODY, "Body(0, false)")
  expect(proof.proved).toHaveLength(2)
}, 65_000)

test("readers stay locked after cancel, and finally releases through return and throw", async () => {
  const source = `export async function scan(branch: boolean) {
    const flow = new ReadableStream({ start(next) { next.enqueue(new Uint8Array([65])); next.close(); } });
    const reader = flow.getReader();
    const alias = reader;
    try {
      const { value } = await reader.read();
      if (branch) throw new Error("intentional");
      return value;
    } finally { await alias.cancel(); }
  }`
  const bad = failure(await run(LOCK, source), LOCK)
  expect(bad.location).toBe("main.ts:3:20")
  expect(bad.meta?.constraint).toContain("Cancel(")
  expect(bad.meta).toMatchObject({ escaped: false, replay: { locked: true } })
  pass(await run(LOCK, source.replace("await alias.cancel();", "try { await alias.cancel(); } finally { alias.releaseLock(); }")), LOCK, "Release(")
  const returned = `export function acquire() { const source = new ReadableStream(); return { owner: source.getReader() }; }`
  pass(await run(LOCK, returned), LOCK, "true")
  const closure = "export function acquire() { const reader = new ReadableStream().getReader(); return () => reader.releaseLock(); }"
  pass(await run(LOCK, closure), LOCK, "true")
}, 65_000)

const app = "https://app.invalid"
const cdn = "https://files.invalid"
const routes = {
  baseURL: app + "/",
  routes: {
    [cdn + "/record"]: { status: 200, body: '{"sample":true}', headers: { "access-control-allow-origin": "*" } },
    "/error": { status: 409, body: '{"message":"conflict"}' },
    "/error-html": { status: 503, body: " <html>Retry later</html>", headers: { "content-type": "text/html" } },
    "/empty": { status: 204 },
    "/redirect": { status: 302, headers: { location: cdn + "/redirected" } },
    [cdn + "/redirected"]: { status: 200, body: '{"redirected":true}', headers: { "access-control-allow-origin": app, "access-control-allow-credentials": "true" } },
  },
}

test("opaque and null bodies reject JSON, while non-OK JSON and opaque text remain valid", async () => {
  const source = `export async function read() {
    const response = await fetch("${cdn}/record", { mode: "no-cors" });
    const decode = response.json.bind(response);
    return await decode();
  }`
  const bad = failure(await run(STATUS, source, routes), STATUS)
  expect(bad.meta).toMatchObject({ filter: "Opaque", status: 0, hasStream: false, replay: { error: "SyntaxError" } })
  expect(bad.meta?.constraint).toBe("StatusAllows(Opaque, 0, false, JSONBody)")
  const legitimate = source.replace("response.json.bind(response)", 'response["text"].bind(response)')
  pass(await run(STATUS, legitimate, routes), STATUS, "StatusAllows(Opaque, 0, false, TextBody)")
  const errorBody = `export async function parseError() { const response = await fetch("/error"); return await response.json(); }`
  pass(await run(STATUS, errorBody, routes), STATUS, "StatusAllows(Basic, 409, true, JSONBody)")
  const htmlError = `export async function parseError() { const response = await fetch("/error-html"); return await response.json(); }`
  const malformed = failure(await run(STATUS, htmlError, routes), STATUS)
  expect(malformed.meta).toMatchObject({ status: 503, prefix: "<html", replay: { error: "SyntaxError" } })
  expect(malformed.meta?.constraint).toContain("JsonDocumentStart")
  const checked = htmlError.replace("return await", "if (!response.ok) return await response.text(); return await")
  pass(await run(STATUS, checked, routes), STATUS, "TextBody")
  const nullRead = `export async function parseNull() { const response = await fetch("/empty"); return response.body.getReader(); }`
  expect(failure(await run(STATUS, nullRead, routes), STATUS).meta).toMatchObject({ filter: "Basic", status: 204, operation: "getReader" })
}, 65_000)

test("CORS is joined to the actual response, and automatic redirects strip Authorization", async () => {
  const source = `export async function ask() {
    const settings = { credentials: "include" };
    return await fetch("${cdn}/record", settings);
  }`
  const bad = failure(await run(CORS, source, routes), CORS)
  expect(bad.meta?.constraint).toContain("CorsCheck(Include")
  expect(bad.meta).toMatchObject({ acao: "*", credentials: "include", replay: { outcome: "network error" } })
  pass(await run(CORS, source.replace('"include"', '"omit"'), routes), CORS, "CredentialsMatch")
  const redirected = `export async function follow() { return await fetch("/redirect", { credentials: "include", headers: new Headers({ Authorization: "Synthetic probe" }) }); }`
  const control = pass(await run(CORS, redirected, routes), CORS, "RedirectFollowsCredentialRules")
  expect(control.detail).toContain('"before":true,"after":false')
  const unknown = await run(CORS, source, { baseURL: app + "/" })
  expect(unknown.proved).toEqual([])
  expect(unknown.findings.some(({ severity, message }) => severity === "inconclusive" && message.includes("headers are unavailable"))).toBe(true)
}, 65_000)

test("origin identity survives canonicalization and distinguishes opaque origins with equal strings", async () => {
  const source = `export function compare() {
    const first = new URL("data:text/plain,left");
    const second = new URL("data:text/plain,right");
    const [a, b] = [first.origin, second.origin];
    return a === b;
  }`
  const bad = failure(await run(ORIGIN, source), ORIGIN)
  expect(bad.location).toBe("main.ts:5:12")
  expect(bad.meta?.constraint).toContain("OriginComparisonFaithful(OpaqueOrigin(")
  expect(bad.meta).toMatchObject({ replay: { leftOrigin: "null", rightOrigin: "null", distinctOriginIdentities: [expect.any(Number), expect.any(Number)] } })
  const tuples = source.replace("data:text/plain,left", "https://EXAMPLE.invalid:443/left").replace("data:text/plain,right", "https://example.invalid/right")
  pass(await run(ORIGIN, tuples), ORIGIN, "TupleOrigin")
  const shared = source.replace("const [a, b] = [first.origin, second.origin];", "const a = first.origin; const b = a;")
  pass(await run(ORIGIN, shared), ORIGIN, "OpaqueOrigin")
}, 65_000)

test("AbortSignal.any preserves dependency identity and listener cleanup uses the exact capture key", async () => {
  const source = `export function hold() {
    const leader = new AbortController();
    const lifetime = AbortSignal.any([leader.signal]);
    const callback = () => {};
    lifetime.addEventListener("abort", callback, { capture: true });
    lifetime.removeEventListener("abort", callback, false);
    return lifetime;
  }`
  const bad = failure(await run(ABORT, source), ABORT)
  expect(bad.meta?.constraint).toContain("ListenerReleased(Listener(")
  expect(bad.meta).toMatchObject({ capture: true, outlives: true, replay: { retained: true, invocations: 1 } })
  pass(await run(ABORT, source.replace("callback, false", "callback, true")), ABORT, "Remove(Listener")
  const once = source.replace("{ capture: true }", "{ capture: true, once: true }").replace('lifetime.removeEventListener("abort", callback, false);', "leader.abort();")
  pass(await run(ABORT, once), ABORT, "Invoke(Listener")
}, 65_000)

test("the DBM follows exact retry and post-abort commit order, with guards rechecked after the await", async () => {
  const opts = { baseURL: app + "/", routes: { "/task": [{ networkError: true }, { body: '{"done":true}' }], "/value": { status: 200, body: '{"done":true}' } } }
  const retry = `export async function update() {
    const deadline = AbortSignal.timeout(4);
    try { await fetch("/task", { signal: deadline }); } catch {
      await new Promise(resolve => setTimeout(resolve, 6));
      await fetch("/task", { signal: deadline });
    }
  }`
  const late = failure(await run(ABORT, retry, opts), ABORT)
  expect(late.meta).toMatchObject({ replay: { operation: "Attempt", previousAttempts: 1, time: 6, aborted: true } })
  expect(late.meta?.constraint).toContain("Aborted(")
  expect(late.meta?.clock).toEqual(expect.arrayContaining([expect.objectContaining({ queue: "abort-timeout", window: [4, 4], feasibleAt: "4" })]))
  pass(
    await run(ABORT, retry.replace('      await fetch("/task", { signal: deadline });', '      if (!deadline.aborted) await fetch("/task", { signal: deadline });'), opts),
    ABORT,
    "AbortHistorySafe"
  )
  const commit = `export const state = { value: undefined };
  export async function update() {
    const deadline = AbortSignal.timeout(4);
    const response = await fetch("/value", { signal: deadline });
    const parsed = await response.json();
    await new Promise(resolve => setTimeout(resolve, 6));
    state.value = parsed;
  }`
  expect(failure(await run(ABORT, commit, opts), ABORT).meta).toMatchObject({ replay: { operation: "Commit", time: 6 } })
  pass(await run(ABORT, commit.replace("state.value = parsed;", "deadline.throwIfAborted(); state.value = parsed;"), opts), ABORT, "AbortHistorySafe")
}, 65_000)

test("UTF-8 decoding models actual chunk cuts, byte classes, streaming flags and flush", async () => {
  const source = `export async function text() {
    const source = new ReadableStream({start(reader) {
      reader.enqueue(Uint8Array.of(0xe2));
      reader.enqueue(Uint8Array.of(0x82, 0xac));
      reader.close();
    }});
    const cursor = source.getReader();
    const decoder = new TextDecoder();
    let full = "";
    while (true) {
      const {done, value} = await cursor.read();
      if (done) break;
      full += decoder.decode(value);
    }
    return full;
  }`
  const bad = failure(await run(TEXT, source), TEXT)
  expect(bad.meta?.certificate).toContain("Utf8ByteValid")
  expect(bad.meta?.traceReceipt).toMatchObject({ engine: "bayleaf", projection: "holds", ruleId: TEXT })
  expect(bad.meta).toMatchObject({ reference: [226, 130, 172], replay: { baseline: "€", observed: "���", finalized: true } })
  const stream = source.replace("decoder.decode(value)", "decoder.decode(value, { stream: true })").replace("return full;", "return full + decoder.decode();")
  pass(await run(TEXT, stream), TEXT, "Utf8Equivalent")
  const ascii = source.replace("0xe2", "0x61").replace("0x82, 0xac", "0x62")
  pass(await run(TEXT, ascii), TEXT, "Utf8Equivalent")
}, 65_000)

test("unsupported branches, disabled proof, cancellation and onlyFiles stay outside proofs", async () => {
  const text = `export async function inspect(live: boolean) {
    const response = new Response("hello");
    if (live) external.consume(response);
    return await response.text();
  }`
  const report = await run(BODY, text)
  expect(report.proved).toEqual([])
  expect(report.findings.some(({ code, severity }) => code === BODY && severity === "inconclusive")).toBe(true)
  for (const opts of [{ skipProve: true }, { skipSmt: true }, { signal: globalThis.AbortSignal.abort() }]) {
    const missing = await run(BODY, text, {}, opts)
    expect(missing.proved).toEqual([])
    expect(missing.findings.every(({ severity, receipt }) => severity === "inconclusive" && receipt === undefined)).toBe(true)
  }
  const excluded = await run(BODY, text, {}, { onlyFiles: new Set(["other.ts"]) })
  expect(excluded.findings).toEqual([])
  expect(excluded.proved).toEqual([])
}, 65_000)

test("opaque status and body witnesses follow destructuring, mutation and copied bindings", async () => {
  const source = `export async function compare() {
    const response = await fetch("${cdn}/record", { mode: "no-cors" });
    const { status: hidden, body: channel } = response;
    let code = 418;
    code = hidden;
    if (code === 200) return "unreachable";
    const copy = channel;
    return copy.getReader();
  }`
  const report = await run(STATUS, source, routes)
  const bad = report.findings.filter((item) => item.severity === "error")
  expect(bad).toHaveLength(2)
  expect(bad.map((item) => item.location)).toEqual(["main.ts:6:9", "main.ts:8:12"])
  expect(bad[0]?.meta).toMatchObject({ filter: "Opaque", actual: 0, wanted: 200, replay: { exposedStatus: 0, matches: false } })
  expect(bad[1]?.meta).toMatchObject({ filter: "Opaque", hasStream: false, operation: "getReader" })
  const safe = source.replace("code === 200", "code === 0").replace("return copy.getReader()", "return copy?.getReader()")
  const control = await run(STATUS, safe, routes)
  expect(control.findings).toEqual([])
  const visible = source.replace('mode: "no-cors"', 'mode: "cors"').replace("return copy.getReader()", "return copy?.getReader()")
  pass(await run(STATUS, visible, routes), STATUS, "StatusExposesHttpCode")
}, 65_000)

test("cold preflight distinguishes wildcard header permission from named Authorization", async () => {
  const source = `export async function read() { return await fetch("${cdn}/record", { headers: { Authorization: "Synthetic probe" } }); }`
  const scenario = (allow: string) => ({
    baseURL: app + "/",
    routes: {
      [cdn + "/record"]: {
        status: 200,
        body: "{}",
        headers: { "access-control-allow-origin": "*" },
        preflight: { headers: { "access-control-allow-origin": "*", "access-control-allow-headers": allow }, delayMs: 1 },
      },
    },
  })
  const denied = failure(await run(CORS, source, scenario("*")), CORS)
  expect(denied.meta?.constraint).toContain("PreflightAdmits(204, SameOrigin")
  expect(denied.meta).toMatchObject({ method: "GET", unsafeHeaders: ["authorization"], replay: { outcome: "preflight rejection" } })
  pass(await run(CORS, source, scenario("Authorization")), CORS, "PreflightAdmits")
}, 65_000)

test("distinct same-line body uses retain their own sites through a cross-module call", async () => {
  const source = {
    "reader.ts": `export const drain = async (record: Response) => await record.text();`,
    "main.ts": `import {drain as obtain} from "./reader"; export async function work() { const a = new Response("first"); const b = new Response("second"); await obtain(a); await obtain(b); await a.json().catch(() => null); await b.text().catch(() => null); }`,
  }
  const report = await run(BODY, source)
  const bad = report.findings.filter((item) => item.severity === "error")
  expect(bad).toHaveLength(2)
  expect(new Set(bad.map((item) => item.location)).size).toBe(2)
  expect(bad.map((item) => item.meta?.method)).toEqual(["json", "text"])
  expect(bad.every((item) => verifyEngineReceipt(item.receipt, BODY, ["bayleaf"]).ok)).toBe(true)
  const limited = await run(BODY, source, {}, { onlyFiles: new Set(["reader.ts"]) })
  pass(limited, BODY, "BodyAvailableAt")
  expect(limited.proved.every((item) => item.file === "reader.ts")).toBe(true)
}, 65_000)

test("for-await lowers byte-stream chunks and close, with a certificate for a longer cut", async () => {
  const left = [...Array.from({ length: 24 }, (_, i) => 65 + (i % 5)), 0xf0, 0x9f]
  const right = [0x98, 0x80, ...Array.from({ length: 24 }, (_, i) => 97 + (i % 5))]
  const source = `export async function process() {
    const input = new ReadableStream({ type: "bytes", start(out) {
      out.enqueue(new Uint8Array(${JSON.stringify(left)}));
      out.enqueue(new Uint8Array(${JSON.stringify(right)}));
      out.close();
    }});
    const decoder = new TextDecoder();
    let text = "";
    for await (const chunk of input) { text += decoder.decode(chunk); }
    return text;
  }`
  const bad = failure(await run(TEXT, source), TEXT)
  expect(bad.meta?.certificate).toContain("Utf8ByteValid")
  expect(bad.meta?.constraint).toContain("Utf8Equivalent")
  expect(bad.meta?.replay).toMatchObject({ baseline: expect.stringContaining("😀"), observed: expect.stringContaining("�") })
  const streamed = source.replace("decoder.decode(chunk)", "decoder.decode(chunk, {stream: true})").replace("return text", "return text + decoder.decode()")
  pass(await run(TEXT, streamed), TEXT, "Utf8Equivalent")
  const early = source.replace("text += decoder.decode(chunk);", "if (chunk.length > 0) break;")
  pass(await run(LOCK, early), LOCK, "Release(")
}, 65_000)

test("equal deadlines explore both DBM-feasible orders and certify only the failing retry lane", async () => {
  const source = `export async function work() {
    const deadline = AbortSignal.timeout(4);
    try { await fetch("/item", {signal: deadline}); } catch {
      await new Promise(resolve => setTimeout(resolve, 4));
      await fetch("/item", {signal: deadline});
    }
  }`
  const options = { routes: { "/item": [{ networkError: true }, { body: "{}" }] } }
  const report = await run(ABORT, source, options)
  const bad = failure(report, ABORT)
  expect(bad.meta).toMatchObject({ replay: { operation: "Attempt", time: 4, aborted: true } })
  const positive = source.replace('      await fetch("/item", {signal: deadline});', '      if (!deadline.aborted) await fetch("/item", {signal: deadline});')
  pass(await run(ABORT, positive, options), ABORT, "AbortHistorySafe")
})

test("an unavailable native engine cannot certify a reached body operation", async () => {
  const previous = process.env.BAYLEAF_PATH
  process.env.BAYLEAF_PATH = "/screenproof-fixture/absent-native-engine"
  try {
    const report = await run(BODY, 'export async function inspect() { return await new Response("{}").text(); }')
    expect(report.proved).toEqual([])
    expect(report.findings).toContainEqual(expect.objectContaining({ code: BODY, severity: "inconclusive", message: expect.stringContaining("not found") }))
    expect(report.coveredRuleIds.has(BODY)).toBe(false)
  } finally {
    if (previous === undefined) delete process.env.BAYLEAF_PATH
    else process.env.BAYLEAF_PATH = previous
  }
})

test("a dependent signal with a listener stays live through a retained external source", async () => {
  const source = `export function watch(parent: AbortSignal) {
    const joined = AbortSignal.any([parent]);
    const listener = () => {};
    joined.addEventListener("abort", listener);
  }`
  const bad = failure(await run(ABORT, source), ABORT)
  expect(bad.meta).toMatchObject({ reachable: false, active: true, outlives: true, retainedSources: [expect.any(Number)] })
  pass(
    await run(
      ABORT,
      source.replace('    joined.addEventListener("abort", listener);', '    joined.addEventListener("abort", listener); joined.removeEventListener("abort", listener);')
    ),
    ABORT,
    "ListenerReleased"
  )
})

test("response and request clones preserve metadata and independent body state", async () => {
  const request = `export async function inspect() {
    const source = new Request("https://screenproof.invalid/item", { method: "POST", body: "one" });
    const duplicate = source.clone();
    if (duplicate.method !== "POST") return await source.text();
    await source.text();
    return await duplicate.text();
  }`
  pass(await run(BODY, request), BODY, "BodyAvailableAt")
  const bad = request.replace("return await duplicate.text()", "return await source.text()")
  expect(failure(await run(BODY, bad), BODY).meta).toMatchObject({ role: "Request", replay: { error: "TypeError" } })
  const response = `export async function direct() {
    const response = Response.error();
    const alias = response.clone();
    if (alias.type === "error") return await alias.json();
  }`
  expect(failure(await run(STATUS, response), STATUS).meta).toMatchObject({ filter: "ErrorResponse", status: 0, hasStream: false })
})

test("body consumption queues a Fetch task that can race a ready timeout", async () => {
  const source = `export let displayed;
  export async function display() {
    const signal = AbortSignal.timeout(0);
    const result = await fetch("/value", {signal});
    const decoded = await result.json();
    displayed = decoded;
  }`
  const config = { routes: { "/value": { body: '{"value":42}' } } }
  const late = failure(await run(ABORT, source, config), ABORT)
  expect(late.location).toBe("main.ts:6:5")
  expect(late.meta?.replay).toMatchObject({ operation: "Commit", time: 0 })
  expect(late.meta?.input).toMatchObject({
    jobs: expect.arrayContaining([
      expect.objectContaining({ queue: "abort-timeout", time: 0 }),
      expect.objectContaining({ job: "complete Fetch body consumption", queue: "fetch", time: 0 }),
    ]),
  })
  pass(await run(ABORT, source.replace("displayed = decoded", "if (!signal.aborted) displayed = decoded"), config), ABORT, "AbortHistorySafe")
})
