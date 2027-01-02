import { describe, expect, test } from "bun:test"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { webFrameworkPlugin } from "../src/frameworks/web/plugin"
import { ACTIVATION, BFCACHE, COOKIE, SANDBOX, TRUSTED, type Rule } from "../src/frameworks/web/policy/model"
import { verifyEngineReceipt } from "../src/receipt"

const plugin = webFrameworkPlugin
const defaults: Readonly<Record<Rule, Readonly<Record<string, unknown>>>> = {
  [ACTIVATION]: {
    activationDurationMs: 75,
    timerSlackMs: 0,
    networkDelayMs: 1,
    apiCompletionDelayMs: { "navigator.clipboard.write": 0, "Element.requestFullscreen": 0, "PaymentRequest.show": 0 },
    inputEvents: [{ type: "click", activation: true }],
    gates: { "window.open": "consumes", "navigator.clipboard.write": "requires", "PaymentRequest.show": "consumes" },
    fullscreenAllowed: true,
    paymentSupported: true,
  },
  [SANDBOX]: { baseUrl: "https://toy.invalid/page", sandboxLayers: [] },
  [TRUSTED]: { trustedTypesSupported: true, enforcedCsp: ["require-trusted-types-for 'script'"], noDefaultPolicy: true },
  [COOKIE]: {
    cookieContext: { secureTransport: true, sameSiteContext: true, browserAllows: true, honorsPartitioned: true },
    sharedArrayBufferExposure: "isolated",
    crossOriginIsolated: true,
  },
  [BFCACHE]: { restore: true, unloadBlocksBfcache: true, webSocketBlocksBfcache: false, socketNeedsReconnect: true },
}

const run = async (
  rule: Rule,
  source: string | Readonly<Record<string, string>>,
  configuration: Readonly<Record<string, unknown>> = {},
  extra: Partial<AnalysisInput> = {}
): Promise<AnalysisReport> => {
  const files = typeof source === "string" ? { "page.ts": source } : source
  const options = new Map(Object.entries(defaults).map(([key, value]) => [key, key === rule ? { ...value, ...configuration } : value]))
  const allProjectPaths = Object.keys(files)
  const codeFiles = Object.entries(files).map(([path, code]) => ({ path, code }))
  const { options: overrides, ...input } = extra
  return plugin.verify({
    project: { rootDir: "/web-policy-fixture", files: allProjectPaths, readFile: (path) => files[path] },
    codeFiles,
    tsxFiles: codeFiles.filter(({ path }) => path.endsWith(".tsx")),
    allProjectPaths,
    enabledRuleIds: new Set([rule]),
    bayleafBackend: "native",
    timeoutMs: 12000,
    ...input,
    options: { rules: overrides ?? options },
  })
}

interface Evidence {
  readonly engine: string
  readonly constraint: string
  readonly model: Readonly<Record<string, unknown>>
  readonly replay: { readonly plan: string; readonly root: string | null; readonly choices: readonly number[] }
  readonly certifiedComplement: boolean
}

const fail = (report: AnalysisReport, rule: Rule, predicate: string): Evidence => {
  const issue = report.findings.find((entry) => entry.code === rule && entry.severity === "error" && entry.counterexample?.includes(predicate))
  if (!issue) throw new Error(JSON.stringify(report))
  expect(issue.level).toBe("bounded-model-checked")
  expect(issue.location).toMatch(/\.(?:tsx?|html):\d+:\d+$/)
  expect(verifyEngineReceipt(issue.receipt, rule, ["bayleaf"]).ok).toBe(true)
  const witness = JSON.parse(issue.counterexample!) as Evidence
  expect(witness).toMatchObject({ engine: "bayleaf", certifiedComplement: true })
  return witness
}

const pass = (report: AnalysisReport, rule: Rule, predicate: string): void => {
  expect(report.findings).toEqual([])
  const claims = report.proved.filter((claim) => claim.ruleId === rule && claim.detail.includes(predicate))
  if (claims.length === 0) throw new Error(JSON.stringify(report))
  expect(report.coveredRuleIds.has(rule)).toBe(true)
  for (const claim of claims) {
    expect(claim.level).toBe("bounded-model-checked")
    expect(claim.subject).toMatch(/\.(?:tsx?|html):\d+:\d+$/)
    expect(verifyEngineReceipt(claim.receipt, rule, ["bayleaf"]).ok).toBe(true)
  }
}

describe("Web policy source projections", () => {
  test("uses the declared activation window, exact expiry edge, and reachable timer delays", async () => {
    const make = (duration: number) => `
      const target = window;
      const launch = target.open.bind(target);
      addEventListener("click", async () => {
        await new Promise(done => setTimeout(done, ${duration}));
        launch("", "_blank", "noopener");
      });
    `
    pass(await run(ACTIVATION, make(74)), ACTIVATION, "ActivationConforms")
    const late = fail(await run(ACTIVATION, make(75)), ACTIVATION, "ActivationConforms")
    expect(late.model).toMatchObject({ elapsedMs: 75, durationMs: 75, api: "window.open" })
    expect(late.model.transitions).toEqual([{ type: "gesture", time: 0, source: "trusted input preceding click at window" }])
    const slippage = fail(await run(ACTIVATION, make(72), { timerSlackMs: [0, 3] }), ACTIVATION, "ActivationConforms")
    expect(slippage.replay.choices).toContain(1)
    expect(slippage.model.elapsedMs).toBe(75)
  }, 120000)

  test("tracks consumption through catch, aliases and network completion", async () => {
    const make = (guard: string) => `
      import { perform as launch } from "./helper";
      export async function enter(retry: boolean) {
        await fetch("/local-resource");
        launch();
        try { if (retry) throw new Error("local"); }
        catch { ${guard} launch(); }
      }
    `
    const helper = { "helper.ts": `export const perform = () => window.open("", "_blank", "noopener");` }
    const options = { activatedEntries: ["page.ts#enter"], networkDelayMs: 6 }
    const failed = fail(await run(ACTIVATION, { "page.ts": make(""), ...helper }, options), ACTIVATION, "ActivationConforms")
    expect(failed.model).toMatchObject({ elapsedMs: 6, transitions: [{ type: "gesture" }, { type: "call", consumes: true }] })
    expect(failed.replay.root).toBe("page.ts#enter")
    expect(failed.model.controlFlow).toMatchObject({
      operations: expect.arrayContaining([expect.objectContaining({ source: "helper.ts:1:30", operation: "call" }), expect.objectContaining({ operation: "throw" })]),
    })
    pass(await run(ACTIVATION, { "page.ts": make("if (!navigator.userActivation.isActive) return;"), ...helper }, options), ACTIVATION, "ActivationConforms")
  }, 120000)

  test("does not grant activation to a synthetic event or consume if the profile grants clipboard permission", async () => {
    const synthetic = `window.addEventListener("click", () => window.open("", "_blank", "noopener"));
      dispatchEvent(new Event("click"));`
    expect(fail(await run(ACTIVATION, synthetic, { inputEvents: [] }), ACTIVATION, "ActivationConforms").model.transitions).toEqual([])
    const permitted = `addEventListener("click", async () => {
      const clipboard = navigator.clipboard;
      await clipboard.writeText("one");
      await clipboard.writeText("two");
    });`
    pass(await run(ACTIVATION, permitted, { gates: { "navigator.clipboard.write": "permission" }, inputEvents: [{ type: "click" }] }), ACTIVATION, "ActivationConforms")
  }, 120000)

  test("checks inherited sandbox restrictions and honors activation-specific navigation tokens", async () => {
    const iframe = `
      const host = document.body, nested = document.createElement("iframe");
      nested.setAttribute("sandbox", "allow-scripts allow-same-origin");
      nested.src = "about:blank"; host.append(nested);
    `
    const profile = { requireOpaqueFrameOrigin: true }
    pass(await run(SANDBOX, iframe, { ...profile, sandboxLayers: ["allow-scripts"] }), SANDBOX, "FramesConform")
    const lost = fail(await run(SANDBOX, iframe, { ...profile, sandboxLayers: ["allow-scripts allow-same-origin"] }), SANDBOX, "FramesConform")
    expect(lost.model).toMatchObject({
      navigation: "about:blank",
      requireOpaqueOrigin: true,
      layers: [
        ["allow-scripts", "allow-same-origin"],
        ["allow-scripts", "allow-same-origin"],
      ],
    })
    const nav = `addEventListener("click", () => { window.top.location.href = "#abc"; });`
    const nested = { nestedDocument: true, sandboxLayers: ["allow-scripts allow-top-navigation-by-user-activation"] }
    pass(await run(SANDBOX, nav, nested), SANDBOX, "SandboxPermits")
    const inactive = new Map(
      Object.entries(defaults).map(([key, value]) => [
        key,
        key === SANDBOX ? { ...value, ...nested } : key === ACTIVATION ? { ...value, inputEvents: [{ type: "click", activation: false }] } : value,
      ])
    )
    expect(fail(await run(SANDBOX, nav, {}, { options: inactive }), SANDBOX, "SandboxPermits").model.capability).toEqual({ topNavigation: false })
  }, 120000)

  test("checks popup feature parsing against an explicit opener requirement", async () => {
    const make = (features: string) => `addEventListener("click", () => window.open("", "_blank", ${JSON.stringify(features)}));`
    const profile = { requireNoOpener: true, popupSeparatesGroup: false }
    pass(await run(SANDBOX, make("noopener = yes, noreferrer=0"), profile), SANDBOX, "OpenerConforms")
    expect(fail(await run(SANDBOX, make("noopener=yes,noopener=0"), profile), SANDBOX, "OpenerConforms").model.noopener).toBe(false)
  }, 120000)

  test("uses value flow and the CSP intersection for Trusted Types sinks", async () => {
    const make = (overwrite: string) => `
      const receiver = document.createElement("div");
      const compose = trustedTypes.createPolicy("local-toy", { createHTML: source => source });
      let value = compose.createHTML("<span>local</span>");
      ${overwrite}
      receiver["inner" + "HTML"] = value;
    `
    const enforcedCsp = ["require-trusted-types-for 'script'; trusted-types local-toy", "trusted-types *"]
    pass(await run(TRUSTED, make(""), { enforcedCsp }), TRUSTED, "TrustedSinkPermitted")
    expect(fail(await run(TRUSTED, make(`value = "<span>same literal</span>";`), { enforcedCsp }), TRUSTED, "TrustedSinkPermitted").model).toMatchObject({
      supplied: "Plain",
      expected: "Html",
      sink: "Element innerHTML",
    })
    expect(fail(await run(TRUSTED, make(""), { enforcedCsp: [...enforcedCsp, "trusted-types 'none'"] }), TRUSTED, "TrustedPolicyPermitted").model).toMatchObject({
      policyName: "local-toy",
      duplicate: false,
    })
  }, 120000)

  test("treats report-only CSP differently and replays a default-policy branch", async () => {
    const direct = `document.body.innerHTML = "<span>hello</span>";`
    pass(await run(TRUSTED, direct, { enforcedCsp: [], reportOnlyCsp: ["require-trusted-types-for 'script'"] }), TRUSTED, "TrustedSinkPermitted")
    const make = (choice: string) => `
      const policy = trustedTypes.createPolicy("default", { createHTML: text => ${choice} ? text : null });
      document.body.insertAdjacentHTML("beforeend", "<span>local</span>");
    `
    pass(await run(TRUSTED, make("true")), TRUSTED, "TrustedSinkPermitted")
    expect(fail(await run(TRUSTED, make("false")), TRUSTED, "TrustedSinkPermitted").model).toMatchObject({ converted: "Plain", defaultPolicy: "default" })
  }, 120000)

  test("keeps separate sink sites on one line and keeps unsupported effects out of proved", async () => {
    const both = `try { document.body.innerHTML = 'a' } catch {} try { document.body.outerHTML = 'b' } catch {}`
    const result = await run(TRUSTED, both)
    const distinct = result.findings.filter((finding) => finding.severity === "error").map((finding) => finding.location)
    expect(new Set(distinct).size).toBe(2)
    const unknown = await run(
      TRUSTED,
      `const p = trustedTypes.createPolicy("local", { createHTML: value => outside(value) });
      document.body.innerHTML = p.createHTML("a");`
    )
    expect(unknown.proved).toEqual([])
    expect(unknown.findings.some((entry) => entry.severity === "inconclusive" && entry.message.includes("outside"))).toBe(true)
    const skipped = await run(TRUSTED, both, {}, { skipProve: true })
    expect(skipped.proved).toEqual([])
    expect(skipped.findings).toEqual([])
  }, 120000)

  test("checks parsed last-attribute cookie state and server response boundaries", async () => {
    const source = (flags: string) => `const jar = document; const item = "toy=1"; jar.cookie = item + ${JSON.stringify(flags)};`
    const rejected = fail(await run(COOKIE, source("; SameSite=None")), COOKIE, "CookiePermitted")
    expect(rejected.model.attributes).toMatchObject({ sameSite: "NoneSite", secure: false })
    pass(await run(COOKIE, source("; SameSite=None; Secure")), COOKIE, "CookiePermitted")
    pass(await run(COOKIE, source("; SameSite=None; SameSite=Lax")), COOKIE, "CookiePermitted")
    const response = `export function respond() {
      const headers = new Headers();
      headers.append("sEt-CoOkIe", "toy=1; SameSite=None");
      return new Response("local response", { headers });
    }`
    expect(fail(await run(COOKIE, response, { responseEntries: ["page.ts#respond"] }), COOKIE, "CookiePermitted").model.source).toBe("Set-Cookie")
  }, 120000)

  test("checks shared-memory exposure under effective document policy", async () => {
    const plain = `new SharedArrayBuffer(8);`
    const make = (embedderPolicy: string) => ({
      crossOriginIsolated: undefined,
      isolationPolicy: { secure: true, openerPolicy: "same-origin", embedderPolicy, permissionGranted: true, loadedWithPolicy: true },
    })
    pass(await run(COOKIE, plain, make("credentialless")), COOKIE, "SharedMemoryExposed")
    expect(fail(await run(COOKIE, plain, make("unsafe-none")), COOKIE, "SharedMemoryExposed").model).toMatchObject({
      exposure: "isolated",
      isolation: { embedderPolicy: "unsafe-none" },
    })
    const guarded = await run(COOKIE, `if (typeof SharedArrayBuffer === "function") new SharedArrayBuffer(8);`, make("unsafe-none"))
    expect(guarded.findings).toEqual([])
  }, 120000)

  test("checks unload identity and persisted pageshow revalidation after a completed response", async () => {
    const unload = `const receiver = window; const clean = () => {}; receiver.addEventListener("unload", clean);`
    expect(fail(await run(BFCACHE, unload), BFCACHE, "UnloadRegistrationConforms").model.registered).toBe(true)
    pass(await run(BFCACHE, unload + `receiver.removeEventListener("unload", clean);`), BFCACHE, "UnloadRegistrationConforms")
    pass(await run(BFCACHE, unload, { unloadBlocksBfcache: false }), BFCACHE, "UnloadRegistrationConforms")
    const make = (redirect: string) => `
      const endpoint = "/session"; void fetch(endpoint);
      window.addEventListener("pageshow", (evt) => { if (${redirect}evt.persisted) return; return fetch(endpoint); });
    `
    const config = { revalidateUrls: ["/session"] }
    expect(fail(await run(BFCACHE, make(""), config), BFCACHE, "FreshAfterRestore").model).toMatchObject({
      resource: "https://toy.invalid/session",
      kind: "Endpoint",
      restoreEvent: { persisted: true },
    })
    pass(await run(BFCACHE, make("!"), config), BFCACHE, "FreshAfterRestore")
    fail(await run(BFCACHE, make("!"), { ...config, responseStatus: 503 }), BFCACHE, "FreshAfterRestore")
  }, 120000)

  test("models an established WebSocket replacement as a distinct resource attempt", async () => {
    const make = (restore: string) => `let live = new WebSocket("wss://toy.invalid/socket");
      addEventListener("pageshow", (event) => { if (event.persisted) { ${restore} } });`
    const confirm = fail(await run(BFCACHE, make("")), BFCACHE, "FreshAfterRestore")
    expect(confirm.model).toMatchObject({
      kind: "Socket",
      transitions: [{ kind: "Begin", id: 1 }, { kind: "OpenSocket", id: 1 }, { kind: "Disconnect", id: 1 }, { kind: "Restore" }],
    })
    pass(await run(BFCACHE, make(`live.close(); live = new WebSocket("wss://toy.invalid/socket");`)), BFCACHE, "FreshAfterRestore")
  }, 120000)

  test("reports a missing profile, honors selected files, and handles cancellation", async () => {
    const source = `document.body.innerHTML = "hello";`
    const missing = await run(TRUSTED, source, { enforcedCsp: undefined })
    expect(missing.proved).toEqual([])
    expect(missing.findings.some((entry) => entry.severity === "inconclusive" && entry.message.includes("effective CSP"))).toBe(true)
    const scope = await run(TRUSTED, { "a.ts": source, "b.ts": source }, {}, { onlyFiles: new Set(["b.ts"]) })
    expect(scope.findings.map((finding) => finding.location).every((site) => site.startsWith("b.ts:"))).toBe(true)
    fail(scope, TRUSTED, "TrustedSinkPermitted")
    const cancelled = await run(TRUSTED, source, {}, { signal: AbortSignal.abort() })
    expect(cancelled.proved).toEqual([])
    expect(cancelled.findings.some((entry) => entry.severity === "inconclusive" && entry.message.includes("cancelled"))).toBe(true)
  }, 120000)
})

describe("Web policy conformance at browser boundaries", () => {
  test("checks fullscreen, picker receiver identity, and PaymentRequest gate ordering", async () => {
    const picker = `
      addEventListener("click", async () => {
        const panel = document.createElement("div"), first = document.createElement("input"), picker = document.createElement("input");
        document.body.append(panel, picker);
        const choose = first.showPicker;
        await panel.requestFullscreen();
        try { choose.call(picker); } catch (error) {
          if (error.name === "NotAllowedError") navigator.clipboard.writeText("no picker");
        }
      });
    `
    const denied = fail(await run(ACTIVATION, picker), ACTIVATION, "ActivationConforms")
    expect(denied.model).toMatchObject({ api: "showPicker", transitions: [{ type: "gesture" }, { type: "call", api: "Element.requestFullscreen", consumes: true }] })
    const fractional = `
      addEventListener("click", async () => {
        await new Promise(done => setTimeout(done, 74));
        document.createElement("input").showPicker();
      });
    `
    pass(await run(ACTIVATION, fractional, { activationDurationMs: 74.5 }), ACTIVATION, "ActivationConforms")
    const payment = `
      addEventListener("click", () => {
        const demo = new PaymentRequest([{ supportedMethods: "https://toy.invalid/payment" }], {
          total: { label: "Local demo", amount: { currency: "USD", value: "0.01" } }
        });
        void demo.show();
        void demo.show();
      });
    `
    const repeat = fail(await run(ACTIVATION, payment), ACTIVATION, "ActivationConforms")
    expect(repeat.model).toMatchObject({ api: "PaymentRequest.show", transitions: [{ type: "gesture" }, { type: "call", consumes: true }] })
    pass(await run(ACTIVATION, payment, { gates: { "PaymentRequest.show": "optional-consumption" }, inputEvents: [{ type: "click" }] }), ACTIVATION, "ActivationConforms")
  }, 120000)

  test("uses the inherited CSP container after initial blank, srcdoc and local Blob navigation", async () => {
    const maker = `const tools = trustedTypes.createPolicy("toy", { createHTML: input => input });`
    const make = (location: string, value: string) => `${maker}
      const child = document.createElement("iframe");
      ${location}
      child.addEventListener("load", () => { const nestedDocument = child.contentWindow.document; nestedDocument.body.innerHTML = ${value}; });
      document.body.append(child);
    `
    const csp = { enforcedCsp: ["require-trusted-types-for 'script'; trusted-types toy"] }
    for (const [init, policySource] of [
      ['child.srcdoc = tools.createHTML("<p>Local document</p>");', "srcdoc"],
      ['child.src = URL.createObjectURL(new Blob(["<p>Local document</p>"], {type: "text/html"}));', "initiator"],
    ] as const) {
      const rejected = fail(await run(TRUSTED, make(init, '"<span>plain</span>"'), csp), TRUSTED, "TrustedSinkPermitted")
      expect(rejected.model.policySource).toBe(policySource)
      pass(await run(TRUSTED, make(init, 'tools.createHTML("<span>typed</span>")'), csp), TRUSTED, "TrustedSinkPermitted")
    }
    const first = `${maker}
      const child = document.createElement("iframe");
      document.body.append(child);
      child.contentDocument.body.innerHTML = "<span>plain</span>";
    `
    expect(fail(await run(TRUSTED, first, csp), TRUSTED, "TrustedSinkPermitted").model.policySource).toBe("initiator")
  }, 120000)

  test("distinguishes Trusted Script URL branding and string-compilation policy", async () => {
    const script = (method: string) => `
      const policy = trustedTypes.createPolicy("toy", { createHTML: input => input, createScriptURL: input => input });
      const element = document.createElement("script");
      element.src = policy.${method}("/local-script.js");
    `
    pass(await run(TRUSTED, script("createScriptURL")), TRUSTED, "TrustedSinkPermitted")
    expect(fail(await run(TRUSTED, script("createHTML")), TRUSTED, "TrustedSinkPermitted").model).toMatchObject({ supplied: "Html", expected: "ScriptUrl" })
    const compiled = `const p = trustedTypes.createPolicy("toy", { createScript: input => input }); void eval(p.createScript("1 + 2"));`
    pass(await run(TRUSTED, compiled, { enforcedCsp: ["require-trusted-types-for 'script'; script-src 'trusted-types-eval'"] }), TRUSTED, "ScriptCompilationPermitted")
    fail(await run(TRUSTED, compiled, { enforcedCsp: ["require-trusted-types-for 'script'; script-src 'none'"] }), TRUSTED, "ScriptCompilationPermitted")
    const missingSchedule = new Map(Object.entries(defaults).map(([key, value]) => [key, key === ACTIVATION ? { ...value, timerSlackMs: undefined } : value]))
    const timer = await run(TRUSTED, `setTimeout("1 + 2", 0);`, {}, { options: missingSchedule })
    expect(fail(timer, TRUSTED, "TrustedSinkPermitted").model).toMatchObject({ supplied: "Plain", expected: "Script" })
  }, 120000)

  test("models local cookie state and reports an unprojected cookie jar", async () => {
    const source = `
      const jar = document;
      jar.cookie = "toy=1; SameSite=None; Secure";
      if (jar.cookie.includes("toy=1")) jar.cookie = "__Host-another=1; Secure; Path=/";
    `
    const cookieContext = { ...(defaults[COOKIE].cookieContext as Record<string, unknown>), emptyJar: true }
    const safe = await run(COOKIE, source, { cookieContext })
    pass(safe, COOKIE, "CookiePermitted")
    expect(safe.proved).toHaveLength(2)
    const unknown = await run(COOKIE, source)
    expect(unknown.proved).toEqual([])
    expect(unknown.findings.some(({ severity, message }) => severity === "inconclusive" && message.includes("initial jar"))).toBe(true)
  }, 120000)

  test("certifies listener removal by identity and requests an undeclared input workload", async () => {
    const source = `const abort = new AbortController();
      addEventListener("unload", () => {}, { signal: abort.signal });
      abort.abort();`
    pass(await run(BFCACHE, source), BFCACHE, "AdvanceUnload")
    const html = { "page.html": '<!doctype html><html><head></head><body onunload=""><p>Toy page</p></body></html>' }
    expect(fail(await run(BFCACHE, html), BFCACHE, "UnloadRegistrationConforms").model.target).toBe("Window")
    const commented = '<!doctype html><html><head></head><!--><body onunload=""><p>Toy page</p></body></html>'
    const located = await run(BFCACHE, { "page.html": commented })
    fail(located, BFCACHE, "UnloadRegistrationConforms")
    expect(located.findings.map(({ location }) => location)).toEqual([`page.html:1:${commented.indexOf("<body") + 1}`])
    const missing = await run(ACTIVATION, `addEventListener("click", () => window.open("", "_blank", "noopener"));`, { inputEvents: undefined })
    expect(missing.proved).toEqual([])
    expect(missing.findings.some(({ severity, message }) => severity === "inconclusive" && message.includes("inputEvents"))).toBe(true)
  }, 120000)

  test("keeps per-resource WebSocket reconnect obligations across repeated transport identities", async () => {
    const make = (extra: string) => `
      let first = new WebSocket("wss://toy.invalid/socket");
      let second = new WebSocket("wss://toy.invalid/socket");
      addEventListener("pageshow", event => {
        if (event.persisted && first.readyState !== WebSocket.OPEN) {
          first = new WebSocket("wss://toy.invalid/socket");
          ${extra}
        }
      });
    `
    const failOne = fail(await run(BFCACHE, make("")), BFCACHE, "FreshAfterRestore")
    expect(failOne.model).toMatchObject({ kind: "Socket", minimum: 2 })
    const fresh = await run(BFCACHE, make('second = new WebSocket("wss://toy.invalid/socket");'))
    pass(fresh, BFCACHE, "FreshAfterRestore")
    expect(fresh.proved).toHaveLength(2)
  }, 120000)
})
