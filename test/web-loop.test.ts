import { expect, test } from "bun:test"
import { mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import type { AnalysisReport } from "../src/kernel/analysis"
import type { FrameworkVerifyContext } from "../src/frameworks/types"
import { webFrameworkPlugin } from "../src/frameworks/web/plugin"
import { CAUSE, DRIFT, RACE, REJECT, STARVE, type LoopRule } from "../src/frameworks/web/loop/model"
import { verifyEngineReceipt } from "../src/receipt"
import { createVcCache, type VcCache } from "../src/verify/cache"

const run = async (rule: LoopRule, source: string | Readonly<Record<string, string>>, opts: Partial<FrameworkVerifyContext> = {}): Promise<AnalysisReport> => {
  const files: Readonly<Record<string, string>> = typeof source === "string" ? { "main.ts": source } : source
  return webFrameworkPlugin.verify({
    codeFiles: [],
    tsxFiles: [],
    allProjectPaths: Object.keys(files),
    project: { rootDir: "/web-loop-fixture", files: Object.keys(files), readFile: (path) => files[path] },
    enabledRuleIds: new Set([rule]),
    timeoutMs: 10_000,
    bayleafBackend: "native",
    ...opts,
  })
}

const finding = (report: AnalysisReport, rule: LoopRule, predicate: string) => {
  const result = report.findings.find((item) => item.code === rule && item.severity !== "inconclusive" && String(item.meta?.constraint).includes(predicate))
  if (result === undefined) throw new Error(JSON.stringify(report, undefined, 2))
  expect(result.level).toBe("bounded-model-checked")
  expect(verifyEngineReceipt(result.receipt, rule, ["bayleaf"]).ok).toBe(true)
  expect(result.receipt?.projection).toBe("violated")
  expect(result.meta?.replay).toBeArray()
  expect(report.proved.some((claim) => claim.ruleId === rule && claim.subject === result.location)).toBe(false)
  return result
}

const proof = (report: AnalysisReport, rule: LoopRule, predicate: string) => {
  expect(report.findings).toEqual([])
  expect(report.coveredRuleIds.has(rule)).toBe(true)
  const result = report.proved.find((item) => item.ruleId === rule && item.detail?.includes(predicate))
  if (result === undefined) throw new Error(JSON.stringify(report, undefined, 2))
  expect(result.level).toBe("bounded-model-checked")
  expect(verifyEngineReceipt(result.receipt, rule, ["bayleaf"]).ok).toBe(true)
  expect(result.receipt?.projection).toBe("holds")
  return result
}

const page = (body: string): string => '<!doctype html><html><head><script type="module" src="./main.ts"></script></head><body>' + body + "</body></html>"

test("orders MessagePort, timer and microtask state operations by their real receivers and queues", async () => {
  const init = `const state = {ready: false}; const alias = state; const channel = new MessageChannel();
  const {port1: sender, port2: receiver} = channel;
  receiver.addEventListener("message", () => console.log(state.ready)); receiver.start();`
  const fail = await run(RACE, init + `setTimeout(() => {alias.ready = true}, 0); sender.postMessage(null);`)
  const race = finding(fail, RACE, "ReadStable")
  expect(race.location).toMatch(/^main\.ts:3:/)
  expect(race.meta).toMatchObject({ first: { mode: "read", source: "Port" }, earlier: { mode: "write", source: "Timer" } })
  proof(await run(RACE, init + `const post = () => sender.postMessage(null); queueMicrotask(() => { alias.ready = true; post(); });`), RACE, "ReadStable")
  const network = await run(
    RACE,
    `let pending = false;
    fetch('data:text/plain,sample').then(() => { pending = true });
    setTimeout(() => Promise.resolve().then(() => console.log(pending)), 0);`
  )
  const asynchronous = finding(network, RACE, "ReadStableAcrossSwap")
  expect(asynchronous.meta).toMatchObject({ first: { source: "Microtask" }, earlier: { source: "Microtask" } })
}, 60_000)

test("replays pointer press, default focus, blur, and the original click receiver", async () => {
  const html = page('<input id="account"><button id="apply" type="button">Apply</button>')
  const start = `const original = document.getElementById("account")!;
  const apply = document.getElementById("apply")!;
  original.focus();
  apply.addEventListener("click", () => console.log("apply"));
  original.addEventListener("blur", () => {`
  const bad = finding(await run(RACE, { "index.html": html, "main.ts": start + `apply.remove(); });` }), RACE, "ClickDelivered")
  expect(bad.location).toMatch(/^main\.ts:4:/)
  expect(bad.meta?.click).toMatchObject({ before: true, after: false, events: expect.arrayContaining(["pointerdown", "blur"]) })
  proof(await run(RACE, { "index.html": html, "main.ts": start + `original.remove(); });` }), RACE, "ClickDelivered")
}, 60_000)

test("uses a DBM for arbitrary timer delay and the nesting clamp", async () => {
  const clock = `const begun = performance.now(); const schedule = window.setTimeout;
    schedule(() => { const elapsed = performance.now() - begun; if (elapsed === 2) console.log(elapsed); }, 2);`
  const delayed = finding(await run(DRIFT, clock), DRIFT, "TimerStableAt")
  expect(delayed.meta).toMatchObject({ elapsed: 2.125, nominal: true, result: false, scheduleEngine: "exact-dbm", timer: { requested: 2, minimum: 2 } })
  proof(await run(DRIFT, clock.replace("elapsed === 2", "elapsed >= 2")), DRIFT, "TimerStableAt")
  const fractional = finding(await run(DRIFT, clock.replace("elapsed === 2", "elapsed < 2.2")), DRIFT, "TimerStableAt")
  expect(fractional.meta).toMatchObject({ elapsed: 2.25, elapsedTicks: 18 })
  const repeated = `function repeat(depth: number) {
    const begun = Date.now();
    setTimeout(() => { if (depth < 6) repeat(depth + 1); else Date.now() - begun === 0; }, 0);
  } repeat(0);`
  const clamp = finding(await run(DRIFT, repeated), DRIFT, "TimerWindow(0, 6)")
  expect(clamp.meta).toMatchObject({ timer: { nesting: 6, requested: 0, minimum: 4 }, elapsed: 4 })
}, 90_000)

test("a protected event is a cause both as promise settler and as reaction registrar", async () => {
  const html = page('<button id="control" type="button">Cancel</button>')
  const setup = `const gate = Promise.withResolvers<void>(); const target = document.getElementById("control")!;
  const persist = () => localStorage.setItem("color", "blue");`
  const settle =
    setup +
    `
  gate.promise.then(persist);
  /** @screenproof-no-effects */
  function dismiss() { const complete = gate.resolve; complete(); }
  target.addEventListener("click", dismiss);`
  const effect = finding(await run(CAUSE, { "index.html": html, "main.ts": settle }), CAUSE, "NoCausalEffects")
  expect(effect.meta?.effect).toMatchObject({ kind: "storage write", target: "localStorage:color" })
  const path = effect.meta?.path as readonly { readonly label: string }[]
  expect(path.map(({ label }) => label)).toContain("Run promise reaction")
  const register =
    setup +
    `
  setTimeout(() => gate.resolve(), 1);
  /** @screenproof-no-effects */
  function dismiss() { gate.promise.then(() => setTimeout(persist, 0)); }
  target.addEventListener("click", dismiss);`
  finding(await run(CAUSE, { "index.html": html, "main.ts": register }), CAUSE, "NoCausalEffects")
  const safe = settle.replace("const complete = gate.resolve; complete();", "console.log('closed');").replace("gate.promise.then(persist);", "setTimeout(persist, 0);")
  proof(await run(CAUSE, { "index.html": html, "main.ts": safe }), CAUSE, "NoCausalEffects")
}, 90_000)

test("distinguishes microtask recurrence from finite updates and observer delivery depth", async () => {
  const loop = `let left = 3; function cycle() { if (left > 0) { queueMicrotask(cycle); } } queueMicrotask(cycle);`
  const starved = finding(await run(STARVE, loop), STARVE, "MicrotasksTerminate")
  expect(starved.meta?.recurrence).toBeArray()
  proof(await run(STARVE, loop.replace("if (left > 0)", "if (--left > 0)")), STARVE, "MicrotasksTerminate")
  const deadCounter = `let counter = 0; function tick() { counter++; queueMicrotask(tick); } queueMicrotask(tick);`
  const quotient = finding(await run(STARVE, deadCounter), STARVE, "MicrotasksTerminate")
  expect(quotient.meta?.closedNumberSlots).toMatchObject([{ updates: [{ operation: "++" }] }])
  proof(await run(STARVE, deadCounter.replace("queueMicrotask(tick); }", "if (counter < 3) queueMicrotask(tick); }")), STARVE, "MicrotasksTerminate")
  const promise = `const again = () => { Promise.resolve().then(again); }; Promise.resolve().then(again);`
  finding(await run(STARVE, promise), STARVE, "MicrotasksTerminate")
  const chained = `const again = () => Promise.resolve().then(again); again();`
  const adopting = finding(await run(STARVE, chained), STARVE, "MicrotasksTerminate")
  expect(adopting.counterexample).toContain("Adopt promise")
  const mutation = `const node = document.createElement("div"); document.body.append(node);
    const watcher = new MutationObserver(() => node.setAttribute("data-step", "done"));
    watcher.observe(node, {attributes: true}); node.setAttribute("data-step", "done");`
  finding(await run(STARVE, mutation), STARVE, "MicrotasksTerminate")
  proof(
    await run(
      STARVE,
      mutation.replace("() => node.setAttribute", "() => other.setAttribute").replace("const watcher", "const other = document.createElement('div'); const watcher")
    ),
    STARVE,
    "MicrotasksTerminate"
  )
  const resize = `const node = document.createElement("div"); node.style.width = "10px"; node.style.height = "10px"; document.body.append(node);
    const watcher = new ResizeObserver(() => { node.style.width = "20px"; }); watcher.observe(node);`
  const skipped = finding(await run(STARVE, resize), STARVE, "ResizeDeliverySafe")
  expect(skipped.meta).toMatchObject({ phase: "render update", resize: { before: "10x10", after: "20x10", delivered: false } })
  proof(await run(STARVE, resize.replace('node.style.width = "20px";', "watcher.disconnect();")), STARVE, "ResizeDeliverySafe")
}, 120_000)

test("models rejection propagation, immediate awaits, and a later rejection notification task", async () => {
  const late = `const original = Promise.reject("fixture"); const alias = original;
  setTimeout(() => alias.catch(() => {}), 0);`
  const outside = finding(await run(REJECT, late), REJECT, "RejectionSafe")
  expect(outside.meta?.promise).toMatchObject({ notificationQueued: true, rejected: expect.any(Number), checkpoint: expect.any(Number), dispatched: expect.any(Number) })
  proof(await run(REJECT, late.replace("setTimeout(() => alias.catch(() => {}), 0)", "queueMicrotask(() => alias.catch(() => {}))")), REJECT, "RejectionSafe")
  proof(await run(REJECT, `async function enter() { const promise = Promise.reject("x"); await Promise.resolve(); promise.catch(() => {}); } enter();`), REJECT, "RejectionSafe")
  const chain = finding(await run(REJECT, `const parent = Promise.reject("x"); parent.then(() => {});`), REJECT, "RejectionSafe")
  expect(chain.location).not.toBe("main.ts:1:16")
}, 90_000)

test("retains independent same-line witnesses and reports unavailable evidence", async () => {
  const twice = await run(REJECT, `Promise.reject("one"); Promise.reject("two");`)
  const bad = twice.findings.filter(({ severity }) => severity === "error")
  expect(bad).toHaveLength(2)
  expect(new Set(bad.map(({ location }) => location)).size).toBe(2)
  const opaque = await run(REJECT, `const p = Promise.reject("x"); declare function outside(p: Promise<never>): void; outside(p);`)
  expect(opaque.findings.some(({ severity }) => severity === "inconclusive")).toBe(true)
  expect(opaque.proved).toEqual([])
  const cancelled = await run(REJECT, `Promise.reject("x");`, { signal: AbortSignal.abort() })
  expect(cancelled.findings.some(({ severity }) => severity === "inconclusive")).toBe(true)
  const disabled = await run(REJECT, `Promise.reject("x");`, { skipSmt: true })
  expect(disabled.findings.some(({ severity }) => severity === "inconclusive")).toBe(true)
  const filtered = await run(REJECT, `Promise.reject("x");`, { onlyFiles: new Set(["unrelated.ts"]) })
  expect(filtered.findings).toEqual([])
  expect(filtered.coveredRuleIds.size).toBe(0)
}, 60_000)

test("resolves CSS visibility, receiver selectors, and bounded appearance changes before trusted input", async () => {
  const html = page('<div class="dialog"><input id="field"><button id="go" type="button">Go</button></div>')
  const program = `const input = document.querySelector(".dialog > input")!; const button = document.querySelector(".dialog button")!;
    input.focus();
    input.addEventListener("blur", () => button.remove());
    button.addEventListener("click", () => console.log("clicked"));`
  const visible = { "main.ts": program, "index.html": html.replace("</head>", "<style>.dialog > button { color: green; }</style></head>") }
  finding(await run(RACE, visible), RACE, "ClickDelivered")
  const hidden = { "main.ts": program, "index.html": html.replace("</head>", "<style>.dialog > button { display: none; }</style></head>") }
  const unavailable = await run(RACE, hidden)
  expect(unavailable.findings).toEqual([])
  expect(unavailable.proved).toEqual([])
  const unsupported = { "main.ts": program, "index.html": html.replace("</head>", "<style>.dialog > button { position: fixed; }</style></head>") }
  const unknown = await run(RACE, unsupported)
  expect(unknown.findings.some((item) => item.severity === "inconclusive" && item.message.includes("spatial hit testing"))).toBe(true)
}, 60_000)

test("tracks a timer through pending-promise settlement and an animation frame", async () => {
  const program = `const start = performance.now();
  new Promise(resolve => setTimeout(resolve, 5)).then(() => requestAnimationFrame((stamp) => stamp - start <= 5));`
  const result = finding(await run(DRIFT, program), DRIFT, "TimerStableAt")
  expect(result.meta).toMatchObject({ elapsed: 5.125, timer: { minimum: 5 } })
  proof(await run(DRIFT, program.replace("<= 5", ">= 5")), DRIFT, "TimerStableAtAll")
  const budget = await run(DRIFT, program, { maxZones: 0 })
  expect(budget.findings.some((item) => item.severity === "inconclusive" && item.message.includes("zone bound"))).toBe(true)
}, 60_000)

test("finds effects of a late-installed event listener and of the rejection it causes", async () => {
  const html = page('<button id="after" type="button">Dismiss</button>')
  const source = `const control = document.getElementById("after")!;
  addEventListener("unhandledrejection", () => localStorage.setItem("reported", "yes"));
  setTimeout(() => {
    /** @screenproof-no-effects */
    function close() { Promise.reject("after setup"); }
    control.addEventListener("click", close);
  }, 5);`
  const result = finding(await run(CAUSE, { "index.html": html, "main.ts": source }), CAUSE, "NoCausalEffects")
  expect(result.meta?.effect).toMatchObject({ kind: "storage write", target: "localStorage:reported" })
  expect(result.meta?.path).toEqual(expect.arrayContaining([expect.objectContaining({ label: "Dispatch promise rejection" })]))
  const control = source.replace('Promise.reject("after setup");', 'Promise.reject("after setup").catch(() => {});')
  proof(await run(CAUSE, { "index.html": html, "main.ts": control }), CAUSE, "NoCausalEffects")
}, 60_000)

test("keeps the clock obligation incomplete when the native engine cannot start", async () => {
  const child = Bun.spawn(
    [
      process.execPath,
      "-e",
      `
      import { webFrameworkPlugin } from "./src/frameworks/web/plugin";
      const rule = "web/timer-throttle-drift";
      const source = 'const began = performance.now(); setTimeout(() => performance.now() - began >= 1, 1);';
      const project = { rootDir: "/clock-fixture", files: ["page.ts"], readFile: () => source };
      console.log(JSON.stringify(await webFrameworkPlugin.verify({
        project, codeFiles: [], tsxFiles: [], allProjectPaths: project.files,
        enabledRuleIds: new Set([rule]), bayleafBackend: "native",
      })));
    `,
    ],
    { env: { ...process.env, BAYLEAF_PATH: "/nonexistent/screenproof-loop-bayleaf" }, stdout: "pipe", stderr: "pipe" }
  )
  const [stdout, errors, status] = await Promise.all([new Response(child.stdout).text(), new Response(child.stderr).text(), child.exited])
  expect({ status, errors }).toMatchObject({ status: 0 })
  const report = JSON.parse(stdout) as AnalysisReport
  expect(report.findings).toContainEqual(
    expect.objectContaining({
      code: DRIFT,
      severity: "inconclusive",
      level: "unverified",
      message: expect.stringContaining("native bayleaf binary not found"),
    })
  )
  expect(report.proved).toEqual([])
}, 40_000)

test("reuses the same verified projection and invalidates it when the timer inputs change", async () => {
  const temp = mkdtempSync(join(tmpdir(), "screenproof-loop-cache-"))
  try {
    const delegate = createVcCache({ diskDir: temp })
    let hits = 0
    const cache: VcCache = {
      ...delegate,
      get(key) {
        const found = delegate.get(key)
        if (found !== undefined) hits += 1
        return found
      },
    }
    const source = `const now = performance.now(); setTimeout(() => performance.now() - now >= 2, 2);`
    const cold = proof(await run(DRIFT, source, { cache }), DRIFT, "TimerStableAtAll")
    expect(hits).toBe(0)
    const warm = proof(await run(DRIFT, source, { cache }), DRIFT, "TimerStableAtAll")
    expect(hits).toBeGreaterThan(0)
    expect(warm.receipt?.queryDigest).toBe(cold.receipt?.queryDigest)
    const changed = finding(await run(DRIFT, source.replace(">= 2", "<= 2"), { cache }), DRIFT, "TimerStableAt")
    expect(changed.receipt?.queryDigest).not.toBe(warm.receipt?.queryDigest)
  } finally {
    rmSync(temp, { recursive: true, force: true })
  }
}, 60_000)
