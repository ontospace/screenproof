import { describe, expect, test } from "bun:test"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { navRules, runNav } from "../src/frameworks/web/nav"
import { BLOB, FORM, HISTORY, NAVIGATION, type Rule } from "../src/frameworks/web/nav/model"
import { verifyEngineReceipt } from "../src/receipt"
import { sourceBatch } from "../src/standard/define"

const plugin = sourceBatch("web-navigation-test", navRules, "source", runNav)
const run = async (code: Rule, sources: Readonly<Record<string, string>>, options: Partial<AnalysisInput> = {}): Promise<AnalysisReport> =>
  plugin.rules
    .find((entry) => entry.id === code)!
    .analysis!.run({
      project: { rootDir: "/web-navigation-fixture", files: Object.keys(sources), readFile: (file) => sources[file] },
      enabledRuleIds: new Set([code]),
      bayleafBackend: "native",
      timeoutMs: 12500,
      ...options,
    })

const direct = async (rule: Rule, source: string, options: Partial<AnalysisInput> = {}): Promise<AnalysisReport> => run(rule, { "page.ts": source }, options)
const policy = {
  options: new Map([[NAVIGATION, { baseUrl: "https://inside.invalid/app", allowedOrigins: ["https://inside.invalid"], allowedSchemes: ["https:"] }]]),
}
const historyInput = `const h = window.history; h.pushState({ step: 1 }, "", "#initial");`
const baseForm = `const form = document.createElement('form'); document.body.append(form);`
const baseBlob = `const images = new Image(); const token = URL.createObjectURL(new Blob(['demo'], {type: 'image/svg+xml'}));`

interface Counterexample {
  readonly engine: string
  readonly constraint: string
  readonly model: Record<string, unknown>
  readonly certifiedComplement: boolean
}

const witness = (report: AnalysisReport, rule: Rule, site?: RegExp): Counterexample => {
  const found = report.findings.find((finding) => finding.code === rule && finding.severity !== "inconclusive" && (!site || site.test(finding.location)))
  expect(found?.location).toMatch(/\.(?:ts|tsx|html):\d+:\d+/)
  expect(found?.level).toBe(rule === NAVIGATION ? "smt-proved" : "bounded-model-checked")
  expect(verifyEngineReceipt(found?.receipt, rule, ["bayleaf"]).ok).toBe(true)
  const result = JSON.parse(found!.counterexample!) as Counterexample
  expect(result).toMatchObject({ engine: "bayleaf", certifiedComplement: true })
  return result
}

const proved = (report: AnalysisReport, rule: Rule, constraint: string): void => {
  expect(report.findings).toEqual([])
  const rows = report.proved.filter((row) => row.ruleId === rule)
  expect(rows.some((row) => row.detail?.includes(constraint))).toBe(true)
  for (const row of rows) {
    expect(row.subject).toMatch(/\.(?:ts|tsx|html):\d+:\d+/)
    expect(row.level).toBe(rule === NAVIGATION ? "smt-proved" : "bounded-model-checked")
    expect(verifyEngineReceipt(row.receipt, rule, ["bayleaf"]).ok).toBe(true)
  }
  expect(report.coveredRuleIds.has(rule)).toBe(true)
}

describe("History lowering", () => {
  test("reconstructs Back cursor progress through mutable handler state and receiver aliases", async () => {
    const unsafe = await direct(
      HISTORY,
      `${historyInput}
      const restore = () => { h.pushState({ step: 2 }, "", "#reset"); };
      window.addEventListener("popstate", restore);`
    )
    const counterexample = witness(unsafe, HISTORY, /page\.ts:2:/)
    expect(counterexample.constraint).toContain("BackProgress")
    expect(counterexample.model).toMatchObject({
      initial: { cursor: 1, end: 1 },
      first: [{ kind: "Push", destination: "https://page.invalid/screenproof#reset" }],
      second: [{ kind: "Push", destination: "https://page.invalid/screenproof#reset" }],
    })
    const oneShot = await direct(
      HISTORY,
      `${historyInput}
      let pending = true;
      window.onpopstate = () => {
        if (!pending) return;
        pending = false;
        h.pushState({}, "", "#reset");
      };`
    )
    proved(oneShot, HISTORY, "BackProgress")
    const replaces = await direct(
      HISTORY,
      `${historyInput}
      addEventListener("popstate", function updatePage() { history.replaceState({}, "", "#restored"); });`
    )
    proved(replaces, HISTORY, "BackProgress")
  }, 55000)

  test("checks measured burst coordinates only against the declared write budget", async () => {
    const write = `for (let index = 0; index < 4; index++) history.pushState({index}, "", "#" + index);`
    const input = (maxCalls: number): Partial<AnalysisInput> => ({ options: new Map([[HISTORY, { windowMs: 10, maxCalls }]]) })
    const unsafe = await direct(HISTORY, write, input(3))
    expect(witness(unsafe, HISTORY).model).toMatchObject({ at: 0, maxCalls: 3, bursts: [{ stamp: 0, count: 4 }] })
    const allowed = await direct(HISTORY, write, input(4))
    proved(allowed, HISTORY, "WithinWriteBudget")
    const spaced = await direct(HISTORY, `for (let i = 0; i < 4; i++) setTimeout(() => history.pushState(null, "", "#" + i), i * 10);`, input(1))
    proved(spaced, HISTORY, "WithinWriteBudget")
    const noBudget = await direct(HISTORY, write)
    expect(noBudget.findings).toEqual([])
    expect(noBudget.proved).toEqual([])
  }, 55000)

  test("tracks React state updates and dependency identity across actual effect commits", async () => {
    const make = (deps: string): string => `import { useEffect as afterCommit, useState } from "react";
      export function Page() {
        const [count, setCount] = useState(0);
        afterCommit(() => {
          history.pushState({}, "", "#" + count);
          setCount(count + 1);
        }, [${deps}]);
        return <main />;
      }`
    const unsafe = await run(HISTORY, { "page.tsx": make("count") })
    const trace = witness(unsafe, HISTORY, /page\.tsx:5:/)
    expect(trace.constraint).toContain("EffectHistoryProgress")
    expect(trace.model.commits).toEqual([1, 2, 3])
    const safe = await run(HISTORY, { "page.tsx": make("") })
    proved(safe, HISTORY, "EffectHistoryProgress")
  }, 55000)
})

describe("Declared routing policy", () => {
  test("checks the normalized destination and preserves both reaching URL guards", async () => {
    const code = `export function go(raw: string) {
      const target = new URL(raw, "https://inside.invalid");
      if (target.origin !== "https://inside.invalid" || target.protocol !== "https:") return;
      const to = target.href;
      window.location.assign(to);
    }`
    const safe = await direct(NAVIGATION, code, policy)
    proved(safe, NAVIGATION, "DestinationConforms")
    expect(safe.proved[0]?.detail).toContain("forall protocol: int, origin: int")
    const alternate = await direct(
      NAVIGATION,
      `const permit = new Set(["https://inside.invalid"]);
      export function openRoute(value: string) {
        const normalized = URL.parse(value, location.href);
        if (normalized && permit.has(normalized.origin) && normalized.protocol === "https:") open(normalized);
      }`,
      policy
    )
    proved(alternate, NAVIGATION, "DestinationConforms")
    const unsafe = await direct(
      NAVIGATION,
      code.replace(
        'if (target.origin !== "https://inside.invalid" || target.protocol !== "https:")',
        'if (target.origin === "https://inside.invalid" || target.protocol !== "https:")'
      ),
      policy
    )
    expect(witness(unsafe, NAVIGATION).model).toMatchObject({ protocol: "https:", origin: "https://screenproof-route.invalid", from: "location.assign" })
  }, 55000)

  test("respects typed literal inputs, configured base URLs, and separate JSX field sites", async () => {
    const safe = await direct(NAVIGATION, `export function go(path: "/overview" | "/home") { window.location.href = path; }`, policy)
    proved(safe, NAVIGATION, "DestinationConforms")
    const unsafe = await run(
      NAVIGATION,
      { "links.tsx": `export function Links() { return <><a href="https://outside.invalid/one">one</a><a href="https://outside.invalid/two">two</a></>; }` },
      policy
    )
    const findings = unsafe.findings.filter((finding) => finding.severity !== "inconclusive")
    expect(findings).toHaveLength(2)
    expect(new Set(findings.map((finding) => finding.location)).size).toBe(2)
    expect(findings.map((finding) => JSON.parse(finding.counterexample!).model.destination)).toEqual(["https://outside.invalid/one", "https://outside.invalid/two"])
  }, 55000)

  test("binds imported constants and limits analysis to selected source dependencies", async () => {
    const files = {
      "main.ts": `import { link as next } from "./destination"; location.replace(next);`,
      "destination.ts": `export const link = "https://inside.invalid:443/finish";`,
      "other.ts": `window.open("https://outside.invalid/ignored");`,
    }
    const selected = await run(NAVIGATION, files, { ...policy, onlyFiles: new Set(["destination.ts"]) })
    proved(selected, NAVIGATION, "DestinationConforms")
    expect(selected.proved.map((row) => row.file)).toEqual(["main.ts"])
    const unknown = await direct(NAVIGATION, `location.assign("/local");`)
    expect(unknown.findings).toMatchObject([{ code: NAVIGATION, severity: "inconclusive", level: "unverified" }])
    expect(unknown.proved).toEqual([])
  }, 55000)
})

describe("Blob URL operations", () => {
  test("orders an eager image acquire after the setter and models load and error cleanup", async () => {
    const unsafe = await direct(BLOB, `${baseBlob}\nimages.src = token;\nURL.revokeObjectURL(token);`)
    const trace = witness(unsafe, BLOB, /page\.ts:2:/)
    expect(trace.constraint).toContain("BlobUseComesBeforeRelease")
    expect(trace.model).toMatchObject({ consumer: "eager image request", steps: [{ operation: "Create" }, { operation: "Revoke" }, { operation: "Dereference" }] })
    const uses = await direct(
      BLOB,
      `${baseBlob}
      const { revokeObjectURL: release } = URL;
      const done = () => release(token);
      images.addEventListener("load", done, { once: true });
      images.addEventListener("error", done, { once: true });
      images.src = token;`
    )
    proved(uses, BLOB, "BlobEventuallyReleased")
    proved(uses, BLOB, "BlobUseComesBeforeRelease")
    const acquired = await direct(
      BLOB,
      `${baseBlob}
      const pending = fetch(token);
      URL.revokeObjectURL(token);
      pending.catch(() => {});`
    )
    proved(acquired, BLOB, "BlobUseComesBeforeRelease")
  }, 55000)

  test("distinguishes leaked identities, conditional cleanup, and mismatched revocation", async () => {
    const unsafe = await direct(
      BLOB,
      `export function preview(failed: boolean) {
      const object = new Blob([]);
      const keep = URL.createObjectURL(object);
      const different = URL.createObjectURL(object);
      URL.revokeObjectURL(different);
      if (failed) return;
      URL.revokeObjectURL(keep);
    }`
    )
    const row = witness(unsafe, BLOB, /page\.ts:3:/)
    expect(row.constraint).toContain("BlobEventuallyReleased")
    expect(row.model).toMatchObject({ inputs: { failed: true }, steps: [{ operation: "Create", token: 1 }] })
    expect(unsafe.findings.filter((finding) => finding.severity !== "inconclusive")).toHaveLength(1)
    const safe = await direct(
      BLOB,
      `export function preview(failed: boolean) {
      const object = URL.createObjectURL(new Blob([]));
      try { if (failed) return; }
      finally { URL.revokeObjectURL(object); }
    }`
    )
    proved(safe, BLOB, "BlobEventuallyReleased")
  }, 55000)
})

describe("HTML submit protocol", () => {
  test("direct native submit bypasses the validation and event protocol", async () => {
    const input = `const field = document.createElement("input"); field.required = true; form.append(field);`
    const unsafe = await direct(FORM, `${baseForm}\n${input}\nconst submit = form.submit.bind(form); submit();`)
    const trace = witness(unsafe, FORM, /page\.ts:3:/)
    expect(trace.constraint).toContain("SubmitUsesFormProtocol")
    expect(trace.model).toMatchObject({ mode: "DirectSubmit", connected: true })
    const safe = await direct(FORM, `${baseForm}\n${input}\nform.requestSubmit();`)
    proved(safe, FORM, "SubmitUsesFormProtocol")
    const detached = await direct(FORM, `const form = document.createElement("form"); form.submit();`)
    proved(detached, FORM, "SubmitUsesFormProtocol")
  }, 55000)

  test("uses actual return and finally paths to separate overlapping submit actions from a lock", async () => {
    const handle = (locking: boolean): string => `${baseForm}
      let busy = false;
      form.addEventListener("submit", async (event) => {
        event.preventDefault();
        ${locking ? "if (busy) return; busy = true;" : "if (busy) busy = false;"}
        try {
          await fetch("/orders", { method: "POST" });
        } finally {
          busy = false;
        }
      });`
    const unsafe = await direct(FORM, handle(false))
    const row = witness(unsafe, FORM, /page\.ts:7:/)
    expect(row.constraint).toContain("SingleSubmissionInFlight")
    expect(row.model).toMatchObject({
      operations: [
        { kind: "StartAction", attempt: 1 },
        { kind: "StartAction", attempt: 2 },
      ],
    })
    const safe = await direct(FORM, handle(true))
    proved(safe, FORM, "SingleSubmissionInFlight")
  }, 55000)
})

test("unavailable lowering, a disabled engine, and cancellation leave no proof", async () => {
  const unknown = await direct(BLOB, `${baseBlob}\nunknownOwner.accept(token);`)
  expect(unknown.findings.some((finding) => finding.code === BLOB && finding.severity === "inconclusive")).toBe(true)
  expect(unknown.proved).toEqual([])
  const disabled = await direct(BLOB, `${baseBlob}\nURL.revokeObjectURL(token);`, { skipSmt: true })
  expect(disabled.findings.every((finding) => finding.severity === "inconclusive" && finding.receipt === undefined)).toBe(true)
  expect(disabled.proved).toEqual([])
  const abort = new AbortController()
  abort.abort()
  const cancelled = await direct(FORM, `${baseForm}\nform.submit();`, { signal: abort.signal })
  expect(cancelled.findings.some((finding) => finding.message.includes("cancelled") && finding.severity === "inconclusive")).toBe(true)
  expect(cancelled.proved).toEqual([])
}, 55000)

test("distinct popstate sites can alternately restore the exhausted rank", async () => {
  const report = await direct(
    HISTORY,
    `${historyInput}
    let even = false;
    globalThis.onpopstate = () => {
      even = !even;
      if (even) h.pushState({ turn: 1 }, "", "#a");
      else h.pushState({ turn: 2 }, "", "#b");
    };`
  )
  const failures = report.findings.filter((item) => item.severity !== "inconclusive")
  expect(failures).toHaveLength(2)
  expect(witness(report, HISTORY, /page\.ts:5:/).model).toMatchObject({
    first: [{ kind: "Push", destination: "https://page.invalid/screenproof#a" }],
    second: [{ kind: "Push", destination: "https://page.invalid/screenproof#b" }],
  })
  expect(witness(report, HISTORY, /page\.ts:6:/).constraint).toContain("BackProgress")
}, 55000)

test("checks the scheme independently of origin and structurally follows local HTML entries", async () => {
  const allowed = await run(
    NAVIGATION,
    {
      "index.html": '<!doctype html><html><head><base href="https://inside.invalid/policy/"></head><body><a href="next">Go</a></body></html>',
    },
    { options: new Map([[NAVIGATION, { allowedOrigins: ["https://inside.invalid"] }]]) }
  )
  proved(allowed, NAVIGATION, "DestinationConforms")
  expect(allowed.proved[0]?.detail).toContain("https://inside.invalid/policy/next")
  const denied = await direct(NAVIGATION, 'location.assign("http://inside.invalid/next");', {
    options: new Map([[NAVIGATION, { allowedOrigins: ["http://inside.invalid"], allowedSchemes: ["https:"] }]]),
  })
  expect(witness(denied, NAVIGATION).model).toMatchObject({ origin: "http://inside.invalid", protocol: "http:" })
  const unresolved = await direct(NAVIGATION, 'const target = new URL("/next", location.href); location.assign(target);', {
    options: new Map([[NAVIGATION, { allowedOrigins: ["https://inside.invalid"] }]]),
  })
  expect(unresolved.findings).toContainEqual(expect.objectContaining({ code: NAVIGATION, severity: "inconclusive", message: expect.stringContaining("baseUrl") }))
  expect(unresolved.proved).toEqual([])
  const infeasible = await direct(
    NAVIGATION,
    `export function useInput(text: string) {
    const candidate = new URL(text, location.href);
    if (candidate.origin === "https://inside.invalid" && candidate.protocol !== "https:" && candidate.protocol !== "blob:")
      location.assign(candidate);
  }`,
    policy
  )
  expect(infeasible.proved).toEqual([])
  expect(infeasible.findings).toEqual([])
}, 55000)

test("does not certify cleanup when the returned URL escapes the modeled owner", async () => {
  const result = await direct(
    BLOB,
    `export async function preview() {
    const object = new Blob([]);
    return { href: URL.createObjectURL(object) };
  }`
  )
  expect(result.findings).toContainEqual(
    expect.objectContaining({ code: BLOB, severity: "inconclusive", message: expect.stringContaining("outside the projected ownership boundary") })
  )
  expect(result.findings.filter((finding) => finding.severity !== "inconclusive")).toEqual([])
  expect(result.proved).toEqual([])
}, 55000)

test("preserves captured anchor and Request handles across revoke and detects captures attempted afterward", async () => {
  const download = await direct(
    BLOB,
    `
    const url = URL.createObjectURL(new Blob(["report"]));
    const link = document.createElement("a");
    link.download = "report.txt";
    link.href = url;
    document.body.append(link);
    link.click();
    URL.revokeObjectURL(url);
  `
  )
  proved(download, BLOB, "BlobUseComesBeforeRelease")
  const construct = await direct(
    BLOB,
    `
    const url = URL.createObjectURL(new Blob(["report"]));
    const pending = new Request(url);
    URL.revokeObjectURL(url);
    fetch(pending).catch(() => {});
  `
  )
  proved(construct, BLOB, "BlobUseComesBeforeRelease")
  expect(construct.proved.some((item) => item.detail?.includes("Capture(1, 1)") && item.detail.includes("Consume(1, 1)"))).toBe(true)
  const lateRequest = await direct(
    BLOB,
    `
    const url = URL.createObjectURL(new Blob(["report"]));
    URL.revokeObjectURL(url);
    const pending = new Request(url);
    fetch(pending).catch(() => {});
  `
  )
  expect(witness(lateRequest, BLOB).model).toMatchObject({
    steps: [{ operation: "Create" }, { operation: "Revoke" }, { operation: "Capture" }, { operation: "Consume" }],
  })
  const fragment = await direct(
    BLOB,
    `
    const url = URL.createObjectURL(new Blob(["report"]));
    URL.revokeObjectURL(url + "#note");
  `
  )
  expect(witness(fragment, BLOB).model).toMatchObject({ steps: [{ operation: "Create" }] })
}, 55000)

test("recognizes the native form prototype and aborts the held request before the next submit action", async () => {
  const prototype = await direct(
    FORM,
    `${baseForm}
    const field = document.createElement("input");
    field.name = "submit";
    form.append(field);
    if (form instanceof HTMLFormElement) HTMLFormElement.prototype.submit.call(form);
  `
  )
  expect(witness(prototype, FORM).model).toMatchObject({ mode: "DirectSubmit", validation: "skipped" })
  const safe = await direct(
    FORM,
    `${baseForm}
    let active;
    form.addEventListener("submit", async (event) => {
      event.preventDefault();
      active?.abort();
      active = new AbortController();
      try { await fetch("/orders", { method: "POST", signal: active.signal }); } catch {}
    });
  `
  )
  proved(safe, FORM, "SingleSubmissionInFlight")
}, 55000)

test("a missing native Bayleaf binary leaves the exact Blob obligation unverified", async () => {
  const subprocess = Bun.spawn(
    [
      process.execPath,
      "-e",
      `
      import { runSourceBatch } from "./src/kernel/source-batch";
      import { runNav } from "./src/frameworks/web/nav";
      const rule = "web/blob-url-lifecycle-race";
      const source = 'const object = URL.createObjectURL(new Blob([])); URL.revokeObjectURL(object);';
      const project = { rootDir: "/", files: ["page.ts"], readFile: () => source };
      console.log(JSON.stringify(await runSourceBatch({ project, enabledRuleIds: new Set([rule]), bayleafBackend: "native" }, runNav)));
    `,
    ],
    { env: { ...process.env, BAYLEAF_PATH: "/nonexistent/screenproof-nav-bayleaf" }, stdout: "pipe", stderr: "pipe" }
  )
  const output = await new Response(subprocess.stdout).text()
  expect(await subprocess.exited).toBe(0)
  const report = JSON.parse(output) as AnalysisReport
  expect(report.findings).toContainEqual(
    expect.objectContaining({ code: BLOB, severity: "inconclusive", level: "unverified", message: expect.stringContaining("native bayleaf binary not found") })
  )
  expect(report.proved).toEqual([])
}, 40000)

test("projects URLSearchParams aliases and replays unchecked document query destinations", async () => {
  const source = `export function useDocumentRoute() {
    const incoming = new URLSearchParams(location.search);
    const raw = incoming.get("next");
    if (!raw) return;
    const target = new URL(raw, location.href);
    if (target.protocol !== "https:" || target.origin !== location.origin) return;
    globalThis.location.href = target.href;
  }`
  const safe = await direct(NAVIGATION, source, policy)
  proved(safe, NAVIGATION, "DestinationConforms")
  expect(safe.proved[0]?.detail).toContain("location.search[next]")
  const nonconforming = await direct(NAVIGATION, source.replace(" || target.origin !== location.origin", ""), policy)
  expect(witness(nonconforming, NAVIGATION).model).toMatchObject({
    protocol: "https:",
    origin: "https://screenproof-route.invalid",
    documentQuery: { next: "https://screenproof-route.invalid/screenproof" },
  })
}, 55000)

test("preserves URL identity, aliases, and serialized values across normalized setters", async () => {
  const source = `export function routeInput(text: string) {
    const original = new URL(text, location.href);
    const distinct = new URL(text, location.href);
    if (distinct === original) { location.assign("https://outside.invalid/impossible"); return; }
    if (original.origin !== location.origin || original.protocol !== "https:") return;
    const saved = original.href;
    const same = original;
    same.hostname = "outside.invalid";
    location.assign(saved);
  }`
  const saved = await direct(NAVIGATION, source, policy)
  proved(saved, NAVIGATION, "DestinationConforms")
  const mutated = await direct(NAVIGATION, source.replace("location.assign(saved)", "location.assign(original.href)"), policy)
  const replay = witness(mutated, NAVIGATION, /page\.ts:9:/).model
  expect(replay).toMatchObject({ protocol: "https:", origin: "https://outside.invalid" })
  const original = new URL((replay.inputs as { text: string }).text, "https://inside.invalid/app")
  expect(original.origin).toBe("https://inside.invalid")
  original.hostname = "outside.invalid"
  expect(original.href).toBe(String(replay.destination))
  expect(mutated.findings.every((item) => !item.location.includes(":4:"))).toBe(true)
}, 55000)

test("explores Back after the popstate continuation has time to write again", async () => {
  const result = await direct(
    HISTORY,
    `${historyInput}
    window.addEventListener("popstate", async () => {
      await new Promise(resolve => setTimeout(resolve, 25));
      h.pushState({ later: true }, "", "#later");
    });`
  )
  const found = witness(result, HISTORY, /page\.ts:4:/)
  expect(found.model).toMatchObject({ first: [{ kind: "Push", stamp: 25 }], second: [{ kind: "Push", stamp: 50 }] })
  expect((found.model.jobs as { job: string }[]).some(({ job }) => job === "second Back after pending browser jobs")).toBe(true)
}, 55000)
