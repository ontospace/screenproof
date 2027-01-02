import { expect, test } from "bun:test"
import { spawnSync } from "node:child_process"
import { mkdtempSync, rmSync } from "node:fs"
import { tmpdir } from "node:os"
import { join } from "node:path"
import { hostRules, runHost } from "../src/frameworks/node/host"
import { ALS, EMITTER, FILE, STREAM, TICK } from "../src/frameworks/node/host/model"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { verifyEngineReceipt } from "../src/receipt"
import { sourceBatch } from "../src/standard/define"

const execute = sourceBatch("test-node-host", hostRules, "source", runHost).rules[0]!.analysis!.run
const run = async (rule: string, input: string | Record<string, string>, options: Partial<AnalysisInput> = {}) => {
  const sources = typeof input === "string" ? { "entry.ts": input } : input
  return execute({
    project: { rootDir: "/node-host-fixture", files: Object.keys(sources), readFile: (file) => sources[file] },
    enabledRuleIds: new Set([rule]),
    timeoutMs: 8_000,
    bayleafBackend: "native",
    ...options,
  })
}

const finding = (report: AnalysisReport, rule: string, subject: string) => {
  const item = report.findings.find((row) => row.code === rule && row.severity === "error" && row.meta?.subject === subject)
  expect(report.findings).toContainEqual(expect.objectContaining({ code: rule, severity: "error", level: "smt-proved" }))
  expect(item?.location).toMatch(/^entry\.ts:\d+:\d+$/)
  expect(verifyEngineReceipt(item?.receipt, rule, ["bayleaf"]).ok).toBe(true)
  expect(item?.receipt?.projection).toBe("violated")
  return item!.meta!
}

const proof = (report: AnalysisReport, rule: string, subject: string) => {
  expect(report.findings).toEqual([])
  expect(report.coveredRuleIds.has(rule)).toBe(true)
  const item = report.proved.find((row) => row.ruleId === rule && row.subject.endsWith(subject))
  expect(item?.subject).toMatch(/^entry\.ts:\d+:\d+ /)
  expect(item?.level).toBe("smt-proved")
  expect(verifyEngineReceipt(item?.receipt, rule, ["bayleaf"]).ok).toBe(true)
  expect(item?.receipt?.projection).toBe("holds")
  return item!
}

test("certifies an exact recurring next-tick state and a bounded countdown that reaches poll", async () => {
  const source = `const later = process.nextTick;
    let remaining = 3;
    function pump() { if (GUARD) later(pump); }
    setImmediate(() => {});
    later(pump);`
  const bad = await run(TICK, source.replace("GUARD", "remaining > 0"))
  const witness = finding(bad, TICK, "next-tick queue progress")
  expect(witness.cycle).toEqual(expect.arrayContaining([expect.objectContaining({ phase: "NextTick", pendingTicks: 1 })]))
  const safe = await run(TICK, source.replace("GUARD", "--remaining > 0"))
  expect(proof(safe, TICK, "next-tick queue progress").detail).toContain("QueueProgress")
}, 45_000)

test("uses listener identity and delivery order for a queued EventEmitter error", async () => {
  const source = `import { EventEmitter as Signal } from "node:events";
    const target = new Signal();
    const same = target;
    const receive = () => {};
    target.on("error", receive);
    queueMicrotask(() => { same.off("error", HANDLER); same.emit("error", new Error("synthetic")); });`
  const bad = await run(EMITTER, source.replace("HANDLER", "receive"))
  expect(finding(bad, EMITTER, "emitted error")).toMatchObject({ operations: [expect.objectContaining({ kind: "Attach" }), expect.objectContaining({ kind: "Detach" })] })
  const safe = await run(EMITTER, source.replace("HANDLER", "() => {}"))
  expect(proof(safe, EMITTER, "emitted error").detail).toContain("HandlesError")
}, 45_000)

test("observes per-request registration growth on the same persistent emitter", async () => {
  const source = `import { EventEmitter } from "node:events";
    const outside = new EventEmitter();
    export function request() { const fn = () => {}; outside.on("item", fn); CLEANUP }`
  const bad = await run(EMITTER, source.replace("CLEANUP", ""))
  expect(finding(bad, EMITTER, "persistent listeners over two requests")).toMatchObject({ requests: 2 })
  const safe = await run(EMITTER, source.replace("CLEANUP", 'outside.off("item", fn);'))
  proof(safe, EMITTER, "persistent listeners over two requests")
}, 45_000)

test("follows a manually transferred AsyncLocalStorage callback and an explicit resource bind", async () => {
  const source = `import { AsyncLocalStorage as Box, AsyncResource as Resource } from "node:async_hooks";
    const local = new Box();
    const mailbox = [];
    local.run("first", () => { const transferred = () => local.getStore(); mailbox.push(BIND); });
    setImmediate(() => { const recv = mailbox.shift(); recv(); });`
  const bad = await run(ALS, source.replace("BIND", "transferred"))
  expect(finding(bad, ALS, "AsyncLocalStorage callback")).toMatchObject({ captured: "first", actual: { undefined: true } })
  const safe = await run(ALS, source.replace("BIND", "Resource.bind(transferred)"))
  expect(proof(safe, ALS, "AsyncLocalStorage callback").detail).toContain("ContextPreserved")
}, 45_000)

test("follows writes across an actual drain and retains separate same-line site obligations", async () => {
  const source = `import { Writable } from "node:stream";
    import { once as until } from "node:events";
    const out = new Writable({ highWaterMark: 1, write(_data, _encoding, done) { setImmediate(done); } });
    async function send() { for (const line of ["a", "b"]) { const ready = out.write(line); WAIT } }
    send();`
  const bad = await run(STREAM, source.replace("WAIT", ""))
  expect(finding(bad, STREAM, "writable backpressure")).toMatchObject({ operations: [{ kind: "Enqueue", bytes: 1 }, { kind: "WriteResult" }] })
  const safe = await run(STREAM, source.replace("WAIT", 'if (!ready) await until(out, "drain");'))
  expect(proof(safe, STREAM, "writable backpressure").detail).toContain("CanWrite")
  const sameLine = await run(STREAM, source.replace('for (const line of ["a", "b"]) { const ready = out.write(line); WAIT }', 'out.write("a"); out.write("b"); out.write("c");'))
  expect(new Set(sameLine.findings.filter((item) => item.severity === "error").map((item) => item.column)).size).toBe(2)
}, 60_000)

test("propagates an emitted failure through pipeline and contrasts plain pipe", async () => {
  const source = `import { PassThrough, pipeline } from "node:stream";
    const input = new PassThrough(); const output = new PassThrough();
    LINK
    input.destroy(new Error("synthetic stream failure"));`
  const bad = await run(STREAM, source.replace("LINK", "input.pipe(output);"))
  expect(finding(bad, STREAM, "pipe source error")).toMatchObject({ stages: [expect.objectContaining({ kind: "PipeFailure" })] })
  const safe = await run(STREAM, source.replace("LINK", "pipeline(input, output, () => {});"))
  proof(safe, STREAM, "pipe source error")
}, 45_000)

test("checks file disappearance between a successful check and use", async () => {
  const source = `import { existsSync as lookup, readFileSync as load } from "node:fs";
    const file = "document.txt";
    if (lookup(file)) { READ }`
  const bad = await run(FILE, source.replace("READ", 'load(file, "utf8");'))
  expect(finding(bad, FILE, "filesystem readFile consistency")).toMatchObject({
    filesystem: [expect.objectContaining({ kind: "Observation", present: true }), expect.objectContaining({ kind: "Change", present: false })],
    recovered: false,
  })
  const safe = await run(FILE, source.replace("READ", 'try { load(file, "utf8"); } catch (error) { if (error.code !== "ENOENT") throw error; }'))
  proof(safe, FILE, "filesystem readFile consistency")
}, 45_000)

test("checks local child process argument boundaries without launching a child during verification", async () => {
  const bad = await run(FILE, 'import { exec as launch } from "node:child_process"; const title = "two words"; launch(`printf %s ${title}`);')
  expect(finding(bad, FILE, "child process argument fidelity")).toMatchObject({ intended: ["printf", "%s", "two words"], delivered: ["printf", "%s", "two", "words"] })
  const safe = await run(FILE, 'import { execFile as launch } from "node:child_process"; const title = "two words"; launch("printf", ["%s", title]);')
  proof(safe, FILE, "child process argument fidelity")
}, 45_000)

test("reports skipped and incomplete projections separately from unrelated file selection", async () => {
  const incomplete = await run(
    STREAM,
    `import { Writable } from "node:stream";
    declare const sink: Writable;
    sink.write("abc");`
  )
  expect(incomplete.proved).toEqual([])
  expect(incomplete.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified" }))
  const source = 'import { execFile } from "node:child_process"; execFile("printf", ["%s", "text"]);'
  const cancelled = await run(FILE, source, { signal: AbortSignal.abort() })
  expect(cancelled.proved).toEqual([])
  expect(cancelled.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive" }))
  const disabled = await run(FILE, source, { skipSmt: true })
  expect(disabled.proved).toEqual([])
  expect(disabled.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive" }))
  const scoped = await run(FILE, source, { onlyFiles: new Set(["other.ts"]) })
  expect(scoped.proved).toEqual([])
  expect(scoped.findings).toEqual([])
}, 45_000)

test("certifies next-tick termination beyond the execution bound with a guarded exact integer rank", async () => {
  const source = `const schedule = process.nextTick;
    function count(state: number) {
      const previous = state;
      if (previous > 0) {
        state -= 1;
        schedule(count, state);
      }
    }
    setImmediate(() => {});
    schedule(count, 1000);`
  const bounded = await run(TICK, source, { maxStates: 20 })
  const claim = proof(bounded, TICK, "next-tick queue ranking")
  expect(claim.detail).toContain("forall remaining: int")
  expect(claim.detail).toContain("TickRank(remaining,(remaining-1))")
  const increasing = await run(TICK, source.replace("state -= 1", "state += 1"), { maxStates: 20 })
  expect(increasing.proved).toEqual([])
  expect(increasing.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", level: "unverified" }))
}, 45_000)

test("carries promise-based access and read interleavings through a local import", async () => {
  const sources = {
    "entry.ts": `import { query } from "./query"; await query();`,
    "query.ts": `import { access as check, readFile as load } from "node:fs/promises";
      export async function query() {
        const p = "known.txt";
        try { await check(p); } catch (error) { if (error.code === "ENOENT") return; throw error; }
        return await load(p, "utf8");
      }`,
  }
  const scoped = await run(FILE, sources, { onlyFiles: new Set(["query.ts"]) })
  const hit = scoped.findings.find((item) => item.code === FILE && item.severity === "error")
  expect(hit?.location).toMatch(/^query\.ts:\d+:\d+$/)
  expect(hit?.meta).toMatchObject({ operation: "readFile", recovered: false })
  expect(verifyEngineReceipt(hit?.receipt, FILE, ["bayleaf"]).ok).toBe(true)
  const safe = await run(FILE, {
    ...sources,
    "query.ts": sources["query.ts"].replace(
      'return await load(p, "utf8");',
      'try { return await load(p, "utf8"); } catch (error) { if (error.code === "ENOENT") return; throw error; }'
    ),
  })
  expect(safe.findings).toEqual([])
  expect(safe.proved.some((item) => item.subject.includes("filesystem readFile consistency"))).toBe(true)
}, 60_000)

test("does not let a successful execution hide an unsupported sibling branch", async () => {
  const result = await run(
    STREAM,
    `import { Writable } from "node:stream";
    declare const external: () => void;
    export function send(flag: boolean) {
      const output = new Writable({ write(_data, _format, done) { done(); } });
      if (flag) external();
      output.write("x");
    }`
  )
  expect(result.proved).toEqual([])
  expect(result.findings).toContainEqual(expect.objectContaining({ severity: "inconclusive", message: expect.stringContaining("external") }))
}, 45_000)

test("keeps manually queued callback provenance when the function was declared outside the request", async () => {
  const result = await run(
    ALS,
    `import { AsyncLocalStorage } from "node:async_hooks";
    const scope = new AsyncLocalStorage();
    const work = [];
    const callback = () => scope.getStore();
    scope.run("request-a", () => work.push(callback));
    scope.run("request-b", () => { const next = work.shift(); next(); });`
  )
  const witness = finding(result, ALS, "AsyncLocalStorage callback")
  expect(witness).toMatchObject({ captured: "request-a", actual: "request-b" })
  expect(witness.trace).toContainEqual(expect.objectContaining({ event: "store manual callback" }))
}, 45_000)

test("preserves async iteration and drain order for a Readable.from source", async () => {
  const source = `import { Readable, Writable } from "node:stream";
    import { once } from "node:events";
    const input = Readable.from(["a", "b"]);
    const output = new Writable({ highWaterMark: 1, write(_data, _encoding, done) { setImmediate(done); } });
    async function pump() { for await (const chunk of input) { const accepted = output.write(chunk); WAIT } }
    pump();`
  const bad = await run(STREAM, source.replace("WAIT", ""))
  expect(finding(bad, STREAM, "writable backpressure")).toMatchObject({ buffered: 1 })
  const safe = await run(STREAM, source.replace("WAIT", 'if (!accepted) await once(output, "drain");'))
  proof(safe, STREAM, "writable backpressure")
}, 45_000)

test("delivers asynchronous captured rejections to the emitter's active error listeners", async () => {
  const source = `import { EventEmitter } from "node:events";
    const event = new EventEmitter({ captureRejections: true });
    event.on("work", async () => { await Promise.resolve(); throw new Error("sample"); });
    event.emit("work");
    LISTENER`
  expect(finding(await run(EMITTER, source.replace("LISTENER", "")), EMITTER, "emitted error").trace).toContainEqual(expect.objectContaining({ event: "emit error" }))
  proof(await run(EMITTER, source.replace("LISTENER", 'event.on("error", () => {});')), EMITTER, "emitted error")
}, 45_000)

test("keeps a concrete obligation inconclusive when the native solver is unavailable", () => {
  const directory = mkdtempSync(join(tmpdir(), "screenproof-node-no-engine-"))
  try {
    const entryPoint = new URL("../src/frameworks/node/host/index.ts", import.meta.url).href
    const define = new URL("../src/standard/define.ts", import.meta.url).href
    const checked = spawnSync(
      process.execPath,
      [
        "-e",
        `
      import {hostRules, runHost} from ${JSON.stringify(entryPoint)};
      import {sourceBatch} from ${JSON.stringify(define)};
      const run = sourceBatch("node-host-no-engine", hostRules, "source", runHost).rules[0].analysis.run;
      const rule = "node/fs-toctou-shell-exec";
      const report = await run({
        project: {rootDir: "/", files: ["entry.ts"], readFile: () => 'import {execFile} from "node:child_process"; execFile("printf", ["a"]);'},
        enabledRuleIds: new Set([rule]),
        bayleafBackend: "native",
      });
      console.log(JSON.stringify({findings: report.findings, proved: report.proved, covered: [...report.coveredRuleIds]}));
    `,
      ],
      { encoding: "utf8", timeout: 8_000, env: { ...process.env, BAYLEAF_PATH: join(directory, "missing-bayleaf") } }
    )
    expect(checked.status).toBe(0)
    expect(JSON.parse(checked.stdout)).toMatchObject({
      findings: [{ code: FILE, severity: "inconclusive", level: "unverified", message: expect.stringContaining("native bayleaf binary not found") }],
      proved: [],
      covered: [],
    })
  } finally {
    rmSync(directory, { recursive: true, force: true })
  }
})

test("distinguishes an error listener installed before I/O delivery from an asynchronously late listener", async () => {
  const source = `import { createReadStream as readStream } from "node:fs";
    const input = readStream("sample.txt");
    const accept = () => {};
    SUBSCRIBE`
  const bad = await run(EMITTER, source.replace("SUBSCRIBE", 'setImmediate(() => input.on("error", accept));'))
  expect(finding(bad, EMITTER, "emitted error").trace).toContainEqual(
    expect.objectContaining({
      event: "filesystem open result",
      data: expect.objectContaining({ error: "ENOENT" }),
    })
  )
  proof(await run(EMITTER, source.replace("SUBSCRIBE", 'input.on("error", accept);')), EMITTER, "emitted error")
}, 50_000)
