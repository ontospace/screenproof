import { expect, test } from "bun:test"
import type { AnalysisInput, AnalysisReport } from "../src/kernel/analysis"
import { runStorage, storageRules } from "../src/frameworks/web/storage"
import { IDB, LOCK, RACE, STORAGE, TRANSFER, WAIT, type StorageRule } from "../src/frameworks/web/storage/model"
import { verifyEngineReceipt } from "../src/receipt"
import { sourceBatch } from "../src/standard/define"

const execute = sourceBatch("test-web-storage", storageRules, "source", runStorage).rules[0]!.analysis!.run
const run = async (rule: StorageRule, source: string | Readonly<Record<string, string>>, opts: Partial<AnalysisInput> = {}): Promise<AnalysisReport> => {
  const files = typeof source === "string" ? { "main.ts": source } : source
  return execute({
    project: { rootDir: "/web-storage-fixture", files: Object.keys(files), readFile: (path) => files[path] },
    enabledRuleIds: new Set([rule]),
    timeoutMs: 10_000,
    bayleafBackend: "native",
    ...opts,
  })
}

const finding = (report: AnalysisReport, id: StorageRule) => {
  const row = report.findings.find((item) => item.code === id && item.severity === "error")
  if (row === undefined) throw new Error(JSON.stringify(report, undefined, 2))
  expect(row.level).toBe("bounded-model-checked")
  expect(verifyEngineReceipt(row.receipt, id, ["bayleaf"]).ok).toBe(true)
  expect(row.receipt?.projection).toBe("violated")
  expect(row.meta?.replay).toMatchObject({ document: expect.any(String), choices: expect.any(Array), trace: expect.any(Array) })
  return row
}

const proof = (report: AnalysisReport, id: StorageRule, predicate: string) => {
  expect(report.findings).toEqual([])
  expect(report.coveredRuleIds.has(id)).toBe(true)
  const claim = report.proved.find((item) => item.ruleId === id && item.detail?.includes(predicate))
  if (claim === undefined) throw new Error(JSON.stringify(report, undefined, 2))
  expect(claim.level).toBe("bounded-model-checked")
  expect(verifyEngineReceipt(claim.receipt, id, ["bayleaf"]).ok).toBe(true)
  expect(claim.receipt?.projection).toBe("holds")
  return claim
}

const pair = (main: string, worker: string) => ({ "main.ts": main, "agent.ts": worker })
const connect = `const tube = new Worker(new URL("./agent.js", import.meta.url), {type: "module"}); const data = new SharedArrayBuffer(8); const ints = new Int32Array(data);`
const page = (script: string) => `<!doctype html><html><head><script type="module" src="./${script}"></script></head><body></body></html>`

test("lowers native shared memory addresses, cross-agent messages, atomic ordering and local imports", async () => {
  const start = `${connect} const alias = { data }.data; tube.postMessage({payload:alias}); Atomics.store(ints, 0, 514);`
  const worker = `self.addEventListener("message", ({data: message}) => { const view = new Uint8Array(message.payload, 1, 1); const result = view[0]; console.log(result); });`
  const negative = await run(RACE, pair(start, worker))
  const bad = finding(negative, RACE)
  expect(bad.location).toMatch(/^(?:main|agent)\.ts:1:\d+$/)
  expect(bad.meta?.constraint).toContain("RaceFree(MemoryEvent(")
  expect(bad.meta?.access).toMatchObject({ block: expect.any(Number), size: expect.any(Number), clock: expect.any(Object) })
  expect(bad.meta?.peer).toMatchObject({ block: expect.any(Number), size: expect.any(Number) })
  expect(negative.proved.some((claim) => claim.subject === bad.location && claim.ruleId === RACE)).toBe(false)
  const safeOrder = `${connect} Atomics.store(ints, 0, 514); tube.postMessage({payload:data});`
  proof(await run(RACE, pair(safeOrder, worker)), RACE, "RaceFree")
  const cross = {
    ...pair(start, `import { read } from "./reader"; self.onmessage = ({data}) => read(data.payload);`),
    "reader.ts": `export const read = (payload) => new Uint8Array(payload, 4, 1)[0];`,
  }
  const safe = proof(await run(RACE, cross), RACE, "RaceFree")
  expect(safe.subject).toMatch(/^(?:reader|main)\.ts:1:\d+$/)
}, 70_000)

test("separates Window wait errors from notifications lost by a late worker", async () => {
  const main = `const bytes = new SharedArrayBuffer(8); const n = new Int32Array(bytes); const pause = Atomics.wait; pause(n, 0, 22, 0);`
  expect(finding(await run(WAIT, main), WAIT).meta).toMatchObject({ agent: "window", state: "Refused", expected: "22" })
  const prefix = `${connect} Atomics.notify(ints, 0); tube.postMessage(data);`
  const worker = `self.onmessage = (e) => { const mem = new Int32Array(e.data); Atomics.wait(mem, 0, 0); };`
  const lost = finding(await run(WAIT, pair(prefix, worker)), WAIT)
  expect(lost.location).toMatch(/^agent\.ts:1:\d+$/)
  expect(lost.meta).toMatchObject({ agent: "dedicated-worker", expected: "0", observed: "0", state: "Pending", notifications: [{ awakened: [] }] })
  const guarded = `${connect} Atomics.store(ints, 0, 1); Atomics.notify(ints, 0); tube.postMessage(data);`
  proof(await run(WAIT, pair(guarded, worker)), WAIT, "WaitSafe")
}, 70_000)

test("tracks the sender identity and views through transfer and a helper return", async () => {
  const setup = `const port = new MessageChannel().port1; const buffer = new ArrayBuffer(8); const view = new Uint8Array(buffer); const alias = buffer;`
  const failed = `${setup} port.postMessage({alias}, {transfer:[alias]}); const a = view[0]; const b = alias.slice(0, 1);`
  const result = await run(TRANSFER, failed)
  const first = finding(result, TRANSFER)
  expect(first.meta).toMatchObject({ detached: true, operation: "Uint8Array element read" })
  const both = result.findings.filter((item) => item.code === TRANSFER && item.severity === "error")
  expect(both).toHaveLength(2)
  expect(new Set(both.map((item) => item.location)).size).toBe(2)
  const safe = `${setup} const moved = structuredClone(alias, {transfer:[alias]}); if (alias.byteLength) alias.slice(0); moved.slice(0,1);`
  proof(await run(TRANSFER, safe), TRANSFER, "AttachedFor")
}, 70_000)

const database = `const open = indexedDB.open("prefs", 1); open.onupgradeneeded = () => { open.result.createObjectStore("a"); open.result.createObjectStore("b"); }; `

test("keeps IndexedDB calls active through microtasks and serializes reversed scope order", async () => {
  const outside = `${database} open.onsuccess = async () => {
    const db = open.result; const tx = db.transaction(["a","b"], "readwrite"); const alias = tx.objectStore("a");
    await new Promise(resolve => setTimeout(resolve, 0)); alias.put("ready", "k");
  };`
  const bad = finding(await run(IDB, outside), IDB)
  expect(bad.location).toMatch(/^main\.ts:3:\d+$/)
  expect(bad.meta).toMatchObject({ database: "prefs", scope: ["a", "b"], operation: "put", activeTurn: 0 })
  const inside = outside
    .replace("new Promise(resolve => setTimeout(resolve, 0))", "Promise.resolve()")
    .replace('alias.put("ready", "k");', 'alias.put("ready", "k"); const second = db.transaction(["b","a"], "readwrite"); second.objectStore("b").put("ok","k");')
  const allowed = await run(IDB, inside)
  proof(allowed, IDB, "TransactionAllows")
  proof(allowed, IDB, "MayStart")
}, 70_000)

test("requires a real versionchange which remains blocked by a live connection", async () => {
  const prefix = `${database} open.onsuccess = () => { const connection = open.result; `
  const suffix = `const upgrade = indexedDB.open("prefs", 2); upgrade.onupgradeneeded = () => upgrade.result.createObjectStore("v2"); };`
  const result = await run(IDB, prefix + suffix)
  expect(finding(result, IDB).meta).toMatchObject({ database: "prefs", oldVersion: 1, version: 2, connections: [{ closePending: false }] })
  const safe = prefix + `connection.addEventListener("versionchange", () => connection.close()); ` + suffix
  proof(await run(IDB, safe), IDB, "UpgradeCanProceed")
}, 70_000)

test("distinguishes queued Web Locks deadlocks from unawaited or stolen locks", async () => {
  const prefix = `const manager = navigator.locks; const name = "inventory"; `
  const blocked = `${prefix} manager.request(name, async () => { await manager.request(name, () => "nested"); });`
  const result = await run(LOCK, blocked)
  const bad = finding(result, LOCK)
  expect(bad.meta).toMatchObject({
    pending: [
      { state: "Granted", name: "inventory" },
      { state: "Queued", name: "inventory" },
    ],
    callbackDependencies: [{ holding: 1, waitingFor: 2 }],
  })
  const unused = blocked.replace("await manager.request", "void manager.request")
  proof(await run(LOCK, unused), LOCK, "RequestDoesNotDeadlock")
  const stolen = blocked.replace('manager.request(name, () => "nested")', 'manager.request(name, {steal:true}, () => "nested")')
  proof(await run(LOCK, stolen), LOCK, "RequestDoesNotDeadlock")
}, 70_000)

test("lowers storage read, JSON mutation and write against a reachable same-origin tab", async () => {
  const other = `const storage = localStorage; const data = JSON.parse(storage.getItem("prefs") ?? '{"a":0,"b":0}'); data.b += 1; storage.setItem("prefs", JSON.stringify(data));`
  const opener = `window.open("./other.html", "_blank", "noopener");`
  const main = `const memory = window.localStorage; const original = memory.getItem("prefs"); const data = JSON.parse(original ?? '{"a":0,"b":0}'); data.a += 1; memory.setItem("prefs", JSON.stringify(data));`
  const files = { "main.html": page("main.js"), "other.html": page("other.js"), "main.ts": opener + main, "other.ts": other }
  const bad = finding(await run(STORAGE, files), STORAGE)
  expect(bad.meta).toMatchObject({ storage: "localStorage", snapshot: { revision: 0 }, write: { revision: 2 }, intervening: [{ revision: 1 }] })
  const guarded = { ...files, "main.ts": opener + `navigator.locks.request("prefs", () => { ${main} });`, "other.ts": `navigator.locks.request("prefs", () => { ${other} });` }
  proof(await run(STORAGE, guarded), STORAGE, "SnapshotFresh")
  const session = { ...files, "main.ts": files["main.ts"].replace("localStorage", "sessionStorage"), "other.ts": other.replace("localStorage", "sessionStorage") }
  proof(await run(STORAGE, session), STORAGE, "SnapshotFresh")
}, 70_000)

test("excludes unsupported source and disabled or interrupted solvers from proved", async () => {
  const unknown = await run(
    TRANSFER,
    `export function uncertain(v: string) { const data = new ArrayBuffer(8); const result = structuredClone(data, {transfer:[data]}); if (v === "ok") result.slice(0); }`
  )
  expect(unknown.proved).toEqual([])
  expect(unknown.findings.some((item) => item.code === TRANSFER && item.severity === "inconclusive")).toBe(true)
  const source = `Atomics.wait(new Int32Array(new SharedArrayBuffer(4)),0,0,0);`
  for (const opts of [{ skipProve: true }, { skipSmt: true }, { signal: AbortSignal.abort() }]) {
    const interrupted = await run(WAIT, source, opts)
    expect(interrupted.proved).toEqual([])
    expect(interrupted.findings.some((item) => item.code === WAIT && item.severity === "inconclusive")).toBe(true)
  }
  const excluded = await run(WAIT, source, { onlyFiles: new Set(["other.ts"]) })
  expect(excluded.findings).toEqual([])
  expect(excluded.proved).toEqual([])
}, 70_000)

test("certifies a two-resource wait-for cycle only when both lock callbacks retain their first request", async () => {
  const source = `
    const controller = navigator.locks;
    const defer = () => new Promise(resolve => setTimeout(resolve, 0));
    const request = (first: string, next: string) => controller.request(first, async () => {
      await defer();
      await controller.request(next, () => "completed");
    });
    const left = request("a", "b");
    const right = request("b", "a");
  `
  const dead = finding(await run(LOCK, source), LOCK)
  expect(dead.meta?.pending).toHaveLength(4)
  expect(dead.meta?.callbackDependencies).toHaveLength(2)
  proof(await run(LOCK, source.replace('request("b", "a")', 'request("a", "b")')), LOCK, "RequestDoesNotDeadlock")
  proof(
    await run(
      LOCK,
      `const manager = navigator.locks; manager.request("x", {mode:"shared"}, async () =>
    manager.request("x", {mode:"shared"}, () => "done"));`
    ),
    LOCK,
    "RequestDoesNotDeadlock"
  )
}, 70_000)

test("keeps awaited idb request completions distinct from foreign tasks", async () => {
  const setup = `import {openDB as connect} from "idb";
    const db = await connect("cache", 1, { upgrade(instance) { instance.createObjectStore("main"); } });
    const tx = db.transaction("main", "readwrite");
    const store = tx.store;
    await store.put({count:1}, "row");
  `
  const safe = setup + `const received = await store.get("row"); if (received.count === 1) await store.put("ok", "key"); await tx.done;`
  proof(await run(IDB, safe), IDB, "TransactionAllows")
  const bad = setup + `await fetch("/load"); await store.put("late", "key");`
  expect(finding(await run(IDB, bad), IDB).meta).toMatchObject({ database: "cache", operation: "put", activeTurn: 0 })
}, 70_000)

test("preserves inline script provenance and scoped worker dependencies", async () => {
  const html = `<!doctype html><html><head><script type="module">
    const unit = new SharedArrayBuffer(8);
    const Engine = Worker;
    const fn = new Engine(new URL("./agent.js", import.meta.url), {type:"module"});
    fn.postMessage(unit);
    new Uint8Array(unit)[0] = 1;
  </script></head><body></body></html>`
  const inputs = {
    "index.html": html,
    "agent.ts": `self.onmessage = ({data}) => { const peer = new Int32Array(data); Atomics.store(peer, 0, 2); };`,
  }
  const result = await run(RACE, inputs, { onlyFiles: new Set(["agent.ts"]) })
  expect(finding(result, RACE).location).toMatch(/^(?:index\.html:6|agent\.ts:1):\d+$/)
  const original = result.findings.find((item) => item.location.startsWith("index.html:6:"))
  expect(original?.meta?.replay).toMatchObject({ document: "index.html" })
}, 70_000)

test("does not share a block or infer a main-thread wait across a shared worker channel", async () => {
  const owner = `const worker = new SharedWorker("./agent.js", { type: "module" }); const block = new SharedArrayBuffer(4);
    worker.port.postMessage(block); new Int32Array(block)[0] = 2;`
  const shared = `self.onconnect = (event) => {
    const endpoint = event.ports[0];
    endpoint.onmessage = (message) => Atomics.store(new Int32Array(message.data), 0, 3);
    const privateView = new Int32Array(new SharedArrayBuffer(4));
    Atomics.wait(privateView, 0, 0, 0);
  };`
  const result = await run(RACE, pair(owner, shared))
  proof(result, RACE, "RaceFree")
  const waited = proof(await run(WAIT, pair(owner, shared)), WAIT, "WaitSafe")
  expect(waited.subject).toMatch(/^agent\.ts:5:\d+$/)
}, 70_000)

test("pairs each inline script with its own text after an abruptly closed comment", async () => {
  const document = (order: string) =>
    `<!doctype html><html><head><!--><script type="module">\n${connect} ${order}\n</script><!-- note --><script type="application/json">{}</script><template><script>throw 1</script></template></head><body></body></html>`
  const agent = `self.addEventListener("message", ({data: message}) => { const view = new Uint8Array(message.payload, 1, 1); const result = view[0]; console.log(result); });`
  const unsafe = await run(RACE, { "index.html": document("tube.postMessage({payload:data}); Atomics.store(ints, 0, 514);"), "agent.ts": agent })
  expect(finding(unsafe, RACE).location).toMatch(/^(?:index\.html:2|agent\.ts:1):\d+$/)
  const safe = await run(RACE, { "index.html": document("Atomics.store(ints, 0, 514); tube.postMessage({payload:data});"), "agent.ts": agent })
  proof(safe, RACE, "RaceFree")
}, 70_000)

test("uses a real same-tab iframe and task boundary for sessionStorage conflicts", async () => {
  const files = {
    "index.html": `<!doctype html><html><head><script type="module" src="/home.js"></script></head><body><iframe src="frame.html"></iframe></body></html>`,
    "frame.html": page("frame.js"),
    "home.ts": `const snapshot = JSON.parse(sessionStorage.getItem("n") ?? '{"n":0}');
      await new Promise(resolve => setTimeout(resolve, 0));
      snapshot.n += 1;
      sessionStorage.setItem("n", JSON.stringify(snapshot));
    `,
    "frame.ts": `sessionStorage.setItem("n", '{"n":10}');`,
  }
  const witness = finding(await run(STORAGE, files), STORAGE)
  expect(witness.meta).toMatchObject({
    storage: "sessionStorage",
    intervening: [{ value: '{"n":10}' }],
  })
  const snapshot = witness.meta?.snapshot as { agent: number }
  const concurrent = witness.meta?.intervening as { agent: number }[]
  expect(concurrent).toHaveLength(1)
  expect(snapshot.agent).toBe(concurrent[0]!.agent)
  const ordered = { ...files, "home.ts": files["home.ts"].replace("new Promise(resolve => setTimeout(resolve, 0))", "Promise.resolve()") }
  proof(await run(STORAGE, ordered), STORAGE, "SnapshotFresh")
}, 70_000)

test("an actual abort task removes a queued Web Lock request", async () => {
  const source = `const locks = navigator.locks;
    locks.request("key", async () => {
      const ctrl = new AbortController();
      setTimeout(() => ctrl.abort(), 0);
      await locks.request("key", {signal:ctrl.signal}, () => "unreachable");
    });`
  proof(await run(LOCK, source), LOCK, "RequestDoesNotDeadlock")
  const stalled = source.replace("setTimeout(() => ctrl.abort(), 0);", "")
  expect(finding(await run(LOCK, stalled), LOCK).meta?.callbackDependencies).toMatchObject([{ holding: 1, waitingFor: 2 }])
}, 70_000)

test("distinguishes successful OffscreenCanvas transfer from a failed structured clone", async () => {
  const setup = `const canvas = new OffscreenCanvas(4,6); const copy = canvas;`
  const bad = `${setup} const moved = structuredClone({canvas}, {transfer:[canvas]}); copy.getContext("2d");`
  expect(finding(await run(TRANSFER, bad), TRANSFER).meta).toMatchObject({ detached: true, operation: "canvas.getContext" })
  const safe = `${setup} try { structuredClone(canvas, {transfer:[canvas, copy]}); } catch {}
    copy.getContext("2d");`
  proof(await run(TRANSFER, safe), TRANSFER, "AttachedFor")
}, 70_000)

test("checks schema operations after an upgrade transaction's active job ends", async () => {
  const source = `const request = indexedDB.open("migration", 1);
    request.onupgradeneeded = async () => {
      const handle = request.result;
      await new Promise(resolve => setTimeout(resolve, 0));
      handle.createObjectStore("records");
    };`
  expect(finding(await run(IDB, source), IDB).meta).toMatchObject({ database: "migration", operation: "createObjectStore", activeTurn: 0 })
  proof(await run(IDB, source.replace("new Promise(resolve => setTimeout(resolve, 0))", "Promise.resolve()")), IDB, "TransactionAllows")
}, 70_000)
