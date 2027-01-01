import { expect, test } from "bun:test"
import { spawnSync } from "node:child_process"

const native = (source: string): unknown => {
  const result = spawnSync("node", ["-e", source], { encoding: "utf8", timeout: 5_000 })
  expect(result.status).toBe(0)
  expect(result.stderr).toBe("")
  return JSON.parse(result.stdout)
}

test("replays next-tick progress after exact finite prefixes and the CommonJS microtask order", () => {
  expect(
    native(`
    const order = [];
    let remaining = 5;
    function pump() { order.push("tick"); if (--remaining > 0) process.nextTick(pump); }
    queueMicrotask(() => order.push("microtask"));
    process.nextTick(pump);
    setImmediate(() => console.log(JSON.stringify(order)));
  `)
  ).toEqual(["tick", "tick", "tick", "tick", "tick", "microtask"])
})

test("replays emitter alias identity and persistent listener counts", () => {
  expect(
    native(`
    const { EventEmitter } = require("node:events");
    const result = [];
    for (const preserve of [false, true]) {
      const signal = new EventEmitter();
      const alias = signal;
      const original = () => result.push("handled");
      signal.on("error", original);
      alias.off("error", preserve ? () => {} : original);
      try { alias.emit("error", new Error("sample")); }
      catch (error) { result.push(error.message); }
    }
    const shared = new EventEmitter();
    const requests = [];
    for (let i = 0; i < 2; i++) {
      shared.on("item", () => {});
      requests.push(shared.listenerCount("item"));
    }
    console.log(JSON.stringify({result, requests}));
  `)
  ).toEqual({ result: ["sample", "handled"], requests: [1, 2] })
})

test("replays manual callback transfer and AsyncResource.bind with distinct request stores", () => {
  expect(
    native(`
    const { AsyncLocalStorage, AsyncResource } = require("node:async_hooks");
    const storage = new AsyncLocalStorage();
    let captured, bound;
    storage.run("first", () => {
      captured = () => storage.getStore() ?? null;
      bound = AsyncResource.bind(captured);
    });
    setImmediate(() => {
      const absent = captured();
      storage.run("second", () => console.log(JSON.stringify([absent, captured(), bound()])));
    });
  `)
  ).toEqual([null, "second", "first"])
})

test("replays pressure against a native writable and contrasts plain pipe and pipeline errors", () => {
  expect(
    native(`
    const { once } = require("node:events");
    const { Writable, PassThrough, pipeline } = require("node:stream");
    (async () => {
      const writer = new Writable({ highWaterMark: 1, write(_chunk, _encoding, done) { setImmediate(done); } });
      const first = writer.write("a");
      const beforeDrain = writer.writableNeedDrain;
      await once(writer, "drain");
      const afterDrain = writer.writableNeedDrain;
      const second = writer.write("b");
      await once(writer, "drain");
      const source = new PassThrough(), target = new PassThrough();
      source.on("error", () => {});
      source.pipe(target);
      source.destroy(new Error("sample"));
      await new Promise((resolve) => setImmediate(resolve));
      const from = new PassThrough(), to = new PassThrough();
      const failure = await new Promise((resolve) => {
        pipeline(from, to, (error) => resolve(error.message));
        from.destroy(new Error("sample"));
      });
      console.log(JSON.stringify({ first, beforeDrain, afterDrain, second, plainDestroyed: target.destroyed, pipelineDestroyed: to.destroyed, failure }));
    })();
  `)
  ).toEqual({ first: false, beforeDrain: true, afterDrain: false, second: false, plainDestroyed: false, pipelineDestroyed: true, failure: "sample" })
})

test("replays a controlled disappearance and child word boundaries with local data", () => {
  expect(
    native(`
    const { mkdtempSync, writeFileSync, existsSync, readFileSync, unlinkSync, rmSync } = require("node:fs");
    const { join } = require("node:path");
    const { tmpdir } = require("node:os");
    const { execSync, execFileSync } = require("node:child_process");
    const directory = mkdtempSync(join(tmpdir(), "screenproof-node-native-"));
    try {
      const file = join(directory, "sample.txt");
      writeFileSync(file, "sample");
      const checked = existsSync(file);
      unlinkSync(file);
      let failure;
      try { readFileSync(file, "utf8"); } catch (error) { failure = error.code; }
      const word = "two words";
      const shell = execSync("printf '%s|' " + word, { encoding: "utf8" });
      const direct = execFileSync("printf", ["%s|", word], { encoding: "utf8" });
      console.log(JSON.stringify({ checked, failure, shell, direct }));
    } finally { rmSync(directory, { recursive: true, force: true }); }
  `)
  ).toEqual({ checked: true, failure: "ENOENT", shell: "two|words|", direct: "two words|" })
})
