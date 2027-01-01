import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser/launcher"

const chrome = findChromiumBinary()

test.skipIf(chrome === undefined)(
  "Chromium replays a late Atomics notification, byte layout and sender detachment",
  async () => {
    const server = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch(request) {
        const headers = {
          "Cross-Origin-Opener-Policy": "same-origin",
          "Cross-Origin-Embedder-Policy": "require-corp",
          "Content-Type": request.url.endsWith("/read.js") ? "text/javascript" : "text/html",
        }
        const body = request.url.endsWith("/read.js")
          ? `self.onmessage = ({data}) => {
            const view = new Int32Array(data);
            const status = Atomics.wait(view, 0, 0, 10);
            self.postMessage({status, byte: new Uint8Array(data, 1, 1)[0]});
          };`
          : "<!doctype html><title>Shared storage replay</title>"
        return new Response(body, { headers })
      },
    })
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chrome! })
    if (browser.status !== "ready") {
      await server.stop(true)
      throw new Error("A real Chromium session is required for storage replay.")
    }
    try {
      const { page } = browser
      await page.navigate(server.url.href)
      const result = await page.evaluate<{
        isolated: boolean
        before: number
        late: { status: string; byte: number }
        signalled: { status: string; byte: number }
        waitError: string
        detached: number
        viewRead: boolean
        sliceError: string
        moved: number
      }>(`(async () => {
      const regions = new SharedArrayBuffer(8);
      const words = new Int32Array(regions);
      const worker = new Worker("/read.js");
      const reply = () => new Promise(resolve => worker.addEventListener("message", event => resolve(event.data), {once:true}));
      const before = Atomics.notify(words, 0);
      const first = reply();
      worker.postMessage(regions);
      const late = await first;
      Atomics.store(words, 0, 514);
      const second = reply();
      worker.postMessage(regions);
      const signalled = await second;
      let waitError = "";
      try { Atomics.wait(words, 0, 0, 0); } catch (error) { waitError = error.name; }
      const buffer = new ArrayBuffer(8);
      const view = new Uint8Array(buffer);
      view[0] = 17;
      const channel = new MessageChannel();
      const received = new Promise(resolve => { channel.port2.onmessage = event => resolve(event.data); });
      channel.port1.postMessage(buffer, {transfer:[buffer]});
      let sliceError = "";
      try { buffer.slice(0); } catch (error) { sliceError = error.name; }
      const moved = new Uint8Array(await received)[0];
      worker.terminate();
      return {isolated: crossOriginIsolated, before, late, signalled, waitError,
        detached: buffer.byteLength, viewRead: view[0] === undefined, sliceError, moved};
    })()`)
      expect(result).toEqual({
        isolated: true,
        before: 0,
        late: { status: "timed-out", byte: 0 },
        signalled: { status: "not-equal", byte: 2 },
        waitError: "TypeError",
        detached: 0,
        viewRead: true,
        sliceError: "TypeError",
        moved: 17,
      })
    } finally {
      await browser.close()
      await server.stop(true)
    }
  },
  45_000
)

test.skipIf(chrome === undefined)(
  "Chromium replays inactive IndexedDB transactions, versionchange barriers and retained Web Locks",
  async () => {
    const server = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch: () => new Response("<!doctype html><title>Browser storage replay</title>", { headers: { "Content-Type": "text/html" } }),
    })
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chrome! })
    if (browser.status !== "ready") {
      await server.stop(true)
      throw new Error("A real Chromium session is required for storage replay.")
    }
    try {
      const { page } = browser
      await page.navigate(server.url.href)
      const result = await page.evaluate<{
        late: string
        progression: string[]
        blocked: boolean
        lockNames: { held: (string | undefined)[]; pending: (string | undefined)[] }
      }>(`(async () => {
      const requestResult = req => new Promise((resolve, reject) => {
        req.addEventListener("success", () => resolve(req.result), {once:true});
        req.addEventListener("error", () => reject(req.error), {once:true});
      });
      const opened = indexedDB.open("fixture", 1);
      opened.onupgradeneeded = () => {
        opened.result.createObjectStore("a");
        opened.result.createObjectStore("b");
      };
      const db = await requestResult(opened);
      const tx = db.transaction(["a","b"], "readwrite");
      const reverse = db.transaction(["b","a"], "readwrite");
      const progression = [];
      tx.oncomplete = () => progression.push("first");
      const finished = new Promise(resolve => {
        reverse.oncomplete = () => { progression.push("second"); resolve(); };
      });
      const handle = tx.objectStore("a");
      await Promise.resolve();
      handle.put("early", "demo");
      reverse.objectStore("b").put("second", "demo");
      await new Promise(resolve => setTimeout(resolve, 0));
      let late = "";
      try { handle.put("late", "demo"); } catch (error) { late = error.name; }
      await finished;
      let blocked = false;
      const upgrade = indexedDB.open("fixture", 2);
      upgrade.onblocked = () => { blocked = true; db.close(); };
      const upgraded = await requestResult(upgrade);
      upgraded.close();
      const cancel = new AbortController();
      let initiated;
      const issued = new Promise(resolve => { initiated = resolve; });
      const cycle = navigator.locks.request("inventory", async () => {
        const next = navigator.locks.request("inventory", {signal:cancel.signal}, () => "inner");
        initiated();
        await next;
      });
      void cycle.catch(() => {});
      await issued;
      const snapshot = await navigator.locks.query();
      const lockNames = {held: snapshot.held.map(item => item.name), pending: snapshot.pending.map(item => item.name)};
      cancel.abort();
      return {late, progression, blocked, lockNames};
    })()`)
      expect(result).toEqual({
        late: "TransactionInactiveError",
        progression: ["first", "second"],
        blocked: true,
        lockNames: { held: ["inventory"], pending: ["inventory"] },
      })
    } finally {
      await browser.close()
      await server.stop(true)
    }
  },
  45_000
)

test.skipIf(chrome === undefined)(
  "Chromium replays a stale update across an explicitly opened tab",
  async () => {
    const server = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch(request) {
        const child = `<!doctype html><script>
        const sync = new BroadcastChannel("prefs-replay");
        sync.onmessage = event => {
          if (event.data !== "write") return;
          const current = JSON.parse(localStorage.getItem("prefs"));
          current.b += 1;
          localStorage.setItem("prefs", JSON.stringify(current));
          sessionStorage.setItem("private", "child");
          sync.postMessage("written");
          close();
        };
        sync.postMessage("ready");
      </script>`
        return new Response(request.url.endsWith("/other.html") ? child : "<!doctype html><title>Storage replay</title>", { headers: { "Content-Type": "text/html" } })
      },
    })
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chrome! })
    if (browser.status !== "ready") {
      await server.stop(true)
      throw new Error("A real Chromium session is required for storage replay.")
    }
    try {
      const { page } = browser
      await page.navigate(server.url.href)
      const result = await page.evaluate<{ intervening: object; final: object; session: string }>(`(async () => {
      localStorage.setItem("prefs", '{"a":0,"b":0}');
      sessionStorage.setItem("private", "parent");
      const sync = new BroadcastChannel("prefs-replay");
      const once = value => new Promise(resolve => {
        const receive = event => {
          if (event.data !== value) return;
          sync.removeEventListener("message", receive);
          resolve();
        };
        sync.addEventListener("message", receive);
      });
      const ready = once("ready");
      window.open("/other.html", "_blank", "noopener");
      await ready;
      const snapshot = JSON.parse(localStorage.getItem("prefs"));
      const written = once("written");
      sync.postMessage("write");
      await written;
      const intervening = JSON.parse(localStorage.getItem("prefs"));
      snapshot.a += 1;
      localStorage.setItem("prefs", JSON.stringify(snapshot));
      sync.close();
      return {intervening, final: JSON.parse(localStorage.getItem("prefs")), session: sessionStorage.getItem("private")};
    })()`)
      expect(result).toEqual({ intervening: { a: 0, b: 1 }, final: { a: 1, b: 0 }, session: "parent" })
    } finally {
      await browser.close()
      await server.stop(true)
    }
  },
  45_000
)

test.skipIf(chrome === undefined)(
  "Chromium preserves transfer detachment when a shared worker cannot receive shared memory",
  async () => {
    const server = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch(request) {
        const worker = request.url.endsWith("/shared.js")
        const headers = {
          "Cross-Origin-Opener-Policy": "same-origin",
          "Cross-Origin-Embedder-Policy": "require-corp",
          "Content-Type": worker ? "text/javascript" : "text/html",
        }
        const source = worker
          ? `self.onconnect = ({ports:[port]}) => {
        port.onmessage = () => port.postMessage("received");
        port.onmessageerror = () => port.postMessage("messageerror");
        port.postMessage({ isolated: crossOriginIsolated, sharedConstructor: typeof SharedArrayBuffer });
      };`
          : "<!doctype html><title>Cross-cluster replay</title>"
        return new Response(source, { headers })
      },
    })
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chrome! })
    if (browser.status !== "ready") {
      await server.stop(true)
      throw new Error("A real Chromium session is required for transfer replay.")
    }
    try {
      const { page } = browser
      await page.navigate(server.url.href)
      const result = await page.evaluate<{
        received: string
        bufferDetached: boolean
        offscreenError: string
        offscreenWidth: number
        sharedConstructor: string
        isolated: boolean
      }>(`(async () => {
      const shared = new SharedWorker("/shared.js");
      const ready = new Promise(resolve => { shared.port.onmessage = event => resolve(event.data); });
      const agent = await ready;
      const bytes = new ArrayBuffer(8);
      const block = new SharedArrayBuffer(8);
      const response = new Promise(resolve => { shared.port.onmessage = event => resolve(event.data); });
      shared.port.postMessage({bytes, block}, [bytes]);
      const received = await response;

      const canvas = new OffscreenCanvas(4, 6);
      const transferred = structuredClone(canvas, {transfer:[canvas]});
      let offscreenError = "";
      try { canvas.getContext("2d"); } catch(error) { offscreenError = error.name; }
      return {received, bufferDetached: bytes.byteLength === 0,
        offscreenError, offscreenWidth: transferred.width, ...agent};
    })()`)
      expect(result).toMatchObject({ received: "messageerror", bufferDetached: true, offscreenError: "InvalidStateError", offscreenWidth: 4 })
      expect(result.sharedConstructor).toBe(result.isolated ? "function" : "undefined")
    } finally {
      await browser.close()
      await server.stop(true)
    }
  },
  45_000
)
