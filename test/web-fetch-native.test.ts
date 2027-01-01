import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser/launcher"

const chromium = findChromiumBinary()

test.skipIf(chromium === undefined)(
  "Chromium replays browser Fetch filters, redirect handling, reader locks, origin serialization and timeout order",
  async () => {
    let appOrigin = ""
    let authorizationReceived: string | null | undefined
    const other = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch(request) {
        const url = new globalThis.URL(request.url)
        if (url.pathname === "/redirected") authorizationReceived = request.headers.get("authorization")
        const exact = url.pathname === "/redirected"
        return new globalThis.Response('{"ok":true}', {
          headers: { "access-control-allow-origin": exact ? appOrigin : "*", "access-control-allow-credentials": "true" },
        })
      },
    })
    const app = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch(request) {
        const url = new globalThis.URL(request.url)
        if (url.pathname === "/redirect") return new globalThis.Response(null, { status: 302, headers: { location: new globalThis.URL("/redirected", other.url).href } })
        if (url.pathname === "/error") return new globalThis.Response('{"error":"test"}', { status: 409 })
        return new globalThis.Response("<!doctype html><title>Fetch fixture</title>", { headers: { "content-type": "text/html" } })
      },
    })
    appOrigin = app.url.origin
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chromium! })
    if (browser.status !== "ready") {
      await app.stop(true)
      await other.stop(true)
      throw new Error("Chromium is required for the browser Fetch replay.")
    }
    try {
      const { page } = browser
      await page.navigate(app.url.href)
      const actual = await page.evaluate<unknown>(`(async () => {
      const base = ${JSON.stringify(other.url.origin)};
      const rejected = await fetch(base + "/wildcard", { credentials: "include" }).then(() => null, error => error.name);
      const opaque = await fetch(base + "/wildcard", { mode: "no-cors" });
      const opaqueJson = await opaque.json().then(() => null, error => error.name);
      const opaqueText = await opaque.text();
      const declaredError = await fetch("/error");
      const errorBody = await declaredError.json();
      const firstBody = new Response("plain");
      await firstBody.json().catch(() => undefined);
      const consumed = await firstBody.text().then(() => null, error => error.name);
      const redirected = await fetch("/redirect", { credentials: "include", headers: { Authorization: "Synthetic probe" } });
      const manual = await fetch("/redirect", { redirect: "manual" });
      const source = new ReadableStream({ start(controller) { controller.enqueue(new Uint8Array([65])); } });
      const reader = source.getReader();
      await reader.read();
      await reader.cancel();
      const lockedAfterCancel = source.locked;
      reader.releaseLock();
      const split = [Uint8Array.of(226), Uint8Array.of(130, 172)];
      const once = new TextDecoder();
      const decoder = new TextDecoder();
      const lossy = split.map(value => once.decode(value)).join("");
      const sound = split.map(value => decoder.decode(value, { stream: true })).join("") + decoder.decode();
      const first = new URL("data:text/plain,first");
      const second = new URL("data:text/plain,second");
      const timer = AbortSignal.timeout(1);
      const combined = AbortSignal.any([timer]);
      let events = 0;
      combined.addEventListener("abort", () => events++, { once: true });
      await new Promise(resolve => setTimeout(resolve, 45));
      const atBackoff = combined.aborted;
      const alreadyAborted = await fetch("/error", { signal: combined }).then(() => null, error => error.name);
      return {
        rejected, opaque: { type: opaque.type, status: opaque.status, body: opaque.body, json: opaqueJson, text: opaqueText },
        legitimate: { status: declaredError.status, errorBody }, consumed, redirected: redirected.ok, manual: manual.type,
        lockedAfterCancel, lockedAfterRelease: source.locked, lossy, sound, sameSerialization: first.origin === second.origin,
        atBackoff, events, alreadyAborted,
      };
    })()`)
      expect(actual).toEqual({
        rejected: "TypeError",
        opaque: { type: "opaque", status: 0, body: null, json: "SyntaxError", text: "" },
        legitimate: { status: 409, errorBody: { error: "test" } },
        consumed: "TypeError",
        redirected: true,
        manual: "opaqueredirect",
        lockedAfterCancel: true,
        lockedAfterRelease: false,
        lossy: "���",
        sound: "€",
        sameSerialization: true,
        atBackoff: true,
        events: 1,
        alreadyAborted: "TimeoutError",
      })
      expect(authorizationReceived).toBeNull()
    } finally {
      await browser.close()
      await app.stop(true)
      await other.stop(true)
    }
  },
  45_000
)
