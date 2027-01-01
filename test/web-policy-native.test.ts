import { expect, test } from "bun:test"
import { URL } from "node:url"
import { findChromiumBinary, launchBrowser } from "../src/browser/launcher"

const chromium = findChromiumBinary()
const document = (body: string): string => "<!doctype html><html><head></head><body>" + body + "</body></html>"

test.skipIf(chromium === undefined)(
  "Chromium exercises the local policy conformance cases and a persisted pageshow",
  async () => {
    let completeRefresh: () => void = () => undefined
    const refreshed = new Promise<void>((resolve) => {
      completeRefresh = resolve
    })
    let refreshCount = 0
    const server = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch(request) {
        const { pathname } = new URL(request.url)
        const headers = new Headers({ "content-type": "text/html; charset=utf-8" })
        if (pathname === "/types") {
          headers.set("Content-Security-Policy", "require-trusted-types-for 'script'; trusted-types local-toy")
        }
        if (pathname === "/isolated") {
          headers.set("Cross-Origin-Opener-Policy", "same-origin")
          headers.set("Cross-Origin-Embedder-Policy", "require-corp")
        }
        if (pathname === "/restore")
          return new Response(
            document(`<script>
          globalThis.identity = Math.random();
          globalThis.transitions = [];
          addEventListener("pageshow", event => {
            transitions.push(event.persisted);
            if (event.persisted) void fetch("/refresh");
          });
        </script>`),
            { headers }
          )
        if (pathname === "/refresh") {
          refreshCount += 1
          completeRefresh()
          return new Response("refreshed")
        }
        const body = pathname === "/activation" ? '<button id="trigger">Run</button><input type="date" id="picker">' : "<main>local policy fixture</main>"
        return new Response(document(body), { headers })
      },
    })
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chromium!, extraArgs: ["--enable-bfcache"] })
    if (browser.status !== "ready") {
      await server.stop(true)
      throw new Error("Chromium is required for the native policy replay.")
    }
    const { page } = browser
    const local = (path: string): string => new URL(path, server.url).href
    try {
      await page.navigate(local("/types"))
      const trust = await page.evaluate<{ direct: string; accepted: string; inherited: string; opaque: boolean }>(`(() => {
        let direct = 'accepted';
        try { document.body.innerHTML = '<span>plain</span>'; } catch (error) { direct = error.name; }
        const policy = trustedTypes.createPolicy('local-toy', { createHTML: input => input });
        const content = document.createElement('section');
        document.body.append(content);
        content.innerHTML = policy.createHTML('<span>policy input</span>');
        const inherits = document.createElement('iframe');
        document.body.append(inherits);
        let inherited = 'accepted';
        try { inherits.contentDocument.body.innerHTML = '<p>plain</p>'; } catch (error) { inherited = error.name; }
        const opaque = document.createElement('iframe');
        opaque.setAttribute('sandbox', 'allow-scripts');
        document.body.append(opaque);
        return { direct, accepted: content.textContent, inherited, opaque: opaque.contentDocument === null };
      })()`)
      expect(trust).toEqual({ direct: "TypeError", accepted: "policy input", inherited: "TypeError", opaque: true })

      await page.navigate(local("/memory"))
      const isolatedBefore = await page.evaluate<{ isolated: boolean; memory: string; rejected: boolean; accepted: boolean }>(`(() => {
        document.cookie = 'toy_rejected=1; SameSite=None';
        document.cookie = 'toy_accepted=1; SameSite=None; Secure';
        return {
          isolated: crossOriginIsolated,
          memory: typeof SharedArrayBuffer,
          rejected: document.cookie.includes('toy_rejected='),
          accepted: document.cookie.includes('toy_accepted='),
        };
      })()`)
      expect(isolatedBefore).toEqual({ isolated: false, memory: "undefined", rejected: false, accepted: true })
      await page.navigate(local("/isolated"))
      expect(await page.evaluate(`({ isolated: crossOriginIsolated, bytes: new SharedArrayBuffer(8).byteLength })`)).toEqual({ isolated: true, bytes: 8 })

      await page.navigate(local("/activation"))
      const target = await page.evaluate<{ x: number; y: number }>(`(() => {
        const button = document.getElementById('trigger');
        const picker = document.getElementById('picker');
        globalThis.onGesture = new Promise(resolve => button.addEventListener('click', async event => {
          await Promise.resolve();
          const before = navigator.userActivation.isActive;
          let first = 'opened';
          let second = 'opened';
          try { picker.showPicker(); } catch (error) { first = error.name; }
          try { picker.showPicker(); } catch (error) { second = error.name; }
          resolve({ trusted: event.isTrusted, before, first, second, after: navigator.userActivation.isActive });
        }, { once: true }));
        const { x, y, width, height } = button.getBoundingClientRect();
        return { x: x + width / 2, y: y + height / 2 };
      })()`)
      await page.send("Input.dispatchMouseEvent", { type: "mousePressed", button: "left", clickCount: 1, ...target })
      await page.send("Input.dispatchMouseEvent", { type: "mouseReleased", button: "left", clickCount: 1, ...target })
      expect(await page.evaluate("globalThis.onGesture")).toEqual({ trusted: true, before: true, first: "opened", second: "NotAllowedError", after: false })

      await page.navigate(local("/restore"))
      const identity = await page.evaluate<number>("globalThis.identity")
      await page.navigate(local("/later"))
      const history = (await page.send("Page.getNavigationHistory")) as { entries: { url: string; id: number }[] }
      const earlier = history.entries.find((item) => item.url === local("/restore"))
      expect(earlier).toBeDefined()
      const controller = new AbortController()
      const notCached = page.client.waitForEvent("Page.backForwardCacheNotUsed", (event) => event.sessionId === page.sessionId, 9000, controller.signal)
      let deadline: ReturnType<typeof setTimeout> | undefined
      const timeout = new Promise<never>((_resolve, reject) => {
        deadline = setTimeout(() => reject(new Error("Chromium did not refresh the restored document.")), 7000)
      })
      try {
        await page.send("Page.navigateToHistoryEntry", { entryId: earlier!.id })
        await Promise.race([
          refreshed,
          timeout,
          notCached.then((event) => {
            throw new Error(JSON.stringify(event.params))
          }),
        ])
      } finally {
        controller.abort()
        if (deadline !== undefined) clearTimeout(deadline)
      }
      expect(await page.evaluate("({ identity: globalThis.identity, transitions: globalThis.transitions })")).toEqual({ identity, transitions: [false, true] })
      expect(refreshCount).toBe(1)
    } finally {
      await browser.close()
      await server.stop(true)
    }
  },
  40000
)
