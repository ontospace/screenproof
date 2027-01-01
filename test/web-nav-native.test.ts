import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser/launcher"

const chromium = findChromiumBinary()

test.skipIf(chromium === undefined)(
  "Chromium replays synthetic Back, URL resolution, Blob acquisition, and form submission traces",
  async () => {
    let received = 0
    const server = Bun.serve({
      hostname: "127.0.0.1",
      port: 0,
      fetch(request) {
        const { pathname } = new URL(request.url)
        if (pathname === "/native-submit") received += 1
        return new Response("<!doctype html><html><head></head><body></body></html>", { headers: { "content-type": "text/html" } })
      },
    })
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chromium! })
    if (browser.status !== "ready") {
      await server.stop(true)
      throw new Error("Chromium is required for the navigation replay.")
    }
    const { page } = browser
    try {
      await page.navigate(server.url.href)
      const nativeHistory = await page.evaluate<{ blocked: string[]; progressed: string; pushesFireEvents: number }>(`(async () => {
        history.replaceState({ visit: 'first' }, '', '#first');
        let pushesFireEvents = 0;
        const countTraversal = () => pushesFireEvents++;
        addEventListener('popstate', countTraversal);
        history.pushState({ visit: 'second' }, '', '#second');
        await Promise.resolve();
        removeEventListener('popstate', countTraversal);
        const replenish = () => history.pushState({ visit: 'second' }, '', '#second');
        addEventListener('popstate', replenish);
        const pressBack = () => new Promise(resolve => {
          addEventListener('popstate', () => resolve(location.hash), { once: true });
          history.back();
        });
        const blocked = [await pressBack(), await pressBack()];
        removeEventListener('popstate', replenish);
        const progressed = await pressBack();
        return { blocked, progressed, pushesFireEvents };
      })()`)
      expect(nativeHistory).toEqual({ blocked: ["#second", "#second"], progressed: "#first", pushesFireEvents: 0 })

      const urls = await page.evaluate<{ base: string; origin: string; protocol: string; customOrigin: string }>(`(() => {
        const local = new URL('/screenproof', 'https://INSIDE.invalid:443/base');
        const custom = new URL('web+screenproof:local');
        return { base: local.href, origin: local.origin, protocol: local.protocol, customOrigin: custom.origin };
      })()`)
      expect(urls).toEqual({ base: "https://inside.invalid/screenproof", origin: "https://inside.invalid", protocol: "https:", customOrigin: "null" })

      const objectUrls = await page.evaluate<{ awaiting: string; acquired: string; revoked: boolean; constructedOnly: string; fragmentLive: boolean }>(`(async () => {
        const img = new Image();
        const bytes = new Blob(['<svg xmlns="http://www.w3.org/2000/svg" width="1" height="1"></svg>'], { type: 'image/svg+xml' });
        const url = URL.createObjectURL(bytes);
        const completion = new Promise(resolve => {
          img.addEventListener('load', () => resolve('load'), { once: true });
          img.addEventListener('error', () => resolve('error'), { once: true });
          setTimeout(() => resolve('timeout'), 2000);
        });
        img.src = url;
        URL.revokeObjectURL(url);
        const awaiting = await completion;
        const second = URL.createObjectURL(new Blob(['acquired']));
        const request = fetch(second);
        URL.revokeObjectURL(second);
        const acquired = await (await request).text();
        const revoked = await fetch(second).then(() => false, () => true);
        const third = URL.createObjectURL(new Blob(['request']));
        const constructed = new Request(third);
        URL.revokeObjectURL(third);
        const constructedOnly = await fetch(constructed).then(() => 'loaded', () => 'rejected');
        const fourth = URL.createObjectURL(new Blob(['fragment']));
        URL.revokeObjectURL(fourth + '#fragment');
        const fragmentLive = await fetch(fourth).then(response => response.ok, () => false);
        URL.revokeObjectURL(fourth);
        return { awaiting, acquired, revoked, constructedOnly, fragmentLive };
      })()`)
      expect(objectUrls).toEqual({ awaiting: "error", acquired: "acquired", revoked: true, constructedOnly: "loaded", fragmentLive: true })

      const forms = await page.evaluate<{ invalid: number; events: number; overlaps: number; guarded: number }>(`(async () => {
        const frame = document.createElement('iframe');
        frame.name = 'screenproof-submit-test';
        document.body.append(frame);
        const form = document.createElement('form');
        form.target = frame.name;
        form.method = 'post';
        form.action = '/native-submit';
        const field = document.createElement('input');
        field.required = true;
        form.append(field);
        document.body.append(form);
        let invalid = 0;
        let events = 0;
        field.addEventListener('invalid', () => invalid++);
        form.addEventListener('submit', (event) => { events++; event.preventDefault(); });
        form.requestSubmit();
        const loaded = new Promise(resolve => frame.addEventListener('load', resolve, { once: true }));
        form.submit();
        await loaded;
        const observed = events;
        field.value = 'ok';
        let overlaps = 0;
        let release;
        const pending = new Promise(resolve => release = resolve);
        const active = async () => { overlaps++; await pending; };
        form.addEventListener('submit', active);
        form.requestSubmit();
        form.requestSubmit();
        form.removeEventListener('submit', active);
        let guarded = 0;
        let locked = false;
        form.addEventListener('submit', async () => {
          if (locked) return;
          locked = true;
          try { guarded++; await pending; } finally { locked = false; }
        });
        form.requestSubmit();
        form.requestSubmit();
        release();
        await pending;
        return { invalid, events: observed, overlaps, guarded };
      })()`)
      expect(forms).toEqual({ invalid: 1, events: 0, overlaps: 2, guarded: 1 })
      expect(received).toBe(1)
    } finally {
      await browser.close()
      await server.stop(true)
    }
  },
  40000
)
