import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser/launcher"

const chromium = findChromiumBinary()

test.skipIf(chromium === undefined)(
  "Chromium runs timer clamps, checkpoint reactions, observer delivery and rejected promise reporting",
  async () => {
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chromium! })
    if (browser.status !== "ready") throw new Error("Chromium is required for native event-loop replay.")
    const { page } = browser
    try {
      await page.navigate("data:text/html,<!doctype html><html><body></body></html>")
      const result = await page.evaluate<{
        elapsed: number
        reaction: readonly string[]
        mutation: readonly string[]
        resize: readonly number[]
        resizeErrors: number
        rejections: readonly string[]
      }>(`(async () => {
        const elapsed = await new Promise(resolve => {
          function nested(depth) {
            const started = performance.now();
            setTimeout(() => {
              if (depth < 6) nested(depth + 1);
              else resolve(performance.now() - started);
            }, 0);
          }
          nested(0);
        });
        const reaction = [];
        let settle;
        const pending = new Promise(resolve => { settle = resolve; });
        queueMicrotask(() => { reaction.push("register"); pending.then(() => reaction.push("reaction")); });
        await new Promise(resolve => setTimeout(() => { reaction.push("settle"); settle(); resolve(); }, 0));

        const mutation = await new Promise(resolve => {
          const watched = document.createElement("div");
          document.body.append(watched);
          const log = [];
          const observer = new MutationObserver(records => {
            log.push(...records.map(row => row.attributeName));
            if (log.length === 3) {
              observer.disconnect();
              resolve(log);
            } else watched.setAttribute("data-step", "same");
          });
          observer.observe(watched, { attributes: true });
          watched.setAttribute("data-step", "same");
        });

        const box = document.createElement("div");
        box.style.width = box.style.height = "10px";
        document.body.append(box);
        const resize = [];
        let resizeErrors = 0;
        addEventListener("error", event => {
          if (event.message.includes("ResizeObserver loop")) {
            resizeErrors++;
            event.preventDefault();
          }
        });
        await new Promise(resolve => {
          const observer = new ResizeObserver(([entry]) => {
            resize.push(entry.contentRect.width);
            if (resize.length === 1) box.style.width = "20px";
            else {
              observer.disconnect();
              resolve();
            }
          });
          observer.observe(box);
        });

        const rejections = [];
        const reportLate = new Promise(resolve => {
          addEventListener("unhandledrejection", event => {
            event.preventDefault();
            rejections.push(event.reason);
            if (event.reason === "later task") resolve();
          });
        });
        const now = Promise.reject("same checkpoint");
        queueMicrotask(() => now.catch(() => {}));
        const later = Promise.reject("later task");
        await reportLate;
        await new Promise(resolve => setTimeout(() => { later.catch(() => {}); resolve(); }, 0));
        return { elapsed, reaction, mutation, resize, resizeErrors, rejections };
      })()`)
      expect(result.elapsed).toBeGreaterThanOrEqual(3.5)
      expect(result.reaction).toEqual(["register", "settle", "reaction"])
      expect(result.mutation).toEqual(["data-step", "data-step", "data-step"])
      expect(result.resize).toEqual([10, 20])
      expect(result.resizeErrors).toBeGreaterThan(0)
      expect(result.rejections).toEqual(["later task"])
    } finally {
      await browser.close()
    }
  },
  30_000
)

test.skipIf(chromium === undefined)(
  "Chromium blurs the previously focused input before clicking the pressed receiver",
  async () => {
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chromium! })
    if (browser.status !== "ready") throw new Error("Chromium is required for native pointer replay.")
    const { page } = browser
    try {
      await page.navigate("data:text/html,<!doctype html><html><body></body></html>")
      const replay = async (remove: boolean): Promise<readonly string[]> => {
        const { x, y } = await page.evaluate<{ x: number; y: number }>(`(() => {
          document.body.innerHTML = '<input id="field"><button id="button" type="button">Apply</button>';
          window.trace = [];
          const field = document.getElementById("field");
          const button = document.getElementById("button");
          field.focus();
          field.addEventListener("blur", () => {
            trace.push("blur");
            if (${remove}) button.remove();
          });
          button.addEventListener("pointerdown", () => trace.push("pointerdown"));
          button.addEventListener("click", () => trace.push("click"));
          const rect = button.getBoundingClientRect();
          return { x: rect.left + rect.width / 2, y: rect.top + rect.height / 2 };
        })()`)
        await page.send("Input.dispatchMouseEvent", { type: "mouseMoved", x, y })
        await page.send("Input.dispatchMouseEvent", { type: "mousePressed", button: "left", clickCount: 1, x, y })
        await page.send("Input.dispatchMouseEvent", { type: "mouseReleased", button: "left", clickCount: 1, x, y })
        return page.evaluate<readonly string[]>("window.trace")
      }
      expect(await replay(true)).toEqual(["pointerdown", "blur"])
      expect(await replay(false)).toEqual(["pointerdown", "blur", "click"])
    } finally {
      await browser.close()
    }
  },
  30_000
)
