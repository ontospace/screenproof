import { describe, expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser"
import { checkContrast } from "../src/check/color/contrast"
import { lowerCssBundle } from "../src/extract/css"
import { runAutoExtractAudit } from "../src/verify/auto-extract-audit"

const focusRule = "a11y/focus-not-obscured"
const motionRule = "a11y/motion-flash"
const contrastRule = "a11y/contrast"

const styles = (width: number, opaque = true): string => `
  @media (width: 640px) and (height: 480px) {
    :root { scroll-padding-top: 100px; }
    body > #screen { position: fixed; top: 0; left: 0; width: ${width}px; height: 100px; z-index: 2; background: ${opaque ? "black" : "#0002"}; }
    body > #control:focus { position: fixed; top: 20px; left: 40px; width: 80px; height: 30px; z-index: 1; }
  }
`
const body = `<body><a id="control" href="#">Focusable</a><div id="screen"></div></body>`
const html = (head: string, content = body) => `<!doctype html><html><head>${head}</head>${content}</html>`
const focusDocument = (css: string) => ({
  "index.html": html('<link rel="stylesheet" href="./theme.css">'),
  "theme.css": '@import "geometry.css";',
  "geometry.css": css,
})

const audit = async (files: Readonly<Record<string, string>>, ids: readonly string[]) =>
  runAutoExtractAudit({ project: { rootDir: "/css-runtime-example", files: Object.keys(files), readFile: (path) => files[path] }, enabledRuleIds: new Set(ids) })

const contrastCss = `
  @layer base, user;
  :root { --ink: 0 0 0; --stored: rgb(var(--ink)); }
  @layer base { #caption { background: white; color: var(--stored) !important; } }
  @layer user { #caption { --ink: 170 170 170; color: #aaa !important; } }
`

const motionCss = `
  @keyframes flasher {
    0%, 25%, 50%, 75%, 100% { background-color: black; }
    12.5%, 37.5%, 62.5%, 87.5% { background-color: white; }
  }
  #anim { animation: flasher .8s linear infinite; }
  @media (prefers-reduced-motion: reduce) { #anim { animation: none; } }
`

describe("CSS static document and browser replay", () => {
  test("checks the opaque fixed overlay against the actual keyboard-focused box and ordered imports", async () => {
    const failed = await audit(focusDocument(styles(160)), [focusRule])
    const finding = failed.findings.find((f) => f.severity === "error")!
    expect(finding).toMatchObject({
      code: focusRule,
      location: "index.html:1 (#control under #screen)",
      level: "interval-proved",
      message: expect.stringContaining("entirely hides"),
    })
    expect(JSON.parse(finding.counterexample!)).toMatchObject({ target: "#control", overlay: "#screen", viewport: { vw: "640", vh: "480" } })
    const safe = await audit(focusDocument(styles(90)), [focusRule])
    expect(safe.findings.filter((f) => f.severity === "error")).toEqual([])
    expect(safe.proved).toContainEqual(expect.objectContaining({ ruleId: focusRule, file: "index.html", subject: "index.html:1 (#control under #screen)" }))
    const uncertain = await audit(focusDocument(styles(160, false)), [focusRule])
    expect(uncertain.findings).toContainEqual(
      expect.objectContaining({ code: focusRule, level: "unverified", severity: "inconclusive", message: expect.stringContaining("visible paint") })
    )
  })

  test.skipIf(findChromiumBinary() === undefined)(
    "replays cascade, flash windows, and focus coverage in Chromium",
    async () => {
      const proof = await audit({ "ink.css": contrastCss, "motion.css": motionCss }, [contrastRule, motionRule])
      const flash = proof.findings.find((finding) => finding.code === motionRule && finding.severity === "error")!
      const event = JSON.parse(flash.counterexample!) as { readonly transitions: readonly { readonly startMs: string; readonly endMs: string }[] }
      const expectedPaint = lowerCssBundle([{ filePath: "ink.css", source: contrastCss }], { rules: new Set(["contrast"]) }).contrast[0]!.input
      const session = await launchBrowser({ engine: "chromium", startupTimeoutMs: 10_000 })
      if (session.status !== "ready") throw new Error(session.reason)
      try {
        await session.page.setViewport(640, 480)
        for (const [overlayWidth, covered] of [
          [160, true],
          [90, false],
        ] as const) {
          const markup = html(
            `<style>${styles(overlayWidth)}${contrastCss}${motionCss}</style>`,
            `<body><a id="control" href="#">Focusable</a><div id="screen"></div><span id="caption">Text</span><div id="anim"></div></body>`
          )
          await session.page.navigate(`data:text/html,${encodeURIComponent(markup)}`)
          const replay = await session.page.evaluate<{
            viewport: readonly number[]
            focused: string
            covered: boolean
            ink: string
            background: string
            transitions: readonly { from: string; to: string }[]
          }>(`(() => {
          const control = document.querySelector("#control");
          control.focus();
          const overlay = document.querySelector("#screen");
          const targetBox = control.getBoundingClientRect();
          const overlayBox = overlay.getBoundingClientRect();
          const caption = getComputedStyle(document.querySelector("#caption"));
          const animated = document.querySelector("#anim");
          const cssAnimation = animated.getAnimations()[0];
          cssAnimation.pause();
          const paint = (time) => {
            cssAnimation.currentTime = Number(time);
            return getComputedStyle(animated).backgroundColor;
          };
          return {
            viewport: [innerWidth, innerHeight],
            focused: document.activeElement.id,
            covered: overlayBox.left <= targetBox.left && overlayBox.right >= targetBox.right && overlayBox.top <= targetBox.top && overlayBox.bottom >= targetBox.bottom,
            ink: caption.color, background: caption.backgroundColor,
            transitions: ${JSON.stringify(event.transitions)}.map((edge) => ({ from: paint(edge.startMs), to: paint(edge.endMs) }))
          };
        })()`)
          expect(replay.viewport).toEqual([640, 480])
          expect(replay.focused).toBe("control")
          expect(replay.covered).toBe(covered)
          expect(checkContrast({ id: "rendered", foreground: replay.ink, background: replay.background }).ratio).toEqual(checkContrast(expectedPaint).ratio)
          expect(replay.transitions).toHaveLength(8)
          for (const [index, edge] of replay.transitions.entries()) {
            const shades = ["rgb(0, 0, 0)", "rgb(255, 255, 255)"] as const
            expect(edge).toEqual({ from: shades[index % 2]!, to: shades[(index + 1) % 2]! })
          }
        }
      } finally {
        await session.close()
      }
    },
    20_000
  )
})
