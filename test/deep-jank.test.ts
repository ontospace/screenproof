import { describe, expect, it } from "bun:test"
import type { BrowserPageLike } from "../src/browser/geometry-oracle"
import { verifyEngineReceipt } from "../src/receipt"
import {
  analyzeCompositorAnimations,
  analyzeFrameBudget,
  analyzeLayoutThrash,
  analyzeLayoutThrashModules,
  auditPageJank,
  classifyCompositorProperty,
  classifyLayoutRead,
  classifyLayoutWrite,
  joinPipelineState,
  verifyJankDeep,
  type RawJankSnapshot,
} from "../src/verify/deep/jank"

describe("deep/jank: layout-thrash typestate verifier", () => {
  it("models the {Clean, DirtyStyle, DirtyLayout} lattice join", () => {
    expect(joinPipelineState("Clean", "Clean")).toBe("Clean")
    expect(joinPipelineState("Clean", "DirtyStyle")).toBe("DirtyStyle")
    expect(joinPipelineState("DirtyStyle", "DirtyLayout")).toBe("DirtyLayout")
    expect(joinPipelineState("DirtyLayout", "Clean")).toBe("DirtyLayout")
    expect(classifyLayoutWrite("style", "width")).toBe("DirtyLayout")
    expect(classifyLayoutWrite("class", "add")).toBe("DirtyStyle")
    expect(classifyLayoutWrite("dom", "appendChild")).toBe("DirtyLayout")
    expect(classifyLayoutRead("getBoundingClientRect")).toBe("layout")
    expect(classifyLayoutRead("getComputedStyle")).toBe("style")
  })

  it("proves loop-carried forced synchronous reflow (read on i+1 after write on i)", async () => {
    const src = `
      function resizeAll(items: HTMLElement[]) {
        for (let i = 0; i < items.length; i += 1) {
          const el = items[i]
          const h = el.offsetHeight
          el.style.width = h + "px"
        }
      }
    `
    const report = await analyzeLayoutThrash(src, "resize.ts")
    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("bounded-model-checked")
    expect(report.loopReflowCount).toBeGreaterThanOrEqual(1)
    const finding = report.findings.find((f) => f.code === "forced-reflow-loop-cycle")
    expect(finding).toBeDefined()
    expect(finding?.loopCarried).toBe(true)
    expect(finding?.stateAtRead).toBe("DirtyLayout")
    expect(finding?.cycleWitness).toContain("back-edge")
  })

  it("detects direct write-then-read inside .forEach / .map / while", async () => {
    const src = `
      function thrashForEach(nodes: HTMLElement[]) {
        nodes.forEach((n) => {
          n.classList.add("active")
          const style = getComputedStyle(n)
          void style.color
        })
      }
    `
    const report = await analyzeLayoutThrash(src, "foreach.ts")
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "forced-style-recalc-loop" || f.code === "forced-reflow-loop-cycle")).toBe(true)
  })

  it("passes cleanly separated batch-read then batch-write loops with 0 false positives", async () => {
    const src = `
      function batchedResize(items: HTMLElement[]) {
        const heights: number[] = []
        for (const el of items) {
          heights.push(el.getBoundingClientRect().height)
        }
        for (let i = 0; i < items.length; i += 1) {
          items[i].style.height = heights[i] + "px"
        }
      }
    `
    const report = await analyzeLayoutThrash(src, "batched.ts")
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.loopReflowCount).toBe(0)
  })

  it("detects single-hop inter-procedural layout thrashing across modules", async () => {
    const helperMod = {
      fileName: "dom-helpers.ts",
      source: `
        export function measureWidth(el: HTMLElement) { return el.offsetWidth }
        export function applyWidth(el: HTMLElement, w: number) { el.style.width = w + "px" }
      `,
    }
    const callerMod = {
      fileName: "layout-loop.ts",
      source: `
        import { measureWidth, applyWidth } from "./dom-helpers"
        export function run(items: HTMLElement[]) {
          for (const el of items) {
            const w = measureWidth(el)
            applyWidth(el, w + 10)
          }
        }
      `,
    }
    const report = await analyzeLayoutThrashModules([callerMod, helperMod])
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "forced-reflow-loop-cycle" && f.loopCarried)).toBe(true)
  })

  it("flags hot-path forced reflow inside useLayoutEffect and scroll handler", async () => {
    const src = `
      function setup(el: HTMLElement) {
        useLayoutEffect(() => {
          el.appendChild(document.createElement("div"))
          void el.scrollHeight
        }, [])
        window.addEventListener("scroll", () => {
          el.style.top = "10px"
          void el.offsetTop
        }, { passive: true })
      }
    `
    const report = await analyzeLayoutThrash(src, "hot.ts")
    expect(report.findings.some((f) => f.context === "useLayoutEffect")).toBe(true)
    expect(report.findings.some((f) => f.context === "event-handler")).toBe(true)
  })
})

describe("deep/jank: compositor-animation verifier", () => {
  it("classifies properties across CompositorOnly, PaintTriggering, and LayoutTriggering", () => {
    expect(classifyCompositorProperty("transform")).toBe("CompositorOnly")
    expect(classifyCompositorProperty("opacity")).toBe("CompositorOnly")
    expect(classifyCompositorProperty("clip-path")).toBe("CompositorOnly")
    expect(classifyCompositorProperty("translate")).toBe("CompositorOnly")
    expect(classifyCompositorProperty("backgroundColor")).toBe("PaintTriggering")
    expect(classifyCompositorProperty("box-shadow")).toBe("PaintTriggering")
    expect(classifyCompositorProperty("width")).toBe("LayoutTriggering")
    expect(classifyCompositorProperty("marginTop")).toBe("LayoutTriggering")
    expect(classifyCompositorProperty("grid-template-columns")).toBe("LayoutTriggering")
  })

  it("detects layout-triggering CSS @keyframes, transition, and universal will-change explosion", async () => {
    const css = `
      * { will-change: transform; }
      @keyframes grow {
        from { width: 10px; opacity: 0; }
        to { width: 200px; opacity: 1; }
      }
      .card { transition: left 200ms ease, all 100ms; }
      .item { transform: translateZ(0); }
    `
    const report = await analyzeCompositorAnimations(css, "styles.css")
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "layout-triggering-animation" && f.property === "width")).toBe(true)
    expect(report.findings.some((f) => f.code === "layout-triggering-animation" && f.property === "left")).toBe(true)
    expect(report.findings.some((f) => f.code === "transition-all")).toBe(true)
    expect(report.findings.some((f) => f.code === "gpu-layer-explosion" && f.severity === "error")).toBe(true)
    expect(report.findings.some((f) => f.code === "gpu-layer-explosion" && f.severity === "warning")).toBe(true)
  })

  it("detects WAAPI animate(), rAF style writes, list GPU explosion, and non-passive listeners", async () => {
    const src = `
      function mount(el: HTMLElement, items: string[]) {
        el.animate([{ left: "0px" }, { left: "100px" }], { duration: 300 })
        requestAnimationFrame(() => {
          el.style.height = "120px"
        })
        const rows = items.map((item) => ({ style: { willChange: "transform" }, item }))
        el.addEventListener("wheel", (e) => { console.warn(e.deltaY) })
        el.addEventListener("touchmove", (e) => { e.preventDefault() })
        window.addEventListener("scroll", () => {}, { passive: true })
        return rows
      }
    `
    const report = await analyzeCompositorAnimations(src, "anim.tsx")
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "layout-triggering-animation" && f.property === "left")).toBe(true)
    expect(report.findings.some((f) => f.code === "layout-triggering-animation" && f.property === "style.height")).toBe(true)
    expect(report.findings.some((f) => f.code === "gpu-layer-explosion" && f.property === "willChange")).toBe(true)
    expect(report.findings.some((f) => f.code === "non-passive-scroll-listener" && f.property === "wheel")).toBe(true)
    expect(report.findings.some((f) => f.code === "scroll-blocking-prevent-default" && f.property === "touchmove")).toBe(true)
    expect(report.findings.some((f) => f.property === "scroll")).toBe(false)
  })

  it("passes compositor-only transform/opacity animation with passive scroll listener", async () => {
    const src = `
      function mount(el: HTMLElement) {
        el.animate([{ transform: "scale(1)", opacity: 0 }, { transform: "scale(1.1)", opacity: 1 }], { duration: 200 })
        requestAnimationFrame(() => {
          el.style.transform = "translateX(10px)"
          el.style.opacity = "0.9"
        })
        window.addEventListener("scroll", () => {}, { passive: true })
      }
    `
    const report = await analyzeCompositorAnimations(src, "smooth.ts")
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
  })

  it("ignores zero-duration CSS color/shadow transitions while flagging layout transitions and @keyframes paint animations", async () => {
    const css = `
      .group { transition: background-color 0ms ease, color 0ms ease, border-color 0ms ease, box-shadow 0ms ease, background 0ms ease; }
    `
    const clean = await analyzeCompositorAnimations(css, "groups.css")
    expect(clean.ok).toBe(true)
    expect(clean.findings.filter((f) => f.code === "paint-triggering-animation")).toHaveLength(0)

    const risky = `
      .panel { transition: width 200ms ease, margin-top 200ms ease; }
      @keyframes blink { from { background-color: #fff; } to { background-color: #000; } }
    `
    const flagged = await analyzeCompositorAnimations(risky, "risky.css")
    expect(flagged.findings.some((f) => f.code === "layout-triggering-animation" && f.property === "width")).toBe(true)
    expect(flagged.findings.some((f) => f.code === "layout-triggering-animation" && f.property === "margin-top")).toBe(true)
    expect(flagged.findings.some((f) => f.code === "paint-triggering-animation" && f.property === "background-color")).toBe(true)
  })
})

describe("deep/jank: Z3 QF_LRA frame-budget solver", () => {
  it("solves exact N* threshold for a reflow + blocker scroll handler (and tighter N* at 120Hz)", async () => {
    const src = `
      window.addEventListener("scroll", () => {
        const items = document.querySelectorAll(".row")
        const raw = localStorage.getItem("prefs")
        JSON.parse(raw || "{}")
        items.forEach((el) => {
          const h = el.offsetHeight
          el.style.width = h + "px"
        })
      })
    `
    const r60 = await analyzeFrameBudget(src, "scroll.ts", { targetFps: 60, maxItems: 500 })
    const r120 = await analyzeFrameBudget(src, "scroll.ts", { targetFps: 120, maxItems: 500 })
    expect(r60.proofLevel).toBe("smt-proved")
    expect(r60.solverStatus).toBe("sat")
    expect(r60.ok).toBe(false)
    expect(r60.thresholdN).toBeDefined()
    expect(r60.projectedAtThresholdMs).toBeGreaterThan(16.67)
    expect(r60.smtQuery).toContain("(set-logic QF_LRA)")
    const f = r60.findings.find((x) => x.code === "frame-budget-exceeded")
    expect(f?.witness).toContain(`at N=${r60.thresholdN} items, projected frame =`)
    expect(r120.thresholdN).toBeDefined()
    expect(r120.thresholdN!).toBeLessThan(r60.thresholdN!)
  })

  it("handles nested O(N^2) loops inside requestAnimationFrame with Z3 QF_LRA", async () => {
    const src = `
      requestAnimationFrame(() => {
        for (const a of list) {
          for (const b of list) {
            JSON.parse("{}")
          }
        }
      })
    `
    const report = await analyzeFrameBudget(src, "quad.ts", { targetFps: 60, maxItems: 200 })
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.ok).toBe(false)
    expect(report.thresholdN).toBeDefined()
    expect(report.thresholdN!).toBeLessThan(20)
    expect(report.findings.some((f) => f.code === "nested-loop-hot-path")).toBe(true)
    expect(report.findings.some((f) => f.code === "sync-blocker-hot-path")).toBe(true)
  })

  it("proves a lightweight rAF handler stays within budget and mints a trusted SMT receipt", async () => {
    const src = `
      requestAnimationFrame(() => {
        el.style.transform = "translateX(4px)"
      })
    `
    const report = await analyzeFrameBudget(src, "fast.ts", { targetFps: 60, maxItems: 100 })
    expect(report.ok).toBe(true)
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.solverStatus).toBe("unsat")
    expect(report.receipts.length).toBeGreaterThanOrEqual(1)
    expect(verifyEngineReceipt(report.receipts[0], "deep/jank/frame-budget-exceeded", ["smt"]).ok).toBe(true)
  })

  it("does not emit sync-blocker-hot-path for one-shot useLayoutEffect measurements or setTimeout debouncing", async () => {
    const src = `
      function Popover() {
        const [shift, setShift] = useState(0)
        useLayoutEffect(() => {
          const r = ref.current?.getBoundingClientRect()
          if (r) setShift(r.left)
        }, [])
        window.addEventListener("resize", () => {
          setTimeout(() => {}, 100)
        })
        return null
      }
    `
    const report = await analyzeFrameBudget(src, "Popover.tsx", { targetFps: 60, maxItems: 100 })
    expect(report.findings.filter((f) => f.code === "sync-blocker-hot-path")).toHaveLength(0)
  })
})

describe("deep/jank: live browser jank oracle", () => {
  const makeMockPage = (snapshot: RawJankSnapshot, url = "http://localhost:3000/app"): BrowserPageLike => ({
    url: () => url,
    evaluate: async <T>(_fn: string | ((...args: never[]) => T | Promise<T>)) => snapshot as T,
  })

  it("passes smooth 60fps telemetry with an oracle-checked receipt", async () => {
    const page = makeMockPage({
      frameDeltasMs: [16.5, 16.7, 16.6, 16.8, 16.4, 16.6],
      longTasks: [],
      longAnimationFrames: [],
      layoutShifts: [
        { startTime: 100, value: 0.02, hadRecentInput: false },
        { startTime: 200, value: 0.5, hadRecentInput: true },
      ],
      events: [{ name: "click", duration: 32 }],
      supportedObservers: ["longtask", "long-animation-frame", "layout-shift", "event"],
      unsupportedObservers: [],
    })
    const report = await auditPageJank(page, { sampleMs: 100, targetFps: 60 })
    expect(report.ok).toBe(true)
    expect(report.proofLevel).toBe("oracle-checked")
    expect(report.frames).toBe(6)
    expect(report.droppedFrames).toBe(0)
    expect(report.cls).toBe(0.02)
    expect(report.worstInpMs).toBe(32)
    expect(verifyEngineReceipt(report.engineReceipt, "screenproof/jank-oracle", ["browser"]).ok).toBe(true)
  })

  it("reports dropped frames, CLS, longtask, LoAF, and high INP", async () => {
    const page = makeMockPage({
      frameDeltasMs: [16.6, 48.0, 52.0, 65.0, 16.7],
      longTasks: [{ startTime: 10, duration: 85 }],
      longAnimationFrames: [{ startTime: 20, duration: 120, blockingDuration: 70, scriptCount: 2 }],
      layoutShifts: [{ startTime: 30, value: 0.25, hadRecentInput: false }],
      events: [{ name: "pointerdown", duration: 280 }],
      supportedObservers: ["longtask", "long-animation-frame", "layout-shift", "event"],
      unsupportedObservers: [],
    })
    const report = await auditPageJank(page, { targetFps: 60, maxCls: 0.1, maxLongTaskMs: 50, maxInpMs: 200 })
    expect(report.ok).toBe(false)
    expect(report.droppedFrames).toBe(3)
    expect(report.findings.some((f) => f.code === "dropped-frames")).toBe(true)
    expect(report.findings.some((f) => f.code === "cls-exceeded")).toBe(true)
    expect(report.findings.some((f) => f.code === "long-task")).toBe(true)
    expect(report.findings.some((f) => f.code === "long-animation-frame")).toBe(true)
    expect(report.findings.some((f) => f.code === "high-inp")).toBe(true)
  })

  it("degrades gracefully when PerformanceObserver entry types are unsupported", async () => {
    const capturedScripts: string[] = []
    const page: BrowserPageLike = {
      url: () => "blood://local",
      evaluate: async <T>(fn: string | ((...args: never[]) => T | Promise<T>)) => {
        if (typeof fn === "string") capturedScripts.push(fn)
        const snap: RawJankSnapshot = {
          frameDeltasMs: [16.6, 16.8],
          longTasks: [],
          longAnimationFrames: [],
          layoutShifts: [],
          events: [],
          supportedObservers: [],
          unsupportedObservers: ["longtask", "long-animation-frame", "layout-shift", "event"],
        }
        return snap as T
      },
    }
    const report = await auditPageJank(page, { sampleMs: 50 })
    expect(report.ok).toBe(true)
    expect(report.unsupportedObservers).toHaveLength(4)
    expect(report.trustBoundary.some((t) => t.surface.includes("Unsupported PerformanceObserver"))).toBe(true)
    // Execute the generated script in a minimal environment with no PerformanceObserver/rAF
    expect(capturedScripts.length).toBe(1)
    const run = new Function(`return (${capturedScripts[0]})`)
    const sandboxResult = (await run()) as RawJankSnapshot
    expect(sandboxResult.unsupportedObservers).toEqual(["longtask", "long-animation-frame", "layout-shift", "event"])
  })
})

describe("deep/jank: verifyJankDeep combined barrel", () => {
  it("combines all three static verifiers cleanly", async () => {
    const bad = `
      window.addEventListener("wheel", () => {
        for (const el of nodes) {
          const h = el.offsetHeight
          el.style.height = h + "px"
        }
      }, { passive: false })
    `
    const badReport = await verifyJankDeep(bad, "bad.ts", { maxItems: 500 })
    expect(badReport.ok).toBe(false)
    expect(badReport.layoutThrash.ok).toBe(false)
    expect(badReport.compositorAnimation.ok).toBe(false)
    expect(badReport.frameBudget.ok).toBe(false)
    expect(badReport.verificationReceipt.passed).toBe(false)

    const good = `
      window.addEventListener("scroll", () => {
        el.style.transform = "translateY(2px)"
      }, { passive: true })
    `
    const goodReport = await verifyJankDeep(good, "good.ts", { maxItems: 200 })
    expect(goodReport.ok).toBe(true)
    expect(goodReport.proofLevel).toBe("smt-proved")
    expect(goodReport.receipts.length).toBeGreaterThanOrEqual(1)
  })

  it("regression: flat pure-JS loop in frame() does not overflow 60Hz budget at N=203", async () => {
    const src = `
      function frame() {
        for (const r of records.values()) if (r.frames) r.causes |= 1
      }
    `
    const rep = await analyzeFrameBudget(src, "canvas.js", { targetFps: 60, maxItems: 1000 })
    expect(rep.findings.filter((f) => f.code === "frame-budget-exceeded")).toHaveLength(0)
  })

  it("emits 0 proved claims when non-DOM code only mentions cue words as strings", async () => {
    const src = `
      const RESOURCE_CALLS = new Set(["setInterval", "requestAnimationFrame", "addEventListener"])
      const note = "style.transform classList transition animation"
      export const has = (name: string) => RESOURCE_CALLS.has(name) && note.length > 0
    `
    const rep = await verifyJankDeep(src, "extract.ts")
    expect(rep.ok).toBe(true)
    expect(rep.layoutThrash.loopsChecked).toBe(0)
    expect(rep.compositorAnimation.animTargetsChecked).toBe(0)
    expect(rep.proved).toHaveLength(0)
  })

  it("emits layout and compositor proved claims only when real targets/loops are checked", async () => {
    const batched = `
      function batchedResize(items: HTMLElement[]) {
        const heights: number[] = []
        for (const el of items) heights.push(el.getBoundingClientRect().height)
        for (let i = 0; i < items.length; i += 1) items[i].style.height = heights[i] + "px"
      }
    `
    const rep = await verifyJankDeep(batched, "batched.ts")
    expect(rep.ok).toBe(true)
    expect(rep.layoutThrash.loopsChecked).toBeGreaterThanOrEqual(2)
    expect(rep.compositorAnimation.animTargetsChecked).toBe(0)
    expect(rep.proved.some((p) => p.property === "no loop-carried forced synchronous layout")).toBe(true)
    expect(rep.proved.some((p) => p.property === "compositor-safe animations, bounded layers, passive scroll listeners")).toBe(false)
  })

  it("regression R3: transform is not DirtyLayout, keyframes dedupe with static-ir-proved, catalog strings and gamepad polling stay clean", async () => {
    expect(classifyLayoutWrite("style", "transform")).toBeUndefined()

    const css = `@keyframes bob { from { bottom: 0px; } to { bottom: 10px; } }`
    const kfRep = await analyzeCompositorAnimations(css, "globals.css")
    const bottomFindings = kfRep.findings.filter((f) => f.code === "layout-triggering-animation" && f.property === "bottom")
    expect(bottomFindings).toHaveLength(1)
    expect(bottomFindings[0]?.level).toBe("static-ir-proved")

    const catalog = `export const rules = [["msg", "Apply \`will-change: transform\` transiently; transition: all 200ms."]]`
    const catRep = await verifyJankDeep(catalog, "catalog-extra-deep-b.ts")
    expect(catRep.compositorAnimation.animTargetsChecked).toBe(0)
    expect(catRep.proved).toHaveLength(0)

    const gamepad = `
      export function startPoll(onPad: (p: unknown) => void) {
        requestAnimationFrame(() => {
          const pads = navigator.getGamepads?.() ?? []
          for (const p of pads) if (p) onPad(p)
        })
      }
    `
    const gpRep = await analyzeFrameBudget(gamepad, "input.ts", { targetFps: 60, maxItems: 500 })
    expect(gpRep.findings.filter((f) => f.code === "frame-budget-exceeded")).toHaveLength(0)

    const probe = `
      export const auditReflow = async (page: any, widths: number[]) => {
        const script = "const r = el.getBoundingClientRect(); const s = getComputedStyle(el); requestAnimationFrame(() => {})"
        const out = []
        for (const width of widths) {
          const metrics = await page.evaluate<{ scrollWidth: number; clientWidth: number }>(script)
          out.push({ width, ok: metrics.scrollWidth <= metrics.clientWidth })
        }
        return out
      }
    `
    const probeRep = await verifyJankDeep(probe, "browser/live-probes.ts")
    expect(probeRep.layoutThrash.loopsChecked).toBe(0)
    expect(probeRep.proved).toHaveLength(0)
  })
})
