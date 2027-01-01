import { describe, expect, it } from "bun:test"
import { analyzeFrameBudget, verifyJankDeep } from "../src/verify/deep/jank"

describe("deep jank source semantics", () => {
  it("replays the loop-carried layout read and distinguishes break from continue", async () => {
    const check = async (exit: string) =>
      verifyJankDeep(
        `
      function setup(rows: HTMLElement[]) {
        for (const node of rows) {
          const box = node["offsetHeight"]
          const css = node.style
          css["width"] = box + "px"
          ${exit}
        }
      }`,
        "layout-depth.ts"
      )
    const bad = await check("continue")
    const good = await check("break")
    const hit = bad.layoutThrash.findings.find((f) => f.code === "forced-reflow-loop-cycle")
    expect(hit?.level).toBe("bounded-model-checked")
    expect(hit?.file).toBe("layout-depth.ts")
    expect(hit?.cycleWitness).toContain("back-edge 0 -> 1")
    expect(good.findings).toHaveLength(0)
    expect(good.proved.find((claim) => claim.property === "no loop-carried forced synchronous layout")?.level).toBe("bounded-model-checked")
    const domOps: string[] = []
    const style = {
      set width(value: string) {
        domOps.push(`write ${value}`)
      },
    }
    const node = {
      style,
      get offsetHeight() {
        domOps.push("read")
        return 4
      },
    }
    for (const row of [node, node]) {
      const box = row["offsetHeight"]
      row.style["width"] = box + "px"
      continue
    }
    expect(domOps).toEqual(["read", "write 4px", "read", "write 4px"])
  })

  it("keeps only reachable style flushes and follows exceptions and aliases in a frame", async () => {
    const style = async (preventing: string) =>
      verifyJankDeep(
        `
      function update(rows: HTMLElement[]) {
        for (const row of rows) {
          row.classList.add("selected")
          ${preventing}
          const read = getComputedStyle
          void read(row).color
        }
      }`,
        "style-depth.ts"
      )
    const bad = await style("")
    expect(bad.layoutThrash.findings.find((f) => f.code === "forced-style-recalc-loop")?.cycleWitness).toContain("classList.add")
    expect((await style("return")).findings).toHaveLength(0)
    const frame = async (enabled: string) =>
      verifyJankDeep(
        `
      function mount(node: HTMLElement) {
        const request = window.requestAnimationFrame
        request(() => {
          const style = node.style
          try { if (${enabled}) style.width = "4px"; else return }
          finally { void node.offsetWidth }
        })
      }`,
        "frame-layout.ts",
        { maxItems: 2 }
      )
    const hot = await frame("true")
    expect(hot.layoutThrash.findings.find((f) => f.code === "forced-reflow-hot-path")?.cycleWitness).toContain("style.width")
    expect((await frame("false")).findings).toHaveLength(0)
  })

  it("uses event identity, capture, passive defaults, registration and cleanup order", async () => {
    const source = (cleanup: string, cancel: string) => `
      function setup(target: HTMLElement) {
        const options = { capture: true, passive: false }
        const eventName = "wheel"
        const listener = (input: Event) => { const renamed = input; ${cancel} }
        target.addEventListener(eventName, listener, options)
        ${cleanup}
      }`
    const bad = await verifyJankDeep(source("", "renamed.preventDefault()"), "scroll-depth.ts", { maxItems: 1 })
    const hit = bad.compositorAnimation.findings.find((f) => f.code === "scroll-blocking-prevent-default")
    expect(hit?.level).toBe("bounded-model-checked")
    expect(hit?.witness).toContain("passive=false, capture=true")
    const after = await verifyJankDeep(source("", "if (false) renamed.preventDefault()"), "scroll-depth.ts", { maxItems: 1 })
    expect(after.compositorAnimation.findings.find((f) => f.code === "non-passive-scroll-listener")?.witness).toContain("waits for listener completion")
    expect(after.findings.some((f) => f.code === "scroll-blocking-prevent-default")).toBe(false)
    const safe = await verifyJankDeep(source("target.removeEventListener(eventName, listener, true)", "renamed.preventDefault()"), "scroll-depth.ts", { maxItems: 1 })
    expect(safe.findings).toHaveLength(0)
    const wrongCapture = await verifyJankDeep(source("target.removeEventListener(eventName, listener, false)", "renamed.preventDefault()"), "scroll-depth.ts", { maxItems: 1 })
    expect(wrongCapture.findings.some((f) => f.code === "scroll-blocking-prevent-default")).toBe(true)
    const passive = await verifyJankDeep('window.addEventListener("wheel", event => event.preventDefault())', "root-scroll.ts", { maxItems: 1 })
    expect(passive.findings).toHaveLength(0)
  })

  it("does not treat an awaited preventDefault or an aborted listener as synchronous cancellation", async () => {
    const sample = async (abort: string) =>
      verifyJankDeep(
        `
      function setup(element: HTMLElement) {
        const controller = new AbortController()
        const callback = async (event: Event) => { await 0; event.preventDefault() }
        element.addEventListener("touchmove", callback, { signal: controller.signal })
        ${abort}
      }`,
        "listener-depth.ts",
        { maxItems: 1 }
      )
    const active = await sample("")
    expect(active.compositorAnimation.findings.find((f) => f.code === "non-passive-scroll-listener")?.level).toBe("bounded-model-checked")
    expect(active.findings.some((f) => f.code === "scroll-blocking-prevent-default")).toBe(false)
    expect((await sample("controller.abort()")).findings).toHaveLength(0)
  })

  it("keeps CSS declaration order and only queries layout, paint and all for positive-duration changes", async () => {
    const css = (override: string) => `
      /* ignored { transition: all 1s } */
      .tile { transition: 120ms ease all; transition-property: width, color, all; ${override} }
    `
    const bad = await verifyJankDeep(css(""), "transition-depth.css")
    expect(bad.findings.map((f) => f.code).sort()).toEqual(["layout-triggering-animation", "paint-triggering-animation", "transition-all"])
    const safe = await verifyJankDeep(css("transition-duration: 0s"), "transition-depth.css")
    expect(safe.findings).toHaveLength(0)
    const aliases = await verifyJankDeep(
      `
      function start(element: HTMLElement) {
        const stages = { width: ["2px", "8px"], backgroundColor: ["red", "blue"] }
        const options = { duration: 22 }
        element["animate"](stages, options)
      }`,
      "waapi-depth.ts",
      { maxItems: 1 }
    )
    expect(aliases.compositorAnimation.findings.find((f) => f.code === "layout-triggering-animation")?.witness).toBe("2px -> 8px over 22ms")
    expect(aliases.compositorAnimation.findings.find((f) => f.code === "paint-triggering-animation")?.level).toBe("bounded-model-checked")
    const noChange = await verifyJankDeep(
      `
      function start(element: HTMLElement) {
        const stages = { width: ["2px", "2px"], backgroundColor: ["red", "red"] }
        element["animate"](stages, 25)
      }`,
      "waapi-depth.ts",
      { maxItems: 1 }
    )
    expect(noChange.findings).toHaveLength(0)
  })

  it("has a solver witness only above the live layer budget and honors removal", async () => {
    const options = { layerSizePx: { width: 512, height: 512 }, layerBudgetMb: 2, maxItems: 3 }
    const bad = await verifyJankDeep(".thing { will-change: transform }", "layers-depth.css", options)
    expect(bad.compositorAnimation.findings.find((f) => f.code === "gpu-layer-explosion")?.witness).toContain("3 simultaneous 512×512 RGBA layers")
    expect(bad.compositorAnimation.smtQuery).toContain("(assert (= bytes (* layers 1048576)))")
    const good = await verifyJankDeep(".thing { will-change: transform }", "layers-depth.css", { ...options, maxItems: 2 })
    expect(good.findings).toHaveLength(0)
    expect(good.receipts.some((receipt) => receipt.ruleId === "screenproof/compositor-layer-budget" && receipt.status === "unsat")).toBe(true)
    const cleared = await verifyJankDeep(
      `
      function setup(rows: HTMLElement[]) {
        for (const row of rows) {
          row.style.willChange = "transform"
          row.style.removeProperty("will-change")
        }
      }`,
      "layer-cleanup.ts",
      options
    )
    expect(cleared.findings.some((f) => f.code === "gpu-layer-explosion")).toBe(false)
  })

  it("solves frame costs at an exact integer threshold without rounding and tracks reachable blockers and nested loops", async () => {
    const make = (branch: string) => `
      function install(rows: HTMLElement[]) {
        const schedule = requestAnimationFrame
        const parse = JSON.parse
        schedule(() => {
          for (const row of rows) for (const other of rows) {
            if (${branch}) parse("{}")
          }
        })
      }`
    const options = {
      maxItems: 5,
      budgetMs: 0.0004,
      costModel: { baseScriptMs: 0, loopIterationMs: 0, nestedLoopIterationMs: 0, jsonParseMs: 0.00005 },
    }
    const bad = await verifyJankDeep(make("true"), "cost-depth.ts", options)
    const hit = bad.frameBudget.findings.find((f) => f.code === "frame-budget-exceeded")
    expect(hit?.level).toBe("smt-proved")
    expect(hit?.thresholdN).toBe(3)
    expect(hit?.projectedFrameMs).toBe(0.00045)
    expect(bad.frameBudget.findings.find((f) => f.code === "nested-loop-hot-path")?.witness).toContain("loop stack")
    expect(bad.frameBudget.findings.find((f) => f.code === "sync-blocker-hot-path")?.witness).toContain("JSON.parse")
    const good = await verifyJankDeep(make("false"), "cost-depth.ts", options)
    expect(good.findings.map((f) => f.code)).toEqual(["nested-loop-hot-path"])
    expect(good.frameBudget.solverStatus).toBe("unsat")
    expect(good.proved.find((claim) => claim.property.startsWith("T_frame"))?.level).toBe("smt-proved")
  })

  it("composes callbacks in one frame and honors cancellation before dispatch", async () => {
    const source = (cleanup: string) => `
      requestAnimationFrame(() => JSON.parse("{}"))
      const handle = requestAnimationFrame(() => JSON.parse("{}"))
      ${cleanup}
    `
    const options = { budgetMs: 3, maxItems: 1, costModel: { jsonParseMs: 2 } }
    const batch = await verifyJankDeep(source(""), "frame-batch.ts", options)
    const finding = batch.frameBudget.findings.find((f) => f.code === "frame-budget-exceeded")
    expect(finding?.hotspot).toBe("requestAnimationFrame batch")
    expect(finding?.projectedFrameMs).toBe(5)
    const cancelled = await verifyJankDeep(source("cancelAnimationFrame(handle)"), "frame-batch.ts", options)
    expect(cancelled.findings.some((f) => f.code === "frame-budget-exceeded")).toBe(false)
    expect(cancelled.frameBudget.solverStatus).toBe("unsat")
  })

  it("prunes infeasible fractional guards without assuming that numbers are integers", async () => {
    const check = async (rhs: string) =>
      verifyJankDeep(
        `
      function setup(input: number, target: HTMLElement) {
        const threshold = 0.5
        requestAnimationFrame(() => {
          if (input > threshold) target.style.width = "12px"
          if (input ${rhs}) void target.offsetWidth
        })
      }`,
        "float-guard.ts",
        { maxItems: 1 }
      )
    const safe = await check("<= 0.5")
    expect(safe.findings.some((f) => f.code === "forced-reflow-hot-path")).toBe(false)
    expect(safe.incomplete).toHaveLength(0)
    const bad = await check("< 0.6")
    expect(bad.layoutThrash.findings.find((f) => f.code === "forced-reflow-hot-path")?.cycleWitness).toContain("> 0.5")
  })

  it("checks the primary module with only reachable peer calls and leaves ordinary code outside the model", async () => {
    const peer = { fileName: "peer.ts", source: 'export function unrelated() { requestAnimationFrame(() => JSON.parse("{}")) }; export function usable() { return 2 }' }
    const report = await verifyJankDeep('import { usable } from "./peer"; export const answer = usable()', "main.ts", { peerModules: [peer], maxItems: 2 })
    expect(report.findings).toHaveLength(0)
    expect(report.incomplete).toHaveLength(0)
    const data = await verifyJankDeep("export const compare = (rows: number[]) => rows.sort((a, b) => a - b)", "ordinary.ts")
    expect(data.incomplete).toHaveLength(0)
    expect(data.proved).toHaveLength(0)
  })

  it("commits host refs before reaching a React effect", async () => {
    const model = (attribute: string) => `
      import { useEffect, useRef as createRef } from "react"
      export function App() {
        const ref = createRef<HTMLDivElement | null>(null)
        useEffect(() => {
          const element = ref.current
          if (element) element.animate({ left: ["0px", "4px"] }, 22)
        }, [])
        return <div ${attribute} />
      }`
    const committed = await verifyJankDeep(model("ref={ref}"), "ref-commit.tsx", { maxItems: 2 })
    expect(committed.compositorAnimation.findings.find((f) => f.code === "layout-triggering-animation")?.witness).toBe("0px -> 4px over 22ms")
    expect(committed.incomplete).toHaveLength(0)
    const unmounted = await verifyJankDeep(model(""), "ref-commit.tsx", { maxItems: 2 })
    expect(unmounted.compositorAnimation.findings).toHaveLength(0)
    expect(unmounted.incomplete).toHaveLength(0)
  })

  it("keeps a missing engine or opaque callback inconclusive despite a safe sibling", async () => {
    const program = "requestAnimationFrame(() => {}); requestAnimationFrame(externalCallback)"
    const opaque = await verifyJankDeep(program, "missing-depth.ts", { maxItems: 1 })
    expect(opaque.incomplete.some((gap) => gap.code === "deep/jank/frame-budget-exceeded" && gap.message.includes("cannot be resolved"))).toBe(true)
    expect(opaque.proved.some((claim) => claim.property.startsWith("T_frame"))).toBe(false)
    const absent = await analyzeFrameBudget("requestAnimationFrame(() => {})", "missing-depth.ts", { maxItems: 1, z3Path: "/nonexistent/z3" })
    expect(absent.incomplete).toBeDefined()
    expect(absent.receipts).toHaveLength(0)
    expect(absent.proofLevel).toBe("property-checked")
  })
})
