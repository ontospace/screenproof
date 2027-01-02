import { describe, expect, test } from "bun:test"
import { join } from "node:path"
import { readProjectStyles } from "../src/extract/css/project-styles"
import { verifyFinancialBmc, verifyResourceTypestate, verifySchemaRefinement, verifySymbolicCss, verifySystemsDeep } from "../src/verify/deep/systems/index"

/** The compiled Tailwind rules for the classes of one component. */
const tailwind = async (source: string): Promise<string> => {
  const files: Readonly<Record<string, string>> = { "app.css": '@import "tailwindcss";', "app.tsx": source }
  const styles = await readProjectStyles({ rootDir: join(import.meta.dir, ".."), readFile: (path) => files[path] }, Object.keys(files))
  return styles.files.map((sheet) => sheet.source).join("\n")
}

describe("deep systems: symbolic CSS", () => {
  test("catches high-z dropdown occluded due to ancestor will-change-transform stacking context", async () => {
    const buggy = `
      export const App = () => (
        <main>
          <div className="will-change-transform relative">
            <div className="dropdown absolute z-50">Menu</div>
          </div>
          <header className="sticky top-0 z-10">Header</header>
        </main>
      )
    `
    const partial = await verifySymbolicCss({ source: buggy, fileName: "app.tsx" })
    expect(partial.findings).toHaveLength(0)
    expect(partial.incomplete.some((item) => item.code === "deep/systems/css-stacking-context-occlusion")).toBe(true)
    const rep = await verifySymbolicCss({
      source: buggy.replace("will-change-transform relative", "shell").replace("dropdown absolute z-50", "dropdown").replace("sticky top-0 z-10", "header"),
      css: `
        .shell { position: absolute; top: 0; left: 0; height: 80px; width: 100px; will-change: transform; }
        .dropdown { position: absolute; top: 0; left: 0; height: 40px; width: 100px; z-index: 50; }
        .header { position: fixed; top: 0; left: 0; height: 48px; width: 100px; z-index: 10; background: white; }
      `,
      fileName: "app.tsx",
    })
    expect(rep.ok).toBe(false)
    const f = rep.findings.find((x) => x.code === "css-stacking-context-occlusion")
    expect(f?.level).toBe("smt-proved")
    expect(f?.witness?.vw).toBeGreaterThanOrEqual(320)
    expect(f?.cegarWitness?.kind).toBe("css-occlusion")
    expect(f?.cegarWitness?.viewport.width).toBe(f?.witness?.vw)
  })

  test("passes dropdown with no trapping stacking-context ancestor", async () => {
    const clean = `
      export const App = () => (
        <main>
          <div className="relative">
            <div className="dropdown absolute z-50">Menu</div>
          </div>
          <header className="sticky top-0 z-10">Header</header>
        </main>
      )
    `
    const rep = await verifySymbolicCss({ source: clean, css: (await tailwind(clean)) + ".dropdown{color:black}", fileName: "app.tsx" })
    expect(rep.incomplete).toEqual([])
    expect(rep.findings.filter((x) => x.code === "css-stacking-context-occlusion")).toHaveLength(0)
  })

  test("respects CSS specificity and catches overflow clipping under scaled text / calc()", async () => {
    const css = `
      .card { overflow: hidden; width: 140px; }
      #cta { min-width: 120px; }
      .cta { min-width: 90px; }
    `
    const buggy = `
      export const Card = () => (
        <div className="card">
          <button id="cta" className="cta">Complete Checkout Now</button>
        </div>
      )
    `
    const rep = await verifySymbolicCss({ source: buggy, css, fileName: "card.tsx" })
    expect(rep.incomplete.some((x) => x.code === "deep/systems/css-overflow-clip")).toBe(true)
    const sized = await verifySymbolicCss({
      source: buggy,
      css: css.replace("overflow: hidden", "overflow-x: hidden").replace("120px", "160px") + ".cta { width: 90px; }",
      fileName: "card.tsx",
    })
    expect(sized.findings.some((x) => x.code === "css-overflow-clip")).toBe(true)

    const calcBuggy = `
      export const Bar = () => (
        <div className="overflow-hidden w-[200px]">
          <button style={{ width: "calc(100% + 2rem)" }}>Save</button>
        </div>
      )
    `
    const calcRep = await verifySymbolicCss({ source: calcBuggy, css: await tailwind(calcBuggy), fileName: "bar.tsx" })
    const clip = calcRep.findings.find((x) => x.code === "css-overflow-clip")
    expect(clip).toBeDefined()
    expect(clip?.cegarWitness?.kind).toBe("css-overflow-clip")

    const clean = `
      export const Bar = () => (
        <div className="overflow-hidden w-[400px]">
          <button style={{ width: "clamp(100px, 50%, 180px)" }}>Save</button>
        </div>
      )
    `
    const cleanRep = await verifySymbolicCss({ source: clean, css: await tailwind(clean), fileName: "bar.tsx" })
    expect(cleanRep.findings.filter((x) => x.code === "css-overflow-clip")).toHaveLength(0)
  })

  test("catches position: fixed modal trapped inside transformed ancestor", async () => {
    const buggy = `
      export const Page = () => (
        <div className="transform translate-y-2">
          <div className="modal fixed top-0">Confirm</div>
        </div>
      )
    `
    const rep = await verifySymbolicCss({ source: buggy, css: await tailwind(buggy), fileName: "page.tsx" })
    const f = rep.findings.find((x) => x.code === "css-fixed-trapped-in-transform")
    expect(f).toBeDefined()
    expect(f?.level).toBe("static-ir-proved")

    const clean = `
      export const Page = () => (
        <div>
          <div className="transform translate-y-2">Content</div>
          <div className="modal fixed top-0">Confirm</div>
        </div>
      )
    `
    const cleanRep = await verifySymbolicCss({ source: clean, css: await tailwind(clean), fileName: "page.tsx" })
    expect(cleanRep.findings.filter((x) => x.code === "css-fixed-trapped-in-transform")).toHaveLength(0)
  })
})

describe("deep systems: resource typestate, transferables & SharedArrayBuffer", () => {
  test("catches early-return and await-throw leaks, passes try/finally", async () => {
    const earlyReturn = `
      export function preview(blob: Blob, ok: boolean) {
        const url = URL.createObjectURL(blob)
        if (!ok) return ""
        URL.revokeObjectURL(url)
        return "done"
      }
    `
    const r1 = await verifyResourceTypestate({ source: earlyReturn, fileName: "preview.ts" })
    expect(r1.findings.some((f) => f.code === "resource-leak-early-return")).toBe(true)

    const throwPath = `
      export async function upload(device: GPUDevice, send: (b: GPUBuffer) => Promise<void>) {
        const buf = device.createBuffer({ size: 64, usage: 1 })
        await send(buf)
        buf.destroy()
      }
    `
    const r2 = await verifyResourceTypestate({ source: throwPath, fileName: "upload.ts" })
    expect(r2.findings.some((f) => f.code === "resource-leak-throw-path")).toBe(true)

    const clean = `
      export async function upload(device: GPUDevice, send: (b: GPUBuffer) => Promise<void>) {
        const buf = device.createBuffer({ size: 64, usage: 1 })
        try {
          await send(buf)
        } finally {
          buf.destroy()
        }
      }
    `
    const r3 = await verifyResourceTypestate({ source: clean, fileName: "upload.ts" })
    expect(r3.ok).toBe(true)
    expect(r3.findings).toHaveLength(0)
  })

  test("catches missing useEffect cleanup and passes proper cleanup", async () => {
    const buggy = `
      export function Watcher({ el }: { el: Element }) {
        useEffect(() => {
          const obs = new ResizeObserver(() => {})
          obs.observe(el)
        }, [el])
      }
    `
    const r1 = await verifyResourceTypestate({ source: buggy, fileName: "watcher.tsx" })
    expect(r1.findings.some((f) => f.code === "resource-leak-use-effect")).toBe(true)

    const clean = `
      export function Watcher({ el }: { el: Element }) {
        useEffect(() => {
          const obs = new ResizeObserver(() => {})
          obs.observe(el)
          return () => {
            obs.disconnect()
          }
        }, [el])
      }
    `
    const r2 = await verifyResourceTypestate({ source: clean, fileName: "watcher.tsx" })
    expect(r2.ok).toBe(true)
  })

  test("catches Transferable use-after-detach for postMessage and structuredClone", async () => {
    const buggyPost = `
      export function send(worker: Worker) {
        const buf = new ArrayBuffer(16)
        worker.postMessage(buf, [buf])
        const view = new Uint8Array(buf)
        return view.byteLength
      }
    `
    const r1 = await verifyResourceTypestate({ source: buggyPost, fileName: "tx.ts" })
    expect(r1.findings.some((f) => f.code === "transferable-use-after-detach")).toBe(true)

    const buggyClone = `
      export function cloneBuf() {
        const buf = new ArrayBuffer(8)
        const copy = structuredClone(buf, { transfer: [buf] })
        return buf.byteLength + copy.byteLength
      }
    `
    const r2 = await verifyResourceTypestate({ source: buggyClone, fileName: "clone.ts" })
    expect(r2.findings.some((f) => f.code === "transferable-use-after-detach")).toBe(true)

    const clean = `
      export function send(worker: Worker) {
        const buf = new ArrayBuffer(16)
        const len = buf.byteLength
        worker.postMessage(buf, [buf])
        return len
      }
    `
    const r3 = await verifyResourceTypestate({ source: clean, fileName: "tx.ts" })
    expect(r3.findings.filter((f) => f.code === "transferable-use-after-detach")).toHaveLength(0)
  })

  test("catches Atomics.wait on main thread without inventing a shared writer", async () => {
    const buggy = `
      export function sync() {
        const sab = new SharedArrayBuffer(4)
        const view = new Int32Array(sab)
        view[0] = 1
        Atomics.wait(view, 0, 0)
      }
    `
    const r1 = await verifyResourceTypestate({ source: buggy, fileName: "main.ts" })
    expect(r1.findings.some((f) => f.code === "sab-wait-on-main-thread")).toBe(true)
    expect(r1.findings.some((f) => f.code === "sab-non-atomic-shared-write")).toBe(false)

    const cleanWorker = `
      export function sync() {
        const sab = new SharedArrayBuffer(4)
        const view = new Int32Array(sab)
        Atomics.store(view, 0, 1)
        Atomics.wait(view, 0, 0)
      }
    `
    const r2 = await verifyResourceTypestate({ source: cleanWorker, fileName: "compute.worker.ts" })
    expect(r2.ok).toBe(true)
  })

  test("regression R3: ignores glTF Document.createBuffer, escaped objectURL Map cache, and timeout MutationObserver disconnect", async () => {
    const gltfSrc = `
      import { Document } from "@gltf-transform/core"
      export function buildFixture() {
        const fixture = new Document()
        const buffer = fixture.createBuffer()
        return buffer
      }
    `
    const r1 = await verifyResourceTypestate({ source: gltfSrc, fileName: "fixture.ts" })
    expect(r1.findings).toHaveLength(0)

    const objUrlSrc = `
      const objectUrls = new Map<string, string>()
      export function cacheBlob(url: string, blob: Blob) {
        const obj = URL.createObjectURL(blob)
        objectUrls.set(url, obj)
        return obj
      }
    `
    const r2 = await verifyResourceTypestate({ source: objUrlSrc, fileName: "workstation.ts" })
    expect(r2.findings).toHaveLength(0)

    const obsSrc = `
      export function waitReveal(el: Element) {
        return new Promise<void>((resolve) => {
          const obs = new MutationObserver(() => {
            obs.disconnect()
            resolve()
          })
          const timer = setTimeout(() => obs.disconnect(), 1000)
          void timer
          obs.observe(el, { childList: true })
        })
      }
    `
    const r3 = await verifyResourceTypestate({ source: obsSrc, fileName: "reveal.ts" })
    expect(r3.findings).toHaveLength(0)
  })
})

describe("deep systems: financial BMC, idempotency, CRDT & undo", () => {
  test("catches negative stacked-coupon total and proves clamped version safe", async () => {
    const buggy = `
      export function calculateTotal(subtotal: number, pct: number, fixed: number) {
        return subtotal * (1 - pct) - fixed
      }
    `
    const r1 = await verifyFinancialBmc({ source: buggy, fileName: "price.ts" })
    expect(r1.proofLevel).toBe("smt-proved")
    expect(r1.findings.some((f) => f.code === "financial-negative-total")).toBe(true)

    const clean = `
      export function calculateTotal(subtotal: number, pct: number, fixed: number) {
        return Math.max(0, subtotal * (1 - pct) - fixed)
      }
    `
    const r2 = await verifyFinancialBmc({ source: clean, fileName: "price.ts" })
    expect(r2.findings.filter((f) => f.code === "financial-negative-total")).toHaveLength(0)
  })

  test("catches display-vs-payload TOCTOU and raw float money arithmetic", async () => {
    const buggy = `
      export function Checkout({ subtotal, coupon }: { subtotal: number; coupon: number }) {
        const rawTotal = subtotal - coupon
        const displayed = Math.max(0, rawTotal)
        const taxAmount = subtotal * 0.08
        const onPay = async () => {
          await fetch("/api/checkout", { method: "POST", body: JSON.stringify({ total: rawTotal, taxAmount }) })
        }
        return <button onClick={onPay}>{displayed}</button>
      }
    `
    const rep = await verifyFinancialBmc({ source: buggy, fileName: "checkout.tsx" })
    expect(rep.findings.some((f) => f.code === "financial-display-payload-toctou")).toBe(true)
    expect(rep.findings.some((f) => f.code === "financial-float-arithmetic")).toBe(true)
  })

  test("catches fresh idempotency key inside submit handler and passes hoisted key", async () => {
    const buggy = `
      export async function handleSubmit(amount: number) {
        const idempotencyKey = crypto.randomUUID()
        await fetch("/api/pay", { method: "POST", headers: { "Idempotency-Key": idempotencyKey }, body: JSON.stringify({ amount }) })
      }
    `
    const r1 = await verifyFinancialBmc({ source: buggy, fileName: "pay.ts" })
    expect(r1.findings.some((f) => f.code === "checkout-non-stable-idempotency-key")).toBe(true)

    const clean = `
      export async function handleSubmit(amount: number, idempotencyKey: string) {
        await fetch("/api/pay", { method: "POST", headers: { "Idempotency-Key": idempotencyKey }, body: JSON.stringify({ amount }) })
      }
    `
    const r2 = await verifyFinancialBmc({ source: clean, fileName: "pay.ts" })
    expect(r2.findings.filter((f) => f.code === "checkout-non-stable-idempotency-key")).toHaveLength(0)
  })

  test("catches non-commutative CRDT merge and lossy clamping undo reducer", async () => {
    const buggy = `
      export function merge(a: { ts: number; val: string }, b: { ts: number; val: string }) {
        return a.ts >= b.ts ? a : b
      }
      export function doAction(s: number, a: number) {
        return Math.max(0, Math.min(100, s + a))
      }
      export function undo(s: number, a: number) {
        return s - a
      }
    `
    const r1 = await verifyFinancialBmc({ source: buggy, fileName: "algebra.ts" })
    expect(r1.findings.some((f) => f.code === "crdt-merge-non-commutative")).toBe(true)
    expect(r1.findings.some((f) => f.code === "reducer-lossy-undo")).toBe(true)

    const clean = `
      export function merge(a: { ts: number; id: string; val: string }, b: { ts: number; id: string; val: string }) {
        if (a.ts === b.ts) return a.id > b.id ? a : b
        return a.ts > b.ts ? a : b
      }
      export function doAction(s: number, a: number) {
        return s + a
      }
      export function undo(s: number, a: number) {
        return s - a
      }
    `
    const r2 = await verifyFinancialBmc({ source: clean, fileName: "algebra.ts" })
    expect(r2.findings.some((f) => f.code === "crdt-merge-non-commutative")).toBe(true)
    expect(r2.findings.some((f) => f.code === "reducer-lossy-undo")).toBe(true)
    const exact = clean
      .replaceAll("ts: number", "ts: bigint")
      .replace("a.id > b.id", "a.id > b.id || (a.id === b.id && a.val > b.val)")
      .replaceAll("s: number, a: number", "s: bigint, a: bigint")
    const rExact = await verifyFinancialBmc({ source: exact, fileName: "algebra.ts" })
    expect(rExact.findings).toHaveLength(0)
    expect(rExact.incomplete).toHaveLength(0)
  })

  test("lowers real 2-arg CRDT merge AST to Z3 for commutativity proofs and counterexamples", async () => {
    const rBad = await verifyFinancialBmc({
      source: `
        export function mergeLww(a: { ts: number; val: number }, b: { ts: number; val: number }) {
          return a.ts >= b.ts ? a : b
        }
        export function mergeSub(a: number, b: number) {
          return a - b
        }
      `,
      fileName: "crdt-bad.ts",
    })
    expect(rBad.proofLevel).toBe("smt-proved")
    const hits = rBad.findings.filter((f) => f.code === "crdt-merge-non-commutative")
    expect(hits).toHaveLength(2)
    expect(hits[0]?.counterexample).toBeDefined()
    expect(hits[1]?.counterexample).toBeDefined()

    const rOk = await verifyFinancialBmc({
      source: `
        export function mergeCounter(a: number, b: number) {
          return Math.max(a, b)
        }
      `,
      fileName: "crdt-ok.ts",
    })
    expect(rOk.ok).toBe(true)
    expect(rOk.proofLevel).toBe("smt-proved")
    expect(rOk.receipts.length).toBeGreaterThanOrEqual(1)
  })
})

describe("deep systems: schema refinement & round-trip", () => {
  test("catches client unsoundness, false email rejection, null->empty round-trip loss, dropped field, and unhandled 409", async () => {
    const buggy = `
      const UserSchema = z.object({
        email: z.string().email(),
        nickname: z.string().min(1).nullable(),
        age: z.number().min(18).max(120),
        role: z.enum(["admin", "member", "viewer"]),
        orgId: z.string(),
      })

      export function EditForm({ record }: { record: { nickname: string | null } }) {
        const [nickname, setNickname] = useState(record.nickname ?? "")
        const [isSubmitting, setIsSubmitting] = useState(false)
        const onSubmit = async () => {
          setIsSubmitting(true)
          const res = await fetch("/api/user", { method: "POST" })
          if (res.status === 400) {
            setIsSubmitting(false)
          }
          const payload = { email, nickname, age, role }
          return payload
        }
        return (
          <form onSubmit={onSubmit}>
            <input name="email" pattern="^[a-z]+@[a-z]+\\.[a-z]+$" />
            <input name="age" type="number" min={0} max={120} />
            <select name="role">
              <option value="admin">Admin</option>
              <option value="member">Member</option>
            </select>
          </form>
        )
      }
    `
    const rep = await verifySchemaRefinement({ source: buggy, fileName: "edit.tsx" })
    expect(rep.ok).toBe(false)
    expect(rep.findings.some((f) => f.code === "schema-client-unsound" && f.field === "age")).toBe(true)
    expect(rep.findings.some((f) => f.code === "schema-false-rejection" && f.field === "email" && f.counterexample?.startsWith("email="))).toBe(true)
    expect(rep.findings.some((f) => f.code === "schema-roundtrip-loss" && f.field === "nickname")).toBe(true)
    expect(rep.findings.some((f) => f.code === "schema-roundtrip-loss" && f.field === "orgId")).toBe(true)
    expect(rep.findings.some((f) => f.code === "schema-roundtrip-loss" && f.field === "role")).toBe(true)
    expect(rep.findings.some((f) => f.code === "schema-unhandled-error-status")).toBe(true)
  })

  test("passes sound schema-aligned form with lossless null round-trip and finally reset", async () => {
    const clean = `
      const UserSchema = z.object({
        nickname: z.string().min(1).nullable(),
        age: z.number().min(18).max(120),
        role: z.enum(["admin", "member"]),
      })

      export function EditForm({ record }: { record: { nickname: string | null } }) {
        const [nickname, setNickname] = useState(record.nickname ?? "")
        const [isSubmitting, setIsSubmitting] = useState(false)
        const onSubmit = async () => {
          setIsSubmitting(true)
          try {
            const payload = { nickname: nickname === "" ? null : nickname, age: 25, role: "member" }
            await fetch("/api/user", { method: "POST", body: JSON.stringify(payload) })
          } finally {
            setIsSubmitting(false)
          }
        }
        return (
          <form onSubmit={onSubmit}>
            <input name="age" type="number" min={18} max={120} step="any" />
            <select name="role">
              <option value="admin">Admin</option>
              <option value="member">Member</option>
            </select>
          </form>
        )
      }
    `
    const rep = await verifySchemaRefinement({ source: clean, fileName: "edit.tsx" })
    expect(rep.ok).toBe(true)
    expect(rep.findings).toHaveLength(0)
  })

  test("verifySystemsDeep runs all four verifiers and aggregates proved claims", async () => {
    const clean = `
      export const Safe = () => (
        <div className="w-[400px] overflow-hidden">
          <button>Submit</button>
        </div>
      )
    `
    const rep = await verifySystemsDeep({ source: clean, fileName: "safe.tsx" })
    expect(rep.ok).toBe(true)
    expect(rep.findings).toHaveLength(0)
    expect(rep.proved).toEqual([])
    expect(rep.trustBoundary.length).toBeGreaterThanOrEqual(4)
  })

  test("schema-refinement skips non-UI backend scripts with z.object and fetch", async () => {
    const script = `
      import { z } from "zod"
      const PlaceSchema = z.object({ place_id: z.string(), formatted_address: z.string() })
      export async function fetchPlace(url: string) {
        const res = await fetch(url, { method: "POST", body: JSON.stringify({ q: "coffee" }) })
        return PlaceSchema.parse(await res.json())
      }
    `
    const rep = await verifySchemaRefinement({ source: script, fileName: "scripts/placement.ts" })
    expect(rep.ok).toBe(true)
    expect(rep.findings).toHaveLength(0)
  })
})
