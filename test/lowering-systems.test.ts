import { describe, expect, test } from "bun:test"
import { createVcCache } from "../src/verify/cache"
import { verifyResourceTypestate } from "../src/verify/deep/systems/resource-typestate"
import { verifySchemaRefinement } from "../src/verify/deep/systems/schema-refinement"

const RAW_GIBBERISH_RE = /\b(?:DafnyDt!|poly!|\$Heap|\$Is_|!val!|_module\.|v_\d+__\d+)\b/

describe("L1 lowering: resource-typestate Bayleaf Dafny CFG + SAB interleaving", () => {
  test("proves safe multi-branch try/finally resource handling as smt-proved with receipt", async () => {
    const safe = `
      export async function load(device: GPUDevice, flag: boolean, send: (b: GPUBuffer) => Promise<void>) {
        const buf = device.createBuffer({ size: 64, usage: 1 })
        try {
          if (flag) {
            await send(buf)
          } else {
            return "skip"
          }
          return "ok"
        } finally {
          buf.destroy()
        }
      }
    `
    const rep = await verifyResourceTypestate({ source: safe, fileName: "safe-multi.ts" })
    expect(rep.ok).toBe(true)
    expect(rep.proofLevel).toBe("smt-proved")
    expect(rep.findings).toHaveLength(0)
    expect(rep.receipts.length).toBeGreaterThanOrEqual(1)
    expect(rep.receipts[0]?.engine).toBe("bayleaf")
    expect(rep.receipts[0]?.status).toBe("verified")
  })

  test("refutes multi-branch resource leak with readable English counterexample (no raw solver syntax)", async () => {
    const buggy = `
      export function preview(blob: Blob, a: boolean, b: boolean, log: (u: string) => void) {
        const url = URL.createObjectURL(blob)
        if (a) {
          if (b) {
            return "early"
          }
          log(url)
        }
        URL.revokeObjectURL(url)
        return "done"
      }
    `
    const rep = await verifyResourceTypestate({ source: buggy, fileName: "multi-leak.ts" })
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("smt-proved")
    const early = rep.findings.find((f) => f.code === "resource-leak-early-return")
    expect(early).toBeDefined()
    expect(early?.counterexample).toContain("early return")
    expect(early?.counterexample).not.toMatch(RAW_GIBBERISH_RE)
  })

  test("handles throw-path leak and clean transfer via smt-proved solver", async () => {
    const throwLeak = `
      export async function fetchStream(stream: ReadableStream<Uint8Array>, send: (r: ReadableStreamDefaultReader<Uint8Array>) => Promise<void>) {
        const reader = stream.getReader()
        await send(reader)
        reader.releaseLock()
      }
    `
    const rLeak = await verifyResourceTypestate({ source: throwLeak, fileName: "stream.ts" })
    expect(rLeak.proofLevel).toBe("smt-proved")
    const f = rLeak.findings.find((x) => x.code === "resource-leak-throw-path")
    expect(f).toBeDefined()
    expect(f?.counterexample).toContain("exception")
    expect(f?.counterexample).not.toMatch(RAW_GIBBERISH_RE)

    const safeTx = `
      export function send(worker: Worker) {
        const buf = new ArrayBuffer(16)
        const size = buf.byteLength
        worker.postMessage(buf, [buf])
        return size
      }
    `
    const rSafe = await verifyResourceTypestate({ source: safeTx, fileName: "tx-safe.ts" })
    expect(rSafe.ok).toBe(true)
    expect(rSafe.proofLevel).toBe("smt-proved")
    expect(rSafe.receipts.length).toBeGreaterThanOrEqual(1)
  })

  test("checks 2-thread SharedArrayBuffer race interleaving (buggy non-atomic vs safe atomic worker)", async () => {
    const buggy = `
      export function raceWorker() {
        const sab = new SharedArrayBuffer(4)
        const view = new Int32Array(sab)
        view[0] = 42
        Atomics.notify(view, 0, 1)
      }
    `
    const rBad = await verifyResourceTypestate({ source: buggy, fileName: "race.worker.ts" })
    expect(rBad.ok).toBe(false)
    expect(rBad.proofLevel).toBe("smt-proved")
    const f = rBad.findings.find((x) => x.code === "sab-non-atomic-shared-write")
    expect(f).toBeDefined()
    expect(f?.counterexample).toContain("2-thread interleaving")
    expect(f?.counterexample).toContain("non-atomic write")
    expect(f?.counterexample).not.toMatch(RAW_GIBBERISH_RE)

    const safe = `
      export function atomicWorker() {
        const sab = new SharedArrayBuffer(4)
        const view = new Int32Array(sab)
        Atomics.store(view, 0, 42)
        Atomics.notify(view, 0, 1)
      }
    `
    const rOk = await verifyResourceTypestate({ source: safe, fileName: "atomic.worker.ts" })
    expect(rOk.ok).toBe(true)
    expect(rOk.proofLevel).toBe("smt-proved")
    expect(rOk.findings).toHaveLength(0)
    expect(rOk.receipts.length).toBeGreaterThanOrEqual(1)
  })

  test("falls back to static-ir-proved when resource CFG exceeds branch budget", async () => {
    const branches = Array.from({ length: 12 }, (_, i) => `if (c${i}) { return "${i}" }`).join("\n        ")
    const src = `
      export function huge(blob: Blob, ${Array.from({ length: 12 }, (_, i) => `c${i}: boolean`).join(", ")}) {
        const url = URL.createObjectURL(blob)
        ${branches}
        URL.revokeObjectURL(url)
        return "ok"
      }
    `
    const rep = await verifyResourceTypestate({ source: src, fileName: "huge.ts" })
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("static-ir-proved")
    expect(rep.findings.some((f) => f.code === "resource-leak-early-return")).toBe(true)
  })
})

describe("L1 lowering: schema-refinement Z3 QF_LIRA / QF_S (Zod, TypeBox, Valibot, unions)", () => {
  test("Zod numeric, string minLength, email, and union mismatches synthesize concrete Z3 counterexamples", async () => {
    const buggy = `
      const FormSchema = z.object({
        age: z.number().int().min(0).max(120),
        name: z.string().min(3).max(20),
        email: z.string().email(),
        tier: z.union([z.literal("free"), z.literal("pro"), z.literal("enterprise")]),
      })
      export function SignupForm() {
        return (
          <form>
            <input name="age" type="number" max={120} />
            <input name="name" minLength={1} maxLength={20} />
            <input name="email" />
            <select name="tier">
              <option value="free">Free</option>
              <option value="pro">Pro</option>
              <option value="legacy">Legacy</option>
            </select>
          </form>
        )
      }
    `
    const cache = createVcCache()
    const rep = await verifySchemaRefinement({ source: buggy, fileName: "signup.tsx", cache })
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("smt-proved")

    const age = rep.findings.find((f) => f.field === "age" && f.code === "schema-client-unsound")
    expect(age?.counterexample).toBe("age=-1")

    const name = rep.findings.find((f) => f.field === "name" && f.code === "schema-client-unsound")
    expect(name?.counterexample).toBeDefined()
    const nameMatch = /^name="([^"]*)"$/.exec(name?.counterexample ?? "")
    expect(nameMatch).not.toBeNull()
    expect(nameMatch![1]!.length).toBeLessThan(3)

    const email = rep.findings.find((f) => f.field === "email" && f.code === "schema-client-unsound")
    expect(email?.counterexample).toBe('email=""')

    expect(rep.findings.some((f) => f.field === "tier" && f.code === "schema-roundtrip-loss" && f.counterexample === "enterprise")).toBe(true)
    expect(rep.findings.some((f) => f.field === "tier" && f.code === "schema-client-unsound" && f.counterexample === 'tier="legacy"')).toBe(true)

    const cachedRep = await verifySchemaRefinement({ source: buggy, fileName: "signup.tsx", cache })
    expect(cachedRep.proofLevel).toBe("smt-proved")
    expect(cachedRep.findings).toHaveLength(rep.findings.length)
  })

  test("TypeBox numeric/string/union constraints lower to Z3 QF_LIRA/QF_S and prove safe forms", async () => {
    const buggy = `
      const OrderSchema = Type.Object({
        qty: Type.Integer({ minimum: 1, maximum: 99 }),
        code: Type.String({ minLength: 4, maxLength: 8 }),
        contact: Type.String({ format: "email" }),
        status: Type.Union([Type.Literal("draft"), Type.Literal("sent")]),
      })
      export function OrderForm() {
        return (
          <form>
            <input name="qty" type="number" min={0} max={99} />
            <input name="code" minLength={2} maxLength={8} />
            <input name="contact" />
            <select name="status">
              <option value="draft">Draft</option>
            </select>
          </form>
        )
      }
    `
    const rBad = await verifySchemaRefinement({ source: buggy, fileName: "order.tsx" })
    expect(rBad.ok).toBe(false)
    expect(rBad.proofLevel).toBe("smt-proved")
    expect(rBad.findings.some((f) => f.field === "qty" && f.code === "schema-client-unsound")).toBe(true)
    expect(rBad.findings.some((f) => f.field === "code" && f.code === "schema-client-unsound")).toBe(true)
    expect(rBad.findings.some((f) => f.field === "contact" && f.code === "schema-client-unsound")).toBe(true)
    expect(rBad.findings.some((f) => f.field === "status" && f.code === "schema-roundtrip-loss" && f.counterexample === "sent")).toBe(true)

    const safe = `
      const OrderSchema = Type.Object({
        qty: Type.Integer({ minimum: 1, maximum: 99 }),
        code: Type.String({ minLength: 4, maxLength: 8 }),
        contact: Type.String({ format: "email" }),
        status: Type.Union([Type.Literal("draft"), Type.Literal("sent")]),
      })
      export function OrderForm() {
        return (
          <form>
            <input name="qty" type="number" min={1} max={99} />
            <input name="code" minLength={4} maxLength={8} />
            <input name="contact" type="email" />
            <select name="status">
              <option value="draft">Draft</option>
              <option value="sent">Sent</option>
            </select>
          </form>
        )
      }
    `
    const rOk = await verifySchemaRefinement({ source: safe, fileName: "order-ok.tsx" })
    expect(rOk.ok).toBe(true)
    expect(rOk.proofLevel).toBe("smt-proved")
    expect(rOk.findings).toHaveLength(0)
    expect(rOk.receipts.length).toBeGreaterThanOrEqual(1)
    expect(rOk.receipts.every((r) => r.engine === "smt" && r.status === "unsat")).toBe(true)
  })

  test("Valibot numeric/string/picklist constraints lower to Z3 and catch false rejection", async () => {
    const buggy = `
      const ProfileSchema = v.object({
        score: v.pipe(v.number(), v.minValue(10), v.maxValue(100)),
        handle: v.pipe(v.string(), v.minLength(2), v.maxLength(16)),
        plan: v.picklist(["starter", "team"]),
      })
      export function ProfileForm() {
        return (
          <form>
            <input name="score" type="number" min={20} max={100} />
            <input name="handle" minLength={4} maxLength={16} />
            <select name="plan">
              <option value="starter">Starter</option>
            </select>
          </form>
        )
      }
    `
    const rep = await verifySchemaRefinement({ source: buggy, fileName: "profile.tsx" })
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("smt-proved")
    expect(rep.findings.some((f) => f.field === "score" && f.code === "schema-false-rejection")).toBe(true)
    expect(rep.findings.some((f) => f.field === "handle" && f.code === "schema-false-rejection")).toBe(true)
    expect(rep.findings.some((f) => f.field === "plan" && f.code === "schema-roundtrip-loss" && f.counterexample === "team")).toBe(true)
  })
})
