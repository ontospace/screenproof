import { describe, expect, test } from "bun:test"
import { verifyProtoClobber } from "../src/verify/proto-clobber/index"

const check = (code: string, path = "fixture.ts", opts: { skipSmt?: boolean } = { skipSmt: true }) => verifyProtoClobber([{ path, code }], opts)

describe("core/proto-clobber key provenance, impact classification, and class-field invalidation", () => {
  test("flags CsfFile.ts global Object.prototype pollution patterns with exact nested-impact diagnostics", async () => {
    const code = `
      export class Parser {
        _storyAnnotations: Record<string, Record<string, unknown>> = {}
        visitExport(exportName: string, key: string, value: unknown) {
          if (this._storyAnnotations[exportName]) {
            // CsfFile.ts:928 skips {} init for "__proto__" (Object.prototype is truthy)
          } else {
            this._storyAnnotations[exportName] = {}
          }
          this._storyAnnotations[exportName][key] = value
        }
        visitAssign(exportName: string, annotationKey: string, annotationValue: unknown) {
          if (this._storyAnnotations[exportName]) {
            this._storyAnnotations[exportName][annotationKey] = annotationValue
          }
        }
      }
    `
    const rep = await check(code, "CsfLike.ts")
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("static-ir-proved")
    expect(rep.findings).toHaveLength(3)
    const byLine = new Map(rep.findings.map((f) => [f.location, f]))
    const initWrite = byLine.get("CsfLike.ts:8")
    const nested1 = byLine.get("CsfLike.ts:10")
    const nested2 = byLine.get("CsfLike.ts:14")
    expect(initWrite?.severity).toBe("error")
    expect(initWrite?.message).toContain("can hijack [[Prototype]]")
    expect(nested1?.severity).toBe("error")
    expect(nested1?.message).toContain("can directly mutate Object.prototype via unguarded base key exportName")
    expect(nested2?.severity).toBe("error")
    expect(nested2?.message).toContain("can directly mutate Object.prototype via unguarded base key exportName")
  })

  test("classifies aliased nested writes, nullish fallback aliases, literal __proto__, and constructor.prototype chains", async () => {
    const code = `
      export const aliasWrite = (target: Record<string, Record<string, unknown>>, k1: string, k2: string, v: unknown) => {
        const bucket = target[k1]
        bucket[k2] = v
      }
      export const fallbackAlias = (target: Record<string, Record<string, unknown>>, k1: string, k2: string, v: unknown) => {
        const bucket = target[k1] ?? {}
        bucket[k2] = v
      }
      export const literalProto = (target: Record<string, Record<string, unknown>>, k: string, v: unknown) => {
        target["__proto__"][k] = v
      }
      export const ctorProtoChain = (target: Record<string, any>, k0: string, k1: string, k2: string, v: unknown) => {
        if (k1 === "__proto__") return
        target[k0][k1][k2] = v
      }
      export const guardedBase = (target: Record<string, Record<string, unknown>>, k1: string, k2: string, v: unknown) => {
        if (k1 === "__proto__" || k1 === "constructor" || k1 === "prototype") return
        target[k1][k2] = v
      }
    `
    const rep = await check(code, "nested.ts")
    expect(rep.ok).toBe(false)
    expect(rep.findings).toHaveLength(5)
    expect(rep.findings[0]?.message).toContain("can directly mutate Object.prototype via unguarded base key k1")
    expect(rep.findings[1]?.message).toContain("can directly mutate Object.prototype via unguarded base key k1")
    expect(rep.findings[2]?.message).toContain('can directly mutate Object.prototype via unguarded base key "__proto__"')
    expect(rep.findings[3]?.message).toContain("can directly mutate Object.prototype via unguarded base key k0 -> k1")
    expect(rep.findings[4]?.message).toContain("can hijack [[Prototype]]")
    expect(rep.findings[4]?.message).not.toContain("can directly mutate Object.prototype")
  })

  test("keeps CsfFile.ts 1-level plain-object and reduce accumulator writes as error with local-clobber impact", async () => {
    const code = `
      export const recordTemplate = (csf: { _templates: Record<string, unknown> }, boundIdentifier: string, template: unknown) => {
        csf._templates[boundIdentifier] = template
      }
      export const sortExports = (exportByName: Record<string, unknown>, order: string[]) =>
        order.reduce((acc, name) => {
          const namedExport = exportByName[name]
          if (namedExport) {
            acc[name] = namedExport
          }
          return acc
        }, {} as Record<string, unknown>)
    `
    const rep = await check(code, "maps.ts")
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("static-ir-proved")
    expect(rep.findings).toHaveLength(2)
    for (const f of rep.findings) {
      expect(f.severity).toBe("error")
      expect(f.message).toContain("can hijack [[Prototype]]")
      expect(f.message).not.toContain("can directly mutate Object.prototype")
    }
  })

  test("allows untyped safe class fields initialized with Object.create(null), Map, Set, Uint8Array, and Array.from", async () => {
    const code = `
      export class SafeStore {
        private _nullMap = Object.create(null)
        #privMap = new Map<string, unknown>()
        #privSet = new Set<string>()
        readonly bytes = new Uint8Array(16)
        readonly list = Array.from({ length: 4 }, () => 0)
        reset() {
          this._nullMap = Object.create(null)
        }
        write(k: string, v: unknown) {
          this._nullMap[k] = v
          ;(this.#privMap as unknown as Record<string, unknown>)[k] = v
          ;(this.#privSet as unknown as Record<string, unknown>)[k] = v
          this.bytes[k as unknown as number] = 1
          this.list[k as unknown as number] = 2
        }
      }
      export class PrivSafeDespiteDynamicPublicWrite {
        #privMap = new Map<string, unknown>()
        private _erasedAtRuntime = Object.create(null)
        patchPublic(k: string, v: unknown) {
          ;(this as Record<string, unknown>)[k] = v
        }
        write(k: string, v: unknown) {
          ;(this.#privMap as unknown as Record<string, unknown>)[k] = v
          this._erasedAtRuntime[k] = v
        }
      }
    `
    const rep = await check(code, "safe-class.ts")
    expect(rep.ok).toBe(false)
    // Only the dynamic write itself (line 23) and the erased TS `private` field (line 27) are flagged; #privMap stays safe.
    expect(rep.findings.map((f) => f.location)).toEqual(["safe-class.ts:23", "safe-class.ts:27"])
  })

  test("invalidates class field safety on any non-safe reassignment, mutator, alias, or constructor overwrite", async () => {
    const cases: readonly [string, string][] = [
      ["method reset to {}", `class C { _m = Object.create(null); reset() { this._m = {} }; set(k: string, v: unknown) { this._m[k] = v } }`],
      [
        "constructor overwrite",
        `class C { readonly _m = Object.create(null); constructor(x: Record<string, unknown>) { this._m = x }; set(k: string, v: unknown) { this._m[k] = v } }`,
      ],
      ["setter overwrite", `class C { _m = Object.create(null); set map(x: Record<string, unknown>) { this._m = x }; set(k: string, v: unknown) { this._m[k] = v } }`],
      ["computed this[k]", `class C { _m = Object.create(null); patch(k: string, v: unknown) { (this as any)[k] = v }; set(k: string, v: unknown) { this._m[k] = v } }`],
      ["Object.assign(this)", `class C { _m = Object.create(null); load(d: any) { Object.assign(this, d) }; set(k: string, v: unknown) { this._m[k] = v } }`],
      [
        "Object.defineProperty(this)",
        `class C { _m = Object.create(null); def(k: string) { Object.defineProperty(this, k, { value: {} }) }; set(k: string, v: unknown) { this._m[k] = v } }`,
      ],
      ["Reflect.set(this)", `class C { _m = Object.create(null); put(k: string, v: unknown) { Reflect.set(this, k, v) }; set(k: string, v: unknown) { this._m[k] = v } }`],
      ["Object.setPrototypeOf", `class C { _m = Object.create(null); hack() { Object.setPrototypeOf(this._m, Object.prototype) }; set(k: string, v: unknown) { this._m[k] = v } }`],
      ["this alias overwrite", `class C { _m = Object.create(null); bad() { const self = this; self._m = {} }; set(k: string, v: unknown) { this._m[k] = v } }`],
      ["private #field overwrite", `class C { #m = Object.create(null); bad() { this.#m = {} }; set(k: string, v: unknown) { this.#m[k] = v } }`],
      ["typed Map overwritten", `class C { _m: Map<string, number> = new Map(); bad(x: any) { this._m = x }; set(k: string, v: unknown) { (this._m as any)[k] = v } }`],
      ["static vs instance same name", `class C { static cache = Object.create(null); cache = {}; set(k: string, v: unknown) { this.cache[k] = v } }`],
    ]
    for (const [label, code] of cases) {
      const rep = await check(code, "inval.ts")
      expect({ label, ok: rep.ok, count: rep.findings.filter((f) => f.code === "unguarded-proto-write").length > 0 }).toEqual({ label, ok: false, count: true })
    }
  })

  test("isolates safe and unsafe classes with identical field names and guards cross-file mutable public exports", async () => {
    const sameFile = await check(
      `
        class SafeBox {
          _store = Object.create(null)
          set(k: string, v: unknown) { this._store[k] = v }
        }
        class UnsafeBox {
          _store: Record<string, unknown> = {}
          set(k: string, v: unknown) { this._store[k] = v }
        }
        export { SafeBox, UnsafeBox }
      `,
      "boxes.ts"
    )
    expect(sameFile.ok).toBe(false)
    expect(sameFile.findings).toHaveLength(1)
    expect(sameFile.findings[0]?.location).toBe("boxes.ts:8")

    const crossFile = await verifyProtoClobber(
      [
        {
          path: "defs.ts",
          code: `
            export class ReadonlySafe { readonly data = Object.create(null) }
            export class MutablePublic { data = Object.create(null) }
            export class ReadonlyOverwritten {
              readonly data = Object.create(null)
              constructor(x: Record<string, unknown>) { this.data = x }
            }
          `,
        },
        {
          path: "use.ts",
          code: `
            import { ReadonlySafe, MutablePublic, ReadonlyOverwritten } from "./defs"
            export const writeAll = (a: ReadonlySafe, b: MutablePublic, c: ReadonlyOverwritten, k: string, v: unknown) => {
              a.data[k] = v
              b.data[k] = v
              c.data[k] = v
            }
          `,
        },
      ],
      { onlyFiles: new Set(["use.ts"]), skipSmt: true }
    )
    expect(crossFile.ok).toBe(false)
    expect(crossFile.findings.map((f) => f.location)).toEqual(["use.ts:5", "use.ts:6"])
  })

  test("preserves verdicts across renaming and confirms fixed Object.create(null) / guarded CsfFile patterns pass", async () => {
    const unsafeRenamed = await check(`
      export class Registry {
        items: Record<string, Record<string, unknown>> = {}
        record(id: string, prop: string, val: unknown) {
          if (this.items[id]) {
            this.items[id][prop] = val
          }
        }
      }
    `)
    expect(unsafeRenamed.ok).toBe(false)
    expect(unsafeRenamed.proofLevel).toBe("static-ir-proved")
    expect(unsafeRenamed.findings[0]?.message).toContain("can directly mutate Object.prototype via unguarded base key id")

    const safeRewritten = await check(`
      export class SafeParser {
        private _storyAnnotations = Object.create(null) as Record<string, Record<string, unknown>>
        visitExport(exportName: string, key: string, value: unknown) {
          if (!Object.hasOwn(this._storyAnnotations, exportName)) {
            this._storyAnnotations[exportName] = Object.create(null)
          }
          if (key === "__proto__" || key === "constructor" || key === "prototype") return
          this._storyAnnotations[exportName][key] = value
        }
      }
    `)
    expect(safeRewritten.ok).toBe(true)
    expect(safeRewritten.findings).toEqual([])
  })

  test("reports nested Object.prototype impact on real Z3 SMT bypasses", async () => {
    const rep = await verifyProtoClobber([
      {
        path: "smt-nested.ts",
        code: `
          export const write = (obj: Record<string, Record<string, unknown>>, k1: string, k2: string, v: unknown) => {
            if (!k2.startsWith("c")) return
            obj[k1][k2] = v
          }
        `,
      },
    ])
    expect(rep.ok).toBe(false)
    expect(rep.proofLevel).toBe("smt-proved")
    expect(rep.findings).toHaveLength(1)
    expect(rep.findings[0]?.message).toContain("can be bypassed by")
    expect(rep.findings[0]?.message).toContain("can directly mutate Object.prototype via unguarded base key k1")
  })
})
