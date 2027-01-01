import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import { loadTypeScript } from "../src/verify/ast-utils"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"

const ts = (await loadTypeScript())!
const filePath = "contract-records.ts"
const compile = async (code: string) => await lowerTsModule(ts, await parseSource(filePath, code))
const verify = async (code: string) => verifyTsModuleWithBayleaf(code, { ts, filePath, resolveImports: false, timeoutMs: 10000, backend: "native" })

const transition = String.raw`
  type Idle = { state: "idle" }
  type Busy = { state: "busy", step: bigint }
  type Link = Idle | Busy
  type Unrelated = { state: "busy", step: bigint } | { state: "stopped" }
  function move(link: Link, open: boolean) {
    //@ type \result Link | null
    //@ ensures open && link.state === "idle" ==> \result !== null && \result.state === "busy" && \result.step === 1n
    //@ ensures !open || link.state === "busy" ==> \result === null
    if (!open || link.state === "busy") return null
    return { state: "busy", step: 1n }
  }
`

const rarity = String.raw`
  import type { PlayerRarityMods } from "proof-input"
  //@ declare-type SpiritRarity = "rare" | "legendary"
  //@ declare-type PlayerRarityMods { floorRarity: SpiritRarity | undefined; legendaryCapReached: boolean | undefined }
  function cap(mods: PlayerRarityMods): boolean {
    //@ type mods PlayerRarityMods
    //@ ensures \result <==> mods.floorRarity === "legendary" && mods.legendaryCapReached === true
    return mods.floorRarity === "legendary" && mods.legendaryCapReached === true
  }
`

const range = String.raw`
  import type { ScalarNode } from "source-tree"
  //@ declare-type Position { offset: bigint }
  //@ declare-type SourceRange { start: Position, end: Position }
  //@ declare-type ScalarNode { range: SourceRange; raw: string; offsets: bigint[] | undefined }
  function emptyRange(node: ScalarNode): boolean {
    //@ ensures \result <==> node.range.start.offset === node.range.end.offset && node.offsets === undefined
    const sample = { value: { match: node.range.start.offset === node.range.end.offset } }
    return sample.value.match && node.offsets === undefined
  }
`

describe("structural contract types", () => {
  it("chooses the contextual union and checks both outcomes of a nullable transition", async () => {
    const ir = await compile(transition)
    expect(ir.functions.find((fn) => fn.name === "move")?.returnType).toMatchObject({ kind: "option", absence: "null", inner: { kind: "named", name: "Link" } })
    expect(ir.findings).toEqual([])
    const safe = await verify(transition)
    expect(safe.dfySource).toContain("Link_Busy(1)")
    expect(safe.dfySource).not.toContain("Unrelated_Busy")
    expect(safe.status).toBe("verified")
    expect(safe.verifiedFunctions).toEqual(["move"])
    expect(safe.receipt?.engine).toBe("bayleaf")
    const broken = await verify(transition.replace("step: 1n }", "step: 2n }"))
    expect(broken.status).toBe("sat")
    expect(broken.findings.some((f) => f.functionName === "move" && f.ruleId === "ts/contract-violation")).toBe(true)
    const move = (link: { readonly state: "idle" }, open: boolean) => (open && link.state === "idle" ? { state: "busy", step: 2n } : null)
    expect(move({ state: "idle" }, true)?.step).toBe(2n)
  }, 30000)

  it("lowers record declarations, literal aliases, and nested property reads", async () => {
    const safe = await verify(rarity)
    expect(safe.dfySource).toContain("floorRarity: Option<SpiritRarity>")
    expect(safe.status).toBe("verified")
    const broken = await verify(rarity.replace('return mods.floorRarity === "legendary"', 'return mods.floorRarity === "rare"'))
    expect(broken.status).toBe("sat")
    const nested = await verify(range)
    expect(nested.dfySource).toContain("node.range.start.offset")
    expect(nested.dfySource).toMatch(/datatype spRecord_\d+.*match_/)
    expect(nested.status).toBe("verified")
    const changed = await verify(range.replace("const sample = { value: { match: node.range.start.offset ===", "const sample = { value: { match: node.range.start.offset !=="))
    expect(changed.status).toBe("sat")
  }, 40000)

  it("resolves forward generic aliases and checks local structural hints", async () => {
    const code = String.raw`
      type Selected = Pick<Alias<boolean>, "value">
      type Alias<T> = Outer<T>
      interface Outer<T> { value: T; other: string }
      function read(flag: boolean): boolean {
        //@ ensures \result === flag
        //@ type packet Selected
        const packet = { value: flag }
        const sameKey = { value: "ok" }
        return packet.value && sameKey.value === "ok"
      }
    `
    const safe = await verify(code)
    expect(safe.dfySource).toMatch(/datatype spRecord_\d+.*value: bool/)
    expect(safe.dfySource).toMatch(/datatype spRecord_\d+.*value: string/)
    expect(safe.status).toBe("verified")
    expect((await verify(code.replace('sameKey.value === "ok"', 'sameKey.value === "bad"'))).status).toBe("sat")
  }, 30000)

  it("passes permitted record and array refinements to the actual solver", async () => {
    const code = String.raw`
      interface Cell { kind: "active" }
      function head(cell: Cell): string {
        //@ ensures \result === "active"
        const values: readonly Cell[] = [cell]
        return values[0].kind
      }
    `
    const safe = await verify(code)
    expect(safe.dfySource).toContain("forall spTypeItem_")
    expect(safe.status).toBe("verified")
    expect((await verify(code.replace('ensures \\result === "active"', 'ensures \\result === "inactive"'))).status).toBe("sat")
  }, 30000)

  it("models a copy as a new object while preserving field values", async () => {
    const code = String.raw`
      interface Row { flag: boolean }
      function copied(r: Row): boolean {
        //@ ensures \result <==> r.flag
        const clone = { ...r }
        return clone !== r && clone.flag
      }
    `
    const safe = await verify(code)
    expect(safe.dfySource).toContain("Row(spProp_")
    expect(safe.status).toBe("verified")
    expect((await verify(code.replace("{ ...r }", "r"))).status).toBe("sat")
  }, 30000)

  it("diagnoses incompatible types and keeps unsupported shapes out of proved", async () => {
    const conflict = String.raw`
      function mismatch(n: bigint): boolean {
        //@ type n int
        //@ ensures \result
        return true
      }
    `
    const result = await verify(conflict)
    expect(result.verifiedCount).toBe(0)
    expect(result.findings).toContainEqual(expect.objectContaining({ severity: "error", message: expect.stringContaining('conflicts with the TypeScript type of "n"') }))
    const unsupported = String.raw`
      //@ declare-type Config { [key: string]: boolean }
      function value(c: Config): boolean {
        //@ ensures \result
        return true
      }
    `
    const missing = await verify(unsupported)
    expect(missing.status).toBe("unknown")
    expect(missing.verifiedCount).toBe(0)
  }, 30000)

  it("does not report a proof when the native record check is interrupted", async () => {
    const result = await verifyTsModuleWithBayleaf(range, { ts, filePath, resolveImports: false, backend: "native", signal: AbortSignal.abort() })
    expect(result.status).toBe("timeout")
    expect(result.verifiedCount).toBe(0)
    expect(result.receipt).toBeUndefined()
    expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "emptyRange", severity: "inconclusive", message: expect.stringContaining("aborted") }))
  })

  it("allows finite recursive projections and declines termination over cyclic values", async () => {
    const source = String.raw`
      interface SourceNode { key: string; children: SourceNode[] }
      function key(node: SourceNode): string {
        //@ ensures \result === node.key
        return node.key
      }
    `
    expect((await verify(source)).status).toBe("verified")
    const recursion = String.raw`
      function bottom(node: SourceNode): string {
        //@ ensures \result === "end"
        //@ decreases node
        if (node.children.length === 0) return "end"
        return bottom(node.children[0])
      }
    `
    const partial = await verify(source + recursion)
    expect(partial.status).toBe("unknown")
    expect(partial.verifiedFunctions).toEqual(["key"])
    expect(partial.findings).toContainEqual(
      expect.objectContaining({ functionName: "bottom", severity: "inconclusive", message: expect.stringContaining("cyclic JavaScript values") })
    )
    const unproductive = await verify(String.raw`
      interface Cyclic { next: Cyclic; key: string }
      function key(x: Cyclic): string {
        //@ ensures \result === x.key
        return x.key
      }
    `)
    expect(unproductive.status).toBe("unknown")
    expect(unproductive.findings[0]?.message).toContain("has no finite")
  }, 30000)

  it("binds both leading and trailing hints to the same source declarations", async () => {
    const source = String.raw`
      const ROUTES = ["home", "map"] as const
      //@ type string
      type Route = (typeof ROUTES)[number]
      interface Link {
        destination: Route | "home"; //@ type Route
        enabled: boolean
      }
      function enabled(link: Link): boolean {
        //@ ensures \result ==> link.destination === "home" || link.destination === "map"
        return link.enabled
      }
    `
    const result = await verify(source)
    expect(result.status).toBe("verified")
    expect(result.findings).toEqual([])
    const conflicted = await verify(source.replace("; //@ type Route", "; //@ type boolean"))
    expect(conflicted.status).toBe("unknown")
    expect(conflicted.verifiedCount).toBe(0)
    expect(conflicted.findings).toContainEqual(
      expect.objectContaining({ severity: "error", message: expect.stringContaining('conflicts with the TypeScript type of "destination"') })
    )
  }, 30000)

  it("checks boolean discriminants and exposes exact numeric discriminator values", async () => {
    const source = String.raw`
      type Closed = { selected: false }
      type Open = { selected: true; visible: boolean }
      type Choice = Closed | Open
      type Count = { code: -1 } | { code: 0 } | { code: 2; urgent: boolean }
      function checkbox(on: boolean): Choice {
        //@ ensures \result.selected === on
        //@ ensures \result.selected && \result.visible ==> on
        if (on) return { selected: true, visible: true }
        return { selected: false }
      }
      function code(x: Count): boolean {
        //@ ensures \result <==> x.code === -1
        switch (x.code) {
          case -1: return true
          case 0: return false
          case 2: return false
        }
      }
      function show(x: Count): number {
        //@ ensures \result === x.code
        return x.code
      }
    `
    const result = await verify(source)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["checkbox", "code", "show"])
    expect(result.dfySource).toMatch(/if x\.Count__1\? then -1/)
    expect(result.dfySource).toContain("Choice_True(true)")
    expect((await verify(source.replace("case 0: return false", "case 0: return true"))).status).toBe("sat")
  }, 30000)
})

describe("type hints in transition functions", () => {
  it("allows a widened proof alias without replacing the actual TypeScript alias", async () => {
    const source = String.raw`
      type Phase = "preparing" | "running"
      //@ declare-type Phase = "idle" | "preparing" | "running"
      function transition(phase: Phase | "idle"): Phase | "idle" | null {
        //@ type phase Phase
        //@ type \result Phase | null
        //@ ensures phase === "idle" ==> \result === "preparing"
        //@ ensures phase === "running" ==> \result === null
        if (phase === "idle") return "preparing"
        if (phase === "preparing") return "running"
        return null
      }
      function ordinary(phase: Phase): boolean {
        //@ ensures \result
        return phase !== "idle"
      }
    `
    const result = await verify(source)
    expect(result.status).toBe("verified")
    expect(result.verifiedFunctions).toEqual(["transition", "ordinary"])
    expect((await verify(source.replace('Phase = "idle" | "preparing" | "running"', 'Phase = "idle" | "running"'))).status).toBe("unknown")
  }, 30000)

  it("retains a nullable branch and checks JS truthiness before reading its payload", async () => {
    const source = String.raw`
      type Offer = { kind: "idle" } | { kind: "offered"; build: string } | { kind: "staging"; build: string; shown: string | null }
      function stage(offer: Offer, build: string): Offer | null {
        //@ ensures offer.kind === "offered" && offer.build === build ==> \result === null
        //@ ensures offer.kind === "offered" && offer.build !== build ==> \result !== null && \result.kind === "staging" && \result.shown === offer.build
        const { kind } = offer
        const shown = kind === "offered" ? offer.build : null
        return shown === build ? null : { kind: "staging", build, shown }
      }
      function show(offer: Offer): Offer {
        //@ ensures offer.kind === "staging" && offer.shown !== null && offer.shown !== "" ==> \result.kind === "offered"
        //@ ensures offer.kind === "staging" && (offer.shown === null || offer.shown === "") ==> \result.kind === "idle"
        const { kind } = offer
        if (kind !== "staging") return { kind: "idle" }
        return offer.shown ? { kind: "offered", build: offer.shown } : { kind: "idle" }
      }
    `
    const result = await verify(source)
    expect(result.status).toBe("verified")
    expect(result.dfySource).toContain("OptionIsSome(offer.shown)")
    expect(result.dfySource).toContain('offer.shown.value != ""')
    expect((await verify(source.replace("return offer.shown ?", "return offer.shown !== null ?"))).status).toBe("sat")
  }, 30000)

  it("resolves proof hints and declarations to their lexical type binding", async () => {
    const source = String.raw`
      type Item = { visible: string }
      function enabled(input: boolean): boolean {
        //@ ensures \result === input
        type Item = { visible: boolean }
        //@ type local Item
        const local = { visible: input }
        return local.visible
      }
    `
    const result = await verify(source)
    expect(result.status).toBe("verified")
    expect(result.dfySource).toMatch(/datatype Item_\d+ = Item_\d+\(visible: bool\)/)
    expect((await verify(source.replace("visible: input }", "visible: !input }"))).status).toBe("sat")
  }, 30000)
})

describe("record field obligations", () => {
  it("lowers finite Record keys and their projected bracket access", async () => {
    const source = String.raw`
      type Bag = Record<"has access" | "visible", boolean>
      type View = Pick<Bag, "has access">
      function access(flag: boolean): boolean {
        //@ ensures \result === flag
        const bag: View = { "has access": flag }
        return bag["has access"]
      }
    `
    const result = await verify(source)
    expect(result.status).toBe("verified")
    expect(result.dfySource).toContain("bag.has_access")
    expect((await verify(source.replace('"has access": flag', '"has access": !flag'))).status).toBe("sat")
  }, 30000)

  it("asks Bayleaf to check the finite value stored by a record constructor", async () => {
    const source = String.raw`
      interface Decision { message: "done"; accepted: boolean }
      function decide(accepted: boolean): Decision {
        //@ verify
        return { message: "done", accepted }
      }
    `
    expect((await verify(source)).status).toBe("verified")
    const invalid = await verify(source.replace('return { message: "done"', 'return { message: "pending"'))
    expect(invalid.status).toBe("sat")
    expect(invalid.dfySource).toContain('ensures (result.message == "done")')
    expect(invalid.dfySource).toContain('Decision("pending", accepted)')
  }, 30000)

  it("declines a shared union selector with conflicting numeric runtime types", async () => {
    const source = String.raw`
      type Mixed = { tag: "number"; amount: number } | { tag: "bigint"; amount: bigint }
      function zero(m: Mixed): boolean {
        //@ ensures \result
        return m.amount === 0n
      }
    `
    const result = await verify(source)
    expect(result.status).toBe("unknown")
    expect(result.verifiedCount).toBe(0)
  })
})
