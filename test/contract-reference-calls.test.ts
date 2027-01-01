import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { findBayleafBinary } from "../src/verify/bayleaf"
import { verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import type { TsDafnyVerifyResult } from "../src/verify/ts-dafny/types"

const native = findBayleafBinary() !== undefined
const verify = async (source: string, files: Record<string, string> = {}) =>
  verifyTsModuleWithBayleaf(source, { ts, filePath: "src/main.ts", backend: "native", timeoutMs: 12_000, files: new Map(Object.entries(files)) })

const proved = (result: TsDafnyVerifyResult, name: string): void => {
  expect(result.status, result.reason).toBe("verified")
  expect(result.findings).toEqual([])
  expect(result.verifiedFunctions).toEqual([name])
  expect(result.receipt).toMatchObject({ engine: "bayleaf", status: "verified" })
}

const violated = (result: TsDafnyVerifyResult, name: string, witness: string): void => {
  expect(result.status, result.reason).toBe("sat")
  expect(result.findings).toContainEqual(
    expect.objectContaining({
      ruleId: "ts/contract-violation",
      functionName: name,
      filePath: "src/main.ts",
      severity: "error",
      level: "smt-proved",
      counterexample: expect.stringContaining(witness),
    })
  )
}

describe("reference identity and heap effects at TypeScript call sites", () => {
  it.skipIf(!native)(
    "passes a reference through conditional helper returns",
    async () => {
      const source = (chosen: string) => String.raw`
      interface Cell { active: boolean }
      function pick(selectLeft: boolean, left: Cell, right: Cell): Cell {
        if (selectLeft) return ${chosen}
        return right
      }
      //@ ensures \result === (selectLeft ? left : right)
      export function choose(selectLeft: boolean, left: Cell, right: Cell): Cell { return pick(selectLeft, left, right) }
    `
      const result = await verify(source("left"))
      proved(result, "choose")
      expect(result.dfySource).toContain("spCallArg")
      expect(result.dfySource).toContain("spCallReady")
      expect(result.dfySource).not.toContain("function pick(")
      violated(await verify(source("{ ...left }")), "choose", "selectLeft = true")
      const left = { active: true }
      expect({ ...left }).not.toBe(left)
    },
    30_000
  )

  it.skipIf(!native)(
    "transfers a guarded write through a reference argument and nested module aliases",
    async () => {
      const source = String.raw`
      import type { Cell } from "./inner"
      import { change } from "./wrapper"
      //@ requires rows.length === 1 && rows[0] !== undefined && !rows[0].active
      //@ ensures \result === enabled
      //@ ensures rows[0].active === enabled
      //@ ensures !old(rows[0].active)
      //@ ensures rows[0] === old(rows[0])
      export function run(rows: Cell[], enabled: boolean): boolean {
        const alias: Cell = rows[0]!
        return change(alias, enabled).active
      }
    `
      const modules = (value: string) => ({
        "src/wrapper.ts": "export { mark as change } from './inner.js'",
        "src/inner.ts": `export interface Cell { active: boolean }
        function set(cell: Cell): void { cell.active = ${value} }
        export function mark(cell: Cell, enabled: boolean): Cell {
          if (enabled) set(cell)
          return cell
        }`,
      })
      const result = await verify(source, modules("true"))
      proved(result, "run")
      expect(result.dfySource).toContain("seq(|")
      expect(result.dfySource).toContain("spCallResult")
      violated(await verify(source, modules("false")), "run", "enabled = true")
      const rows = [{ active: false }]
      const nested = rows[0]!
      nested.active = false
      expect(rows[0]!.active).toBe(false)
    },
    30_000
  )

  it.skipIf(!native)(
    "evaluates scalar and reference arguments from left to right",
    async () => {
      const source = (args: string) => String.raw`
      interface Switch { on: boolean }
      function activate(switch_: Switch): Switch { switch_.on = true; return switch_ }
      function check(before: boolean, bound: Switch, after: Switch): boolean { return !before && bound.on && bound === after }
      //@ requires !item.on
      //@ ensures \result === true
      export function evaluate(item: Switch): boolean { return check(${args}) }
    `
      proved(await verify(source("item.on, item, activate(item)")), "evaluate")
      violated(await verify(source("activate(item).on, item, item")), "evaluate", "result = false")
      const item = { on: false }
      const activate = (selected: typeof item) => {
        selected.on = true
        return selected
      }
      const check = (before: boolean, bound: typeof item, after: typeof item) => !before && bound.on && bound === after
      expect(check(item.on, item, activate(item))).toBe(true)
      item.on = false
      expect(check(activate(item).on, item, item)).toBe(false)
    },
    30_000
  )

  it.skipIf(!native)(
    "keeps writes conditional on short-circuit and ternary evaluation",
    async () => {
      const source = (body: string) => String.raw`
      interface Cell { active: boolean }
      function activate(cell: Cell): boolean { cell.active = true; return true }
      //@ requires !cell.active
      //@ ensures cell.active === enabled
      //@ ensures \result === enabled
      export function turn(cell: Cell, enabled: boolean): boolean { ${body} }
    `
      proved(await verify(source("return enabled && activate(cell)")), "turn")
      proved(await verify(source("return enabled ? activate(cell) : false")), "turn")
      violated(await verify(source("return !enabled && activate(cell)")), "turn", "enabled = false")
    },
    30_000
  )

  it.skipIf(!native)(
    "resolves the assignment receiver before calls in its value",
    async () => {
      const source = String.raw`
      interface Cell { active: boolean }
      interface Holder { cell: Cell }
      function replace(holder: Holder, next: Cell): boolean { holder.cell = next; return true }
      //@ requires holder.cell !== next && !holder.cell.active && !next.active
      //@ ensures holder.cell === next && !next.active
      //@ ensures \result === true
      export function write(holder: Holder, next: Cell): boolean {
        const prior: Cell = holder.cell
        holder.cell.active = replace(holder, next)
        return prior.active
      }
    `
      proved(await verify(source), "write")
      const previous = { active: false }
      const next = { active: false }
      const holder = { cell: previous }
      const replace = () => {
        holder.cell = next
        return true
      }
      holder.cell.active = replace()
      expect(previous.active).toBe(true)
      expect(next.active).toBe(false)
    },
    30_000
  )

  it.skipIf(!native)(
    "checks preconditions in body calls and pure specification calls",
    async () => {
      const source = String.raw`
      interface Cell { active: boolean }
      //@ requires cell.active
      //@ ensures \result === cell
      function echo(cell: Cell): Cell { return cell }
      //@ requires cell.active
      //@ ensures \result === echo(cell)
      export function pass(cell: Cell): Cell { return echo(cell) }
    `
      const result = await verify(source)
      expect(result.status, result.reason).toBe("verified")
      expect(result.verifiedFunctions).toEqual(["echo", "pass"])
      expect(result.dfySource).toMatch(/assert spCallArg_\d+\.active;/)

      const body = await verify(source.replace("//@ requires cell.active\n      //@ ensures \\result === echo(cell)", "//@ ensures \\result === cell"))
      violated(body, "pass", '"active": false')

      const specification = await verify(
        source.replace("//@ requires cell.active\n      //@ ensures \\result === echo(cell)", "//@ ensures \\result === echo(cell)").replace("return echo(cell)", "return cell")
      )
      expect(specification.verifiedFunctions).toEqual(["echo"])
      expect(specification.receipt).toBeUndefined()
      expect(specification.members).toContainEqual(expect.objectContaining({ name: "SP_Main.pass", kind: "well-formedness", outcome: "Errors" }))
    },
    30_000
  )

  it.skipIf(!native)(
    "preserves structural views and module bindings through a frame",
    async () => {
      const source = String.raw`
      interface Cell { active: boolean; retained: boolean }
      const choice = true
      function put(view: Pick<Cell, "active">): void { view.active = choice }
      //@ requires !cell.active
      //@ ensures cell.active && cell.retained === old(cell.retained)
      //@ ensures \result === choice
      export function run(cell: Cell, choice: boolean): boolean {
        put(cell)
        return choice
      }
    `
      const result = await verify(source)
      proved(result, "run")
      expect(result.dfySource).toContain("spView")
      expect(result.dfySource).toMatch(/const spConst_\d+: bool := true/)
      violated(await verify(source.replace("view.active = choice", "view.active = !choice")), "run", '"active": false')
    },
    30_000
  )

  it.skipIf(!native)(
    "freezes copied array items and record fields before later initializer calls",
    async () => {
      const arraySource = String.raw`
      interface Cell { active: boolean }
      function append(rows: Cell[], value: Cell): Cell { rows.push(value); return value }
      //@ requires rows.length === 1
      //@ ensures rows.length === 2
      //@ ensures \result.length === 2 && \result[0] === rows[0] && \result[1] === value
      export function copy(rows: Cell[], value: Cell): Cell[] { return [...rows, append(rows, value)] }
    `
      proved(await verify(arraySource), "copy")
      const recordSource = String.raw`
      interface Cell { active: boolean }
      interface Pair { later: boolean; before: boolean }
      function activate(cell: Cell): boolean { cell.active = true; return true }
      //@ requires !cell.active
      //@ ensures cell.active && !\result.before && \result.later
      export function copy(cell: Cell): Pair { return { before: cell.active, later: activate(cell) } }
    `
      proved(await verify(recordSource), "copy")
      const spreadSource = String.raw`
      interface Cell { active: boolean; result: boolean }
      function activate(cell: Cell): boolean { cell.active = true; return true }
      //@ requires !cell.active
      //@ ensures cell.active && !\result.active && \result.result
      export function spread(cell: Cell): Cell { return { ...cell, result: activate(cell) } }
    `
      proved(await verify(spreadSource), "spread")
    },
    30_000
  )

  it.skipIf(!native)(
    "specializes an inferred or explicit generic reference through a nested edge",
    async () => {
      const source = (select: string) => String.raw`
      interface Cell { active: boolean }
      function first<T>(values: readonly T[]): T { return values[0]! }
      function echo<Payload>(value: Payload): Payload { return value }
      //@ requires rows.length === 1 && rows[0] !== undefined && !rows[0].active
      //@ ensures \result === rows[0] && rows[0].active
      export function run(rows: Cell[]): Cell {
        const selected: Cell = ${select}
        selected.active = true
        return selected
      }
    `
      proved(await verify(source("echo(first(rows))")), "run")
      proved(await verify(source("echo<Cell>(first<Cell>(rows))")), "run")
      violated(await verify(source("echo({ ...first(rows) })")), "run", '"active": false')
    },
    30_000
  )

  it.skipIf(!native)(
    "binds old expressions in a helper to its own entry heap",
    async () => {
      const source = String.raw`
      import { reset, type Cell } from "./dependency"
      //@ requires cell.active
      //@ ensures \result === cell && old(cell.active) && cell.active
      export function preserve(cell: Cell): Cell {
        cell.active = false
        return reset(cell)
      }
    `
      const file = (assertion: string) => ({
        "src/dependency.ts": String.raw`
      export interface Cell { active: boolean }
      //@ requires !cell.active
      export function reset(cell: Cell): Cell {
        cell.active = true
        //@ assert ${assertion}
        return cell
      }
    `,
      })
      const result = await verify(source, file("!old(cell.active) && cell.active"))
      proved(result, "preserve")
      expect(result.dfySource).toContain("spCallOld")
      violated(await verify(source, file("old(cell.active)")), "preserve", '"active": true')
    },
    30_000
  )

  it.skipIf(!native)(
    "keeps an independently failed callee contract out of a caller proof",
    async () => {
      const result = await verify(
        String.raw`
      import { choose, type Cell } from "./dependency"
      //@ ensures \result === cell
      export function wrapper(cell: Cell): Cell { return choose(cell) }
      //@ ensures \result === flag
      export function sibling(flag: boolean): boolean { return flag }
    `,
        {
          "src/dependency.ts": String.raw`
      export interface Cell { active: boolean }
      //@ ensures \result !== cell
      export function choose(cell: Cell): Cell { return cell }
    `,
        }
      )
      expect(result.status).toBe("sat")
      expect(result.verifiedFunctions).toEqual(["sibling"])
      expect(result.receipt).toBeUndefined()
      expect(result.findings).toContainEqual(expect.objectContaining({ ruleId: "ts/contract-violation", functionName: "choose", filePath: "src/dependency.ts" }))
    },
    30_000
  )

  it.skipIf(!native)(
    "returns the new array length through a mutating helper",
    async () => {
      const source = (method: string) => String.raw`
      interface Cell { active: boolean }
      function grow(rows: Cell[], values: Cell[]): number { return rows.${method}(...values) }
      //@ requires rows.length === 1 && values.length === 1 && rows[0] !== values[0]
      //@ ensures \result === 2 && rows.length === 2
      //@ ensures rows[0] === old(values[0]) && rows[1] === old(rows[0])
      export function run(rows: Cell[], values: Cell[]): number { return grow(rows, values) }
    `
      const safe = await verify(source("unshift"))
      proved(safe, "run")
      expect(safe.dfySource).toContain("4294967295")
      violated(await verify(source("push")), "run", "result = 2")
      const prior = { active: false }
      const supplied = { active: true }
      const rows = [prior]
      expect(rows.push(supplied)).toBe(2)
      expect(rows[0]).toBe(prior)
    },
    30_000
  )

  it.skipIf(!native)(
    "returns an array receiver or its removed element with the original identity",
    async () => {
      const source = (method: string) => String.raw`
      interface Cell { active: boolean }
      function remove(rows: Cell[]): Cell | undefined { return rows.${method}() }
      //@ requires rows.length === 2 && rows[0] !== rows[1]
      //@ ensures rows.length === 1 && \result === old(rows[1]) && rows[0] === old(rows[0])
      export function run(rows: Cell[]): Cell | undefined { return remove(rows) }
    `
      proved(await verify(source("pop")), "run")
      violated(await verify(source("shift")), "run", "result = ")
      const reverse = String.raw`
      interface Cell { active: boolean }
      function flip(rows: Cell[]): Cell[] { return rows.reverse() }
      //@ requires rows.length === 2
      //@ ensures \result === rows && rows.length === 2 && rows[0] === old(rows[1]) && rows[1] === old(rows[0])
      export function run(rows: Cell[]): Cell[] { return flip(rows) }
    `
      proved(await verify(reverse), "run")
      violated(await verify(reverse.replace("return rows.reverse()", "return [...rows.reverse()]")), "run", "result = ")
    },
    30_000
  )

  it.skipIf(!native)(
    "calls a mutating helper inside a loop with its source invariant",
    async () => {
      const source = String.raw`
      interface Cell { active: boolean }
      function add(output: Cell[], cell: Cell): void { output.push(cell) }
      //@ requires forall(i: nat, i < rows.length ==> rows[i] !== undefined)
      //@ ensures \result.length === rows.length
      export function gather(rows: Cell[]): Cell[] {
        const output: Cell[] = []
        for (let i = 0; i < rows.length; i++) {
          //@ invariant 0 <= i && i <= rows.length
          //@ invariant output.length === i
          //@ decreases rows.length - i
          add(output, rows[i]!)
        }
        return output
      }
    `
      const result = await verify(source)
      proved(result, "gather")
      expect(result.dfySource).toContain("invariant (|output| == i)")
      violated(await verify(source.replace("output.push(cell)", "output.push(cell, cell)")), "gather", "rows = [")
    },
    30_000
  )

  it.skipIf(!native)(
    "proves distinct writable payload views before omitting incompatible updates",
    async () => {
      const source = String.raw`
      interface Cell { active: boolean }
      interface Folder { pinned: boolean }
      function append(cells: Cell[], cell: Cell): void { cells.push(cell) }
      //@ requires cells.length === 0 && folders.length === 0 && cells !== folders
      //@ ensures cells.length === 1 && cells[0] === cell && folders.length === 0
      export function run(cells: Cell[], folders: Folder[], cell: Cell): void {
        append(cells, cell)
      }
    `
      const safe = await verify(source)
      proved(safe, "run")
      expect(safe.dfySource).toMatch(/assert \{:error "[^"]+"\} \(spRef_\d+\.0 != spRef_\d+\.0\)/)
      const unsafe = await verify(source.replace(" && cells !== folders", ""))
      expect(unsafe.verifiedFunctions).toEqual([])
      expect(unsafe.receipt).toBeUndefined()
      expect(unsafe.members).toContainEqual(expect.objectContaining({ name: "SP_Main.run", kind: "correctness", outcome: "Errors" }))
      const physicallyShared: Array<{ active: boolean } | { pinned: boolean }> = []
      const cells = physicallyShared as { active: boolean }[]
      const folders = physicallyShared as { pinned: boolean }[]
      cells.push({ active: true })
      expect(folders.length).toBe(1)
    },
    30_000
  )

  it.skipIf(!native)(
    "keeps optional inputs absent and preserves present aliases",
    async () => {
      const source = String.raw`
      interface Cell { active: boolean }
      interface Label { note?: string; selected: Cell }
      function make(fallback: Cell, selected?: Cell, note?: string): Label {
        return { selected: selected === undefined ? fallback : selected, note }
      }
      //@ ensures \result.selected === cell && \result.note === undefined
      export function run(cell: Cell): Label { return make(cell) }
    `
      proved(await verify(source), "run")
      const forwarding = source.replace(
        "export function run(cell: Cell): Label { return make(cell) }",
        "export function run(cell: Cell, note?: string): Label { return make(cell, cell, note) }"
      )
      proved(await verify(forwarding.replace("\\result.note === undefined", "\\result.note === note")), "run")
      violated(await verify(forwarding), "run", "note = ")
    },
    30_000
  )

  it.skipIf(!native)(
    "evaluates a helper once through boolean and optional access lowering",
    async () => {
      const number = String.raw`
      interface Cell { active: boolean }
      function append(rows: Cell[], cell: Cell): number { return rows.push(cell) }
      //@ requires rows.length === 0
      //@ ensures rows.length === 1 && \result
      export function run(rows: Cell[], cell: Cell): boolean {
        if (append(rows, cell)) return true
        return false
      }
    `
      proved(await verify(number), "run")
      const optional = String.raw`
      interface Cell { active: boolean }
      function detach(rows: Cell[]): Cell | undefined { return rows.pop() }
      //@ requires rows.length === 2 && rows[0] !== undefined && rows[1] !== undefined && rows[1].active && !rows[0].active
      //@ ensures rows.length === 1 && \result
      export function run(rows: Cell[]): boolean { return detach(rows)?.active ?? false }
    `
      proved(await verify(optional), "run")
      const array = String.raw`
      interface Cell { active: boolean }
      function append(rows: Cell[], cell: Cell): Cell[] { rows.push(cell); return rows }
      //@ requires rows.length === 0
      //@ ensures rows.length === 1 && \result
      export function run(rows: Cell[], cell: Cell): boolean { return Array.isArray(append(rows, cell)) }
    `
      proved(await verify(array), "run")
    },
    30_000
  )

  it.skipIf(!native)(
    "repeats an effectful loop condition and keeps its last write when it exits",
    async () => {
      const source = String.raw`
        interface Cell { active: boolean }
        function remove(rows: Cell[]): boolean { return rows.pop() !== undefined }
        //@ requires rows.length === 2
        //@ ensures rows.length === 0
        export function drain(rows: Cell[]): void {
          while (remove(rows)) {
            //@ invariant rows.length <= 2
            //@ decreases rows.length
          }
        }
      `
      const sparse = await verify(source)
      expect(sparse.status, sparse.reason).toBe("sat")
      expect(sparse.counterexamples[0]?.replayed).toBe(true)
      const input = Object.assign(new Array(2), { 0: { active: true } })
      while (input.pop() !== undefined) {
        /* pop until missing */
      }
      expect(input.length).toBe(1)
      const dense = source.replace("rows.length === 2", "rows.length === 2 && rows[0] !== undefined && rows[1] !== undefined")
      const result = await verify(dense)
      proved(result, "drain")
      expect(result.dfySource).toContain("while true")
      expect(result.dfySource).toContain("break;")
      violated(await verify(dense.replace("rows.pop() !== undefined", "rows.pop() === undefined")), "drain", "rows = [")
    },
    30_000
  )

  it.skipIf(!native)(
    "does not issue a reference-call proof when the native engine is cancelled",
    async () => {
      const controller = new AbortController()
      controller.abort()
      const result = await verifyTsModuleWithBayleaf(
        String.raw`
        interface Cell { active: boolean }
        function set(cell: Cell): Cell { cell.active = true; return cell }
        //@ ensures \result === cell && cell.active
        export function run(cell: Cell): Cell { return set(cell) }
      `,
        { ts, filePath: "src/main.ts", backend: "native", signal: controller.signal }
      )
      expect(result.verifiedFunctions).toEqual([])
      expect(result.receipt).toBeUndefined()
      expect(result.status).not.toBe("verified")
    },
    30_000
  )

  it.skipIf(!native)(
    "keeps an unresolved reference call out of verified results",
    async () => {
      const result = await verify(
        String.raw`
      import { unresolved, type Cell } from "./dependency"
      //@ ensures \result === cell
      export function blocked(cell: Cell): Cell { return unresolved(cell) }
      //@ ensures \result === flag
      export function independent(flag: boolean): boolean { return flag }
    `,
        { "src/dependency.ts": "export interface Cell { active: boolean }\nexport declare function unresolved(cell: Cell): Cell" }
      )
      expect(result.status).toBe("unknown")
      expect(result.verifiedFunctions).toEqual(["independent"])
      expect(result.receipt).toBeUndefined()
      expect(result.trustBoundary).toContainEqual(expect.objectContaining({ name: "unresolved", kind: "unlowerable-call" }))
    },
    30_000
  )

  it.skipIf(!native)(
    "leaves dynamic or recursive reference callees unresolved",
    async () => {
      const source = String.raw`
      interface Cell { active: boolean }
      function selected(cell: Cell): Cell { return cell }
      selected = (cell: Cell): Cell => ({ ...cell })
      function recurse(cell: Cell, flag: boolean): Cell { return flag ? cell : recurse(cell, flag) }
      //@ ensures \result === cell
      export function dynamic(cell: Cell): Cell { return selected(cell) }
      //@ ensures \result === cell
      export function cycle(cell: Cell, flag: boolean): Cell { return recurse(cell, flag) }
      //@ ensures \result === flag
      export function sibling(flag: boolean): boolean { return flag }
    `
      const result = await verify(source)
      expect(result.status).toBe("unknown")
      expect(result.verifiedFunctions).toEqual(["sibling"])
      expect(result.receipt).toBeUndefined()
      expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "dynamic", severity: "inconclusive" }))
      expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "cycle", severity: "inconclusive", message: expect.stringContaining("recursive call cycle") }))
    },
    30_000
  )
})
