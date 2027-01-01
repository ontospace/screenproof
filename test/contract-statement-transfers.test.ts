import { parseSource } from "../src/lang/ts/client"
import { describe, expect, it } from "bun:test"
import * as ts from "../src/lang/ts"
import { lowerTsModule, verifyTsModuleWithBayleaf } from "../src/verify/ts-dafny"
import { sourceWitness } from "../src/verify/ts-dafny/contract-findings"
import type { IrExpr } from "../src/verify/ts-dafny/types"

const verify = async (source: string, name: string) => verifyTsModuleWithBayleaf(source, { filePath: `${name}.ts`, resolveImports: false, timeoutMs: 15_000 })

const labeled = String.raw`
function mark(stop: boolean): boolean {
  //@ ensures \result === stop
  let marked = false
  finished: {
    if (stop) {
      marked = true
      break finished
    }
    marked = false
  }
  return marked
}
`

const nested = String.raw`
function last(): boolean {
  //@ ensures \result
  let seen = false
  //@ invariant 0 <= i && i <= 2
  outer: retry: for (let i = 0; i < 2; i++) {
    //@ invariant seen === (i === 2)
    for (let j = 0; j < 1; j++) {
      //@ invariant j === 0
      if (i === 0) continue outer
      break
    }
    seen = true
  }
  return seen
}
`

const wide = String.raw`
function route(key: string, stop: boolean): number {
  //@ requires key === "a" || key === "d" || key === "none"
  //@ ensures key === "a" ==> \result === (stop ? 7 : 18)
  //@ ensures key === "d" ==> \result === (stop ? 0 : 11)
  //@ ensures key === "none" ==> \result === (stop ? 4 : 15)
  let total = 0
  switch (key) {
    case "a": total += 1
    case "b": total += 2
    default: total += 4
    case "d": if (stop) break; total += 1
    case "e": total += 1
    case "f": total += 1
    case "g": total += 1
    case "h": total += 1
    case "i": total += 1
    case "j": total += 1
    case "k": total += 1
    case "l": total += 1
    case "m": total += 1
    case "n": total += 1
  }
  return total
}
`

const ordered = String.raw`
function select(): number {
  //@ ensures \result === 10
  let observed = 0
  switch (observed++) {
    default: return 99
    case observed++: return 88
    case (observed = 0): observed += 10
    case observed++: return observed
  }
  return 77
}
`

const run = async (source: string, name: string, ...args: unknown[]): Promise<unknown> => {
  const js = await ts.transpileModule(source, "sample.ts", { target: ts.ScriptTarget.ESNext })
  return new Function("args", `${js}\nreturn ${name}(...args)`)(args)
}

describe("imperative contract transfers", () => {
  it("proves a labeled block and refutes a changed target path", async () => {
    const good = await verify(labeled, "label_block")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["mark"])
    expect(good.receipt).toMatchObject({ ruleId: "ts-dafny/contract", engine: "bayleaf", status: "verified" })
    expect(good.receipt?.assertionCount).toBeGreaterThan(0)

    const source = labeled.replace("break finished", "marked = false; break finished").replaceAll("finished", "done")
    const bad = await verify(source, "label_block_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "mark", bindings: "stop = true, result = false", replayed: true })
    expect(await run(source, "mark", true)).toBe(false)
  })

  it("continues the named outer loop through its own step", async () => {
    const good = await verify(nested, "outer_step")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["last"])
    expect(good.receipt?.assertionCount).toBeGreaterThan(0)
    expect(good.dfySource).toContain("spContinue")

    const alternate = nested
      .replace("continue outer", "continue retry")
      .replace("let j = 0; j < 1; j++", "let pass = 0; pass < 1; pass++")
      .replace("invariant j === 0", "invariant pass === 0")
    expect((await verify(alternate, "outer_step_renamed")).status).toBe("verified")

    const source = nested.replace("//@ ensures \\result", "//@ ensures !\\result")
    const bad = await verify(source, "outer_step_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "last", bindings: "result = true", replayed: true })
    expect(await run(source, "last")).toBe(true)
  })

  it("breaks through a nested switch and loop without executing either step", async () => {
    const source = String.raw`
      function stopEarly(flag: boolean): boolean {
        //@ ensures !\result
        let stepped = false
        done: for (let i = 0; i < 1; i++, stepped = true) {
          //@ invariant i === 0
          //@ invariant !stepped
          for (let j = 0; j < 1; j++, stepped = true) {
            //@ invariant j === 0
            //@ invariant !stepped
            switch (flag) {
              case true: break done
              default: break done
            }
          }
        }
        return stepped
      }
    `
    const good = await verify(source, "nested_break")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["stopEarly"])
    expect(await run(source, "stopEarly", true)).toBe(false)

    const modified = source.replace("case true: break done", "case true: break")
    const bad = await verify(modified, "nested_break_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "stopEarly", bindings: "flag = true", replayed: true }))
    expect(await run(modified, "stopEarly", true)).toBe(true)
  })

  it("tests the do-while guard after a continue and skips it after break", async () => {
    const source = String.raw`
      function once(skip: boolean): boolean {
        //@ ensures !\result
        let reached = false
        repeat: do {
          //@ decreases 0
          //@ invariant !reached
          for (let count = 0; count < 1; count++) {
            //@ invariant count === 0
            if (skip) continue repeat
            break repeat
          }
          reached = true
        } while (false)
        return reached
      }
    `
    const good = await verify(source, "do_transfer")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["once"])
    expect(await run(source, "once", true)).toBe(false)
    expect(await run(source, "once", false)).toBe(false)
  })

  it("evaluates an effectful do-while guard only after the first body and a continued iteration", async () => {
    const source = String.raw`
      interface Cell { visited: boolean }
      function poll(cell: Cell): boolean { cell.visited = true; return false }
      function runGuard(advance: boolean, cell: Cell): boolean {
        //@ requires !cell.visited
        //@ ensures \result === advance
        dispatch: do {
          //@ invariant !cell.visited
          //@ invariant advance
          //@ decreases 0
          for (let ready = true; ready; ready = false) {
            //@ invariant ready
            //@ decreases 0
            switch (advance) {
              case true: continue dispatch
              default: break dispatch
            }
          }
        } while (poll(cell))
        return cell.visited
      }
    `
    const good = await verify(source, "do_effectful_guard")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["runGuard"])
    expect(await run(source, "runGuard", false, { visited: false })).toBe(false)
    expect(await run(source, "runGuard", true, { visited: false })).toBe(true)
    const modified = source.replace("case true: continue dispatch", "case true: break dispatch")
    const bad = await verify(modified, "do_effectful_guard_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "runGuard", bindings: 'advance = true, cell = {"visited": false}, result = false', replayed: true })
    expect(await run(modified, "runGuard", true, { visited: false })).toBe(false)
  })

  it("uses one body per clause across a middle default and conditional break", async () => {
    const good = await verify(wide, "wide_switch")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["route"])
    expect(good.receipt?.assertionCount).toBeGreaterThan(0)
    expect(good.dfySource?.match(/total := \(total \+ 1\);/g)).toHaveLength(12)

    const source = wide.replace("if (stop) break", "if (!stop) break")
    const bad = await verify(source, "wide_switch_bad")
    expect(bad.status).toBe("sat")
    const witness = bad.counterexamples.find((example) => example.replayed)
    expect(witness).toMatchObject({ functionName: "route", replayed: true })
    const match = witness?.bindings?.match(/key = "([^"]+)", stop = (true|false), result = (\d+)/)
    expect(match).toBeDefined()
    expect(await run(source, "route", match?.[1], match?.[2] === "true")).toBe(Number(match?.[3]))
  })

  it("snapshots the switch value and evaluates only selectors before a match", async () => {
    const good = await verify(ordered, "ordered_switch")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["select"])
    expect(await run(ordered, "select")).toBe(10)

    const source = ordered.replace("observed += 10", "observed += 11")
    const bad = await verify(source, "ordered_switch_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "select", bindings: "result = 11", replayed: true })
    expect(await run(source, "select")).toBe(11)
  })

  it("uses strict identity for equal-shaped records in a switch", async () => {
    const source = String.raw`
      interface Cell { visible: boolean }
      function same(left: Cell, right: Cell): boolean {
        //@ ensures \result === (left === right)
        switch (left) {
          case right: return true
          default: return false
        }
      }
    `
    const good = await verify(source, "switch_identity")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["same"])
    const cell = { visible: true }
    expect(await run(source, "same", cell, cell)).toBe(true)
    expect(await run(source, "same", cell, { visible: true })).toBe(false)
  })

  it("preserves the Float64 case comparison for NaN and signed zero", async () => {
    const source = String.raw`
      function classifies(input: number): boolean {
        //@ ensures \result === (input === 0)
        switch (input) {
          case NaN: return true
          case -0: return true
          default: return false
        }
      }
    `
    const good = await verify(source, "switch_float")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["classifies"])
    expect(good.receipt?.assertionCount).toBeGreaterThan(0)
    const changed = source.replace("case -0: return true", "case -0: return false")
    const bad = await verify(changed, "switch_float_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples.find((example) => example.replayed)).toMatchObject({ functionName: "classifies", replayed: true })
    expect(await run(source, "classifies", NaN)).toBe(false)
    expect(await run(changed, "classifies", -0)).toBe(false)
  })

  it("keeps an unsupported statement out of the proved set alongside a proved sibling", async () => {
    const source =
      labeled +
      String.raw`
      function needDebugger(ok: boolean): boolean {
        //@ ensures \result === ok
        boundary: { debugger; break boundary }
        return ok
      }
    `
    const result = await verify(source, "unknown_statement")
    expect(result.status).toBe("unknown")
    expect(result.verifiedFunctions).toEqual(["mark"])
    expect(result.findings).toContainEqual(expect.objectContaining({ functionName: "needDebugger", severity: "inconclusive", message: expect.stringContaining("debugger") }))
    expect(result.receipt).toBeUndefined()
  })

  it("waits for finally before completing a break or returning a saved value", async () => {
    const source = String.raw`
      function finish(skip: boolean): boolean {
        //@ ensures \result === skip
        let value = false
        done: {
          try {
            if (skip) break done
            return value
          } finally {
            value = true
          }
        }
        return value
      }
    `
    expect(await run(source, "finish", true)).toBe(true)
    expect(await run(source, "finish", false)).toBe(false)
    const good = await verify(source, "finally_transfer")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["finish"])
    const modified = source.replace("value = true", "value = false")
    const bad = await verify(modified, "finally_transfer_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples[0]).toMatchObject({ functionName: "finish", bindings: "skip = true, result = false", replayed: true })
    expect(await run(modified, "finish", true)).toBe(false)
  })

  it("compares each call result with the value captured before selector effects", async () => {
    const source = String.raw`
      interface Box { flag: boolean }
      function flip(box: Box): boolean { box.flag = !box.flag; return box.flag }
      function select(box: Box): boolean {
        //@ ensures \result
        switch (box.flag) {
          default: return false
          case flip(box): return false
          case flip(box): return true
          case flip(box): return false
        }
      }
    `
    const good = await verify(source, "selector_calls")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["select"])
    expect(await run(source, "select", { flag: false })).toBe(true)
    expect(await run(source, "select", { flag: true })).toBe(true)
  })

  it("shares a lexical binding only after the declaring case has run", async () => {
    const source = String.raw`
      function readRoute(choice: "init" | "skip"): boolean {
        //@ ensures \result === (choice === "init")
        switch (choice) {
          case "init": const saved = true
          case "skip": return choice === "init" && saved
        }
      }
    `
    const good = await verify(source, "case_binding")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["readRoute"])
    expect(await run(source, "readRoute", "init")).toBe(true)
    expect(await run(source, "readRoute", "skip")).toBe(false)

    const unguarded = source.replace('choice === "init" && saved', 'typeof saved === "boolean"')
    const bad = await verify(unguarded, "case_binding_before_init")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "readRoute", bindings: 'choice = "skip"', replayed: true }))
    await expect(async () => await run(unguarded, "readRoute", "skip")).rejects.toThrow(ReferenceError)

    const nullish = source.replace('choice === "init" && saved', "saved !== null")
    const nullishResult = await verify(nullish, "case_binding_nullish_before_init")
    expect(nullishResult.status).toBe("sat")
    expect(nullishResult.counterexamples).toContainEqual(expect.objectContaining({ functionName: "readRoute", bindings: 'choice = "skip"', replayed: true }))
    await expect(async () => await run(nullish, "readRoute", "skip")).rejects.toThrow(ReferenceError)
  })

  it("keeps the discriminant outside the switch lexical scope and selectors inside it", async () => {
    const source = String.raw`
      function dispatch(mode: string): boolean {
        //@ requires mode === "start"
        //@ ensures \result
        switch (mode) {
          case "start":
            const mode = "next"
            return mode === "next"
          case mode: return false
          default: return false
        }
      }
    `
    const good = await verify(source, "case_binding_scope")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["dispatch"])
    expect(await run(source, "dispatch", "start")).toBe(true)
    const modified = source.replace('requires mode === "start"', 'requires mode === "next"')
    const bad = await verify(modified, "case_binding_scope_bad")
    expect(bad.status).toBe("sat")
    expect(bad.counterexamples).toContainEqual(expect.objectContaining({ functionName: "dispatch", bindings: 'mode = "next"', replayed: true }))
    await expect(async () => await run(modified, "dispatch", "next")).rejects.toThrow(ReferenceError)
  })

  it("does not redirect a shadowed assignment to a shared slot", async () => {
    const source = String.raw`
      function shadow(entry: "init" | "skip"): boolean {
        //@ ensures \result === (entry === "init")
        switch (entry) {
          case "init": let memo = true
          case "skip":
            if (entry === "init") {
              { memo = false; let memo = true }
              return memo
            }
            return false
        }
      }
    `
    const result = await verify(source, "shadowed_switch_write")
    expect(result.status).toBe("unknown")
    expect(result.verifiedFunctions).toEqual([])
    expect(result.findings).toContainEqual(
      expect.objectContaining({ functionName: "shadow", severity: "inconclusive", message: expect.stringContaining("shadows the switch local") })
    )
    await expect(async () => await run(source, "shadow", "init")).rejects.toThrow(ReferenceError)
  })

  it("resumes a labeled array iterator and leaves it without doing another step on break", async () => {
    const source = String.raw`
      function traverse(items: boolean[]): boolean {
        //@ ensures \result
        let clean = true
        search: for (const item of items) {
          //@ invariant clean
          for (let i = 0; i < 1; i++) {
            //@ invariant i === 0
            if (item) continue search
            break search
          }
          clean = false
        }
        return clean
      }
    `
    const good = await verify(source, "iterator_transfers")
    expect(good.status).toBe("verified")
    expect(good.verifiedFunctions).toEqual(["traverse"])
    expect(await run(source, "traverse", [true, false])).toBe(true)
  })

  it("does not report a proof when Bayleaf is unavailable or interrupted", async () => {
    const unavailable = await verifyTsModuleWithBayleaf(labeled, {
      filePath: "unavailable_transfer.ts",
      resolveImports: false,
      backend: "native",
      bayleafPath: "/nonexistent-screenproof-bayleaf",
    })
    expect(unavailable.status).toBe("unavailable")
    expect(unavailable.verifiedFunctions).toEqual([])
    expect(unavailable.receipt).toBeUndefined()
    const interrupted = await verifyTsModuleWithBayleaf(labeled, {
      filePath: "interrupted_transfer.ts",
      resolveImports: false,
      backend: "native",
      signal: AbortSignal.abort(),
    })
    expect(interrupted.status).toBe("timeout")
    expect(interrupted.verifiedFunctions).toEqual([])
    expect(interrupted.receipt).toBeUndefined()
  })

  it("does not use a failed binding check as a source feasibility witness", async () => {
    const source = "function entered(): boolean { return true }"
    const mod = await lowerTsModule(ts, await parseSource("requires_binding.ts", source))
    const fn = mod.sourceFunctions!.get("entered")!
    const checked = (value: boolean): IrExpr => ({
      kind: "let",
      name: "checked",
      value: { kind: "bool", value: true },
      checks: [{ kind: "bool", value }],
      body: { kind: "var", name: "checked" },
    })
    const witness = async (value: boolean) => {
      const variant = { ...fn, requires: [checked(value)] }
      return await sourceWitness({ ...mod, sourceFunctions: new Map([[fn.dafnyName, variant]]) }, variant)
    }
    expect(await witness(true)).toEqual([])
    expect(await witness(false)).toBeUndefined()
  })
})
