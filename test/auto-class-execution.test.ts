import { describe, expect, test } from "bun:test"
import { runAutoProofs, type AutoProofOptions, type AutoProofRuleId } from "../src/verify/auto-proof"
import { createVcCache } from "../src/verify/cache"

const division = "ts/div-by-zero"
const bounds = "ts/bounds-out-of-range"
const run = async (cases: Record<string, string>, codes: readonly AutoProofRuleId[] = [division, bounds], opts: AutoProofOptions = {}) =>
  runAutoProofs(
    Object.entries(cases).map(([path, code]) => ({ path: `src/${path}.ts`, code })),
    { cache: createVcCache({ maxMemoryEntries: 128 }), enabledRuleIds: new Set(codes), smtTimeoutMs: 3000, ...opts }
  )
const replay = async <T>(source: string): Promise<T> => {
  const js = new Bun.Transpiler({ loader: "ts" }).transformSync(source)
  return (await import(`data:text/javascript;base64,${Buffer.from(js).toString("base64")}`)) as T
}

describe("class allocation and dispatch", () => {
  test("uses constructor reachability and only calls a hidden index method through its public entry", async () => {
    const safe = `export class Heap {
  #items = [9];
  private read(i: number){ return this.#items[i]; }
  first(){ return this.read(0); }
}`
    const renamed = safe.replaceAll("Heap", "Ledger").replaceAll("items", "slots").replaceAll("read", "lookup").replaceAll("first", "head")
    const unsafe = safe.replace("first(){ return this.read(0); }", "first(offset: boolean){ return this.read(offset ? 1 : 0); }")
    const result = await run({ safe, renamed, unsafe }, [bounds])
    expect(result.proved).toEqual([
      expect.objectContaining({ ruleId: bounds, subject: "src/safe.ts:3", level: "static-ir-proved" }),
      expect.objectContaining({ ruleId: bounds, subject: "src/renamed.ts:3", level: "static-ir-proved" }),
    ])
    expect(result.findings).toEqual([
      expect.objectContaining({
        location: "src/unsafe.ts:3",
        column: 35,
        code: bounds,
        severity: "error",
        level: "smt-proved",
        counterexample: expect.stringContaining("Heap.first.offset = true, index = 1"),
        meta: expect.objectContaining({ logic: "QF_FP", queryDigest: expect.stringMatching(/^sp1-[a-f0-9]+$/) }),
      }),
    ])
    const actual = await replay<{ Heap: new () => { first: (offset: boolean) => number | undefined } }>(unsafe)
    expect(new actual.Heap().first(false)).toBe(9)
    expect(new actual.Heap().first(true)).toBeUndefined()
  })

  test("permits absence at a declared optional method result and still checks later demanding uses", async () => {
    const source = `export class Heap {
  #items: number[] = [];
  peek(): number | undefined { return this.#items[0]; }
}`
    const bad = source + "\nexport function consume(){return new Heap().peek()! + 1;}"
    const actual = await replay<{ Heap: new () => { peek: () => number | undefined } }>(source)
    expect(new actual.Heap().peek()).toBeUndefined()
    const result = await run({ optional: source, consumed: bad }, [bounds])
    expect(result.proved).toEqual([])
    expect(result.findings).toEqual([
      expect.objectContaining({ location: "src/consumed.ts:3", severity: "error", level: "static-ir-proved", counterexample: expect.stringContaining("index = 0") }),
    ])
  })

  test("evaluates class expressions, property initializers, default arguments, setters, and static state in order", async () => {
    const source = `export function run(bad: boolean){
  const key = "rate";
  const Store = class Ledger {
    static seed = 4;
    static next = this.seed + 1;
    first = Ledger.next;
    #slot = this.first + 1;
    constructor(initial = this.#slot){ this.#slot = initial; }
    get [key](){ return this.#slot; }
    set [key](n: number){ this.#slot = n; }
  };
  const a = new Store(), b = new Store(8), alias = a;
  alias.rate += b.rate;
  if (bad) a.rate = 0;
  return 1 / a.rate;
}`
    const safe = source.replace("if (bad) a.rate = 0;", "if (bad) a.rate = 1;")
    const actual = await replay<{ run: (bad: boolean) => number }>(source)
    expect(actual.run(false)).toBe(1 / 14)
    expect(actual.run(true)).toBe(Infinity)
    const result = await run({ ord: source, control: safe }, [division])
    expect(result.findings).toEqual([expect.objectContaining({ location: "src/ord.ts:15", severity: "error", level: "smt-proved", counterexample: "bad = true, divisor = 0" })])
    expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: division, subject: "src/control.ts:15", level: "static-ir-proved" }))
  })

  test("keeps factory captures, ordinary and private fields, and method identity distinct per class allocation", async () => {
    const source = `export function run(){
  function make(n:number){ return class { #value = n; ["#value"] = 0; get value(){return this.#value;} read(){return this.#value;} }; }
  const A = make(4), B = make(2);
  const a = new A(), other = new A(), b = new B();
  return 1 / (a.value - b.value + (a !== other && a.read === other.read && a.read !== b.read ? 1 : -2));
}`
    const actual = await replay<{ run: () => number }>(source)
    expect(actual.run()).toBe(1 / 3)
    const result = await run({ captures: source }, [division])
    expect(result.findings).toEqual([])
    expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: division, subject: "src/captures.ts:5", level: "static-ir-proved" }))
  })

  test("uses the home class of each delayed expression and the active constructor alias", async () => {
    const source = `export function build(){
  const Cell = class {
    initial=2;
    read(){ return this.initial + (this instanceof Cell && Cell.name === "Cell" ? 1 : -2); }
  };
  const Alias = Cell;
  return 1 / new Alias().read();
}`
    const actual = await replay<{ build: () => number }>(source)
    expect(actual.build()).toBe(1 / 3)
    const result = await run({ lexical: source }, [division])
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/lexical.ts:7", level: "static-ir-proved" })])
  })

  test("loads a default class through both imported bindings and evaluates symbolic constructor spreads", async () => {
    const options = `export default class {
  constructor(readonly value = 2, ...readonlyRest: number[]){ this.value += readonlyRest.length; }
}`
    const entry = `import Plain from "./options"; import * as APIs from "./options";
export function check(values:number[]){
  const first = new Plain(2), alternate = new APIs.default(3);
  const spread = new Plain(2, ...values);
  return 1 / (first.value + alternate.value + spread.value);
}`
    const result = await run({ entry, options }, [division], { onlyFiles: new Set(["src/entry.ts"]) })
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/entry.ts:5", ruleId: division, level: "smt-proved" })])
  })

  test("lowers actual class-field writes on both loop continuations", async () => {
    const source = `export class Counter {
  #remaining = 1;
  run(advance:boolean){
    while (this.#remaining > 0) {
      if (advance) this.#remaining--;
    }
  }
}`
    const safe = source.replace("if (advance) this.#remaining--;", "if (advance) this.#remaining--; else this.#remaining--;")
    const loop = "ts/non-termination"
    const result = await run({ retains: source, decreases: safe }, [loop])
    expect(result.findings).toEqual([
      expect.objectContaining({
        location: "src/retains.ts:4",
        severity: "error",
        code: loop,
        level: "smt-proved",
        counterexample: expect.stringContaining("Counter.run.advance = false"),
      }),
    ])
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/decreases.ts:4", ruleId: loop, level: "static-ir-proved" })])
  })

  test("accounts for prior public writes, escaped array aliases, and separate singleton calls", async () => {
    const source = `export class Path {
  #entries = [7];
  data(){ return this.#entries; }
  first(){ return this.#entries[0]; }
}
class Counter {
  #value = 1;
  next(){ this.#value = 0; }
  get value(){ return this.#value; }
}
const shared = new Counter();
export function step(){ shared.next(); }
export function read(){ return 1 / shared.value; }`
    const actual = await replay<{ Path: new () => { data: () => number[]; first: () => number | undefined }; step: () => void; read: () => number }>(source)
    expect(actual.read()).toBe(1)
    actual.step()
    expect(actual.read()).toBe(Infinity)
    const path = new actual.Path()
    path.data().length = 0
    expect(path.first()).toBeUndefined()
    const result = await run({ history: source })
    expect(result.findings).toContainEqual(expect.objectContaining({ location: "src/history.ts:13", code: division, severity: "error", level: "static-ir-proved" }))
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        location: "src/history.ts:4",
        code: bounds,
        severity: "error",
        level: "static-ir-proved",
        counterexample: expect.stringContaining("caller set data().length = 0"),
      })
    )
    expect(result.proved.some((p) => ["src/history.ts:4", "src/history.ts:13"].includes(p.subject))).toBe(false)
  })

  test("keeps nonzero class state through public conditional updates and sees writes to module captures", async () => {
    const source = `let shared = 2;
export class Dial {
  #rate=1;
  set(n:number){ this.#rate = n === 0 ? 1 : n; }
  divide(){ return 1 / this.#rate; }
  captured(){ return 1 / shared; }
}
export function reset(){ shared = 0; }`
    const unsafe = source.replace("this.#rate = n === 0 ? 1 : n;", "this.#rate = n;")
    const result = await run({ state: source, unbounded: unsafe }, [division])
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/state.ts:5", level: "smt-proved" })])
    expect(result.findings).toEqual([
      expect.objectContaining({ location: "src/state.ts:6", severity: "error", level: "static-ir-proved" }),
      expect.objectContaining({ location: "src/unbounded.ts:5", severity: "error", level: "smt-proved", counterexample: expect.stringContaining("Dial.set.n = 0") }),
      expect.objectContaining({ location: "src/unbounded.ts:6", severity: "error", level: "static-ir-proved" }),
    ])
    const actual = await replay<{ Dial: new () => { divide: () => number; set: (n: number) => void; captured: () => number }; reset: () => void }>(source)
    const dial = new actual.Dial()
    dial.set(0)
    expect(dial.divide()).toBe(1)
    dial.set(4)
    expect(dial.divide()).toBe(0.25)
    expect(dial.captured()).toBe(0.5)
    actual.reset()
    expect(dial.captured()).toBe(Infinity)
  })

  test("runs eager static effects even when instance inheritance is open", async () => {
    const source = `let n = 4;
export class Child extends class {} { static { n = 0; } }
export function divide(){ return 1 / n; }`
    const actual = await replay<{ divide: () => number }>(source)
    expect(actual.divide()).toBe(Infinity)
    const result = await run({ eager: source }, [division])
    expect(result.findings).toEqual([expect.objectContaining({ location: "src/eager.ts:3", severity: "error", level: "static-ir-proved" })])
    expect(result.trustBoundary).toContainEqual(expect.objectContaining({ reason: "class inheritance is unmodelled" }))
  })

  test("feeds writes from an escaped bound closure back into the receiver history", async () => {
    const source = `export class Dial {
  #rate = 2;
  later(n: number){ return () => { this.#rate = n; }; }
  divide(){ return 1 / this.#rate; }
}`
    const actual = await replay<{ Dial: new () => { later: (n: number) => () => void; divide: () => number } }>(source)
    const obj = new actual.Dial()
    obj.later(0)()
    expect(obj.divide()).toBe(Infinity)
    const result = await run({ closures: source }, [division])
    expect(result.proved).toEqual([])
    expect(result.findings).toEqual([
      expect.objectContaining({
        location: "src/closures.ts:4",
        severity: "error",
        level: "smt-proved",
        counterexample: expect.stringContaining("Dial.later.n = 0"),
      }),
    ])
  })

  test("finds class instances returned through an array snapshot or a Map entry", async () => {
    const source = `export function factory(){
  class Meter { read(n:number){ return 1 / n; } }
  const meter = new Meter();
  meter.read(2);
  return [meter].slice();
}`
    const keyed = source.replace("[meter].slice()", "new Map([[1, meter]])")
    const result = await run({ snapshot: source, keyed }, [division])
    expect(result.proved).toEqual([])
    expect(result.findings).toEqual([
      expect.objectContaining({ location: "src/snapshot.ts:2", severity: "error", level: "smt-proved", counterexample: expect.stringContaining("Meter.read.n = 0") }),
      expect.objectContaining({ location: "src/keyed.ts:2", severity: "error", level: "smt-proved", counterexample: expect.stringContaining("Meter.read.n = 0") }),
    ])
  })

  test("leaves inheritance and lost subclass dispatch open, even with a passing sibling", async () => {
    const source = `class Base {
  protected value(){ return 1; }
  public divide(){ return 1 / this.value(); }
}
export class Derived extends Base {
  unsafe(){ return 1 / 0; }
}
export class Open {
  protected value(){ return 1; }
  divide(){ return 1 / this.value(); }
}
export function safe(n:number){return n === 0 ? 0 : 1/n;}`
    const result = await run({ inheritance: source }, [division])
    expect(result.findings).toContainEqual(expect.objectContaining({ location: "src/inheritance.ts:6", severity: "inconclusive" }))
    expect(result.findings).toContainEqual(
      expect.objectContaining({
        location: "src/inheritance.ts:10",
        severity: "inconclusive",
        message: expect.stringContaining("unresolved subclass override"),
      })
    )
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/inheritance.ts:12", level: "smt-proved" })])
    expect(result.trustBoundary).toContainEqual(expect.objectContaining({ surface: "auto-proof:class@src/inheritance.ts:5:1", reason: "class inheritance is unmodelled" }))
  })

  test("an unavailable numeric decision cannot become a proof from a grounded sibling", async () => {
    const source = `export function guard(n: number){
  class Meter { constructor(readonly value:number){} }
  const meter = new Meter(n);
  if (meter.value === 0) return 0;
  return 1 / meter.value;
}
export function exact(){class Meter { value=2 }; return 1 / (new Meter()).value;}`
    const solved = await run({ solver: source }, [division])
    expect(solved.proved).toContainEqual(expect.objectContaining({ subject: "src/solver.ts:5", level: "smt-proved" }))
    const skipped = await run({ solver: source }, [division], { skipSmt: true })
    expect(skipped.proved.map((p) => p.subject)).toEqual(["src/solver.ts:7"])
    expect(skipped.trustBoundary).toContainEqual(expect.objectContaining({ surface: expect.stringContaining("src/solver.ts:5:"), reason: "SMT was skipped" }))
  })
})

test("a class expression captures locals separately from module namespace imports", async () => {
  const result = await run(
    {
      library: "export function identity(n:number){return n}",
      capture: `import * as helpers from "./library"
    export function read(){
      const numerator=helpers.identity(10)
      const Local=class { value(){return numerator / helpers.identity(0)} }
      return new Local().value()
    }`,
      control: `import * as helpers from "./library"
    export function read(){
      const value=2
      const Good=class {value(){return 10 / helpers.identity(value)}}
      return new Good().value()
    }`,
    },
    [division]
  )
  expect(result.findings).toContainEqual(expect.objectContaining({ code: division, severity: "error", location: expect.stringContaining("capture.ts") }))
  expect(result.findings.some((f) => f.location.includes("control.ts"))).toBe(false)
  expect(result.proved).toContainEqual(expect.objectContaining({ ruleId: division, subject: expect.stringContaining("control.ts") }))
})

test("module namespace aliases resolve current cells, and imported function calls preserve their receiver", async () => {
  const result = await run(
    {
      dependency: `export let denominator=2
    export function write(n:number){denominator=n}
    export default function read(n:number){return n}
    export function divide(this:{denominator:number}){return this.denominator}`,
      active: `import * as mod from "./dependency"
    export function active(){const alias=mod;alias.write(0);return 1/alias["denominator"]}`,
      detached: `import * as mod from "./dependency"
    export function stored(){mod.write(4);const {denominator}=mod;mod.write(0);return 1/denominator}`,
      linked: `import * as mod from "./dependency"
    export function linked(){mod.write(0);return 1/mod.divide()}`,
      defaulted: `import * as mod from "./dependency"
    export function read(){return 1/mod.default(0)}`,
      shadow: `import * as mod from "./dependency"
    export function read(){const mod={denominator:2};return 1/mod.denominator}`,
      forbidden: `import * as mod from "./dependency"
    export function read(){mod.denominator=0;return 1/mod.denominator}`,
    },
    [division]
  )
  for (const name of ["active", "linked", "defaulted"])
    expect(result.findings, name).toContainEqual(expect.objectContaining({ severity: "error", location: expect.stringContaining(name + ".ts") }))
  for (const name of ["detached", "shadow"])
    expect(result.proved, name).toContainEqual(expect.objectContaining({ ruleId: division, subject: expect.stringContaining(name + ".ts") }))
  expect(result.findings.filter((r) => /forbidden|shadow|detached/.test(r.location))).toEqual([])
})
