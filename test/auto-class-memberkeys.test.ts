import { describe, expect, test } from "bun:test"
import { runAutoProofs, type AutoProofOptions } from "../src/verify/auto-proof"
import { createVcCache } from "../src/verify/cache"

const rule = "ts/div-by-zero"
const verify = async (files: Record<string, string>, opts: AutoProofOptions = {}) =>
  runAutoProofs(
    Object.entries(files).map(([name, code]) => ({ path: `src/${name}.ts`, code })),
    { cache: createVcCache({ maxMemoryEntries: 128 }), enabledRuleIds: new Set([rule]), smtTimeoutMs: 3000, ...opts }
  )

const replay = async <T>(source: string): Promise<T> => {
  const js = new Bun.Transpiler({ loader: "ts" }).transformSync(source)
  return (await import(`data:text/javascript;base64,${Buffer.from(js).toString("base64")}`)) as T
}

describe("computed class property keys", () => {
  test("carries both registry and fresh symbol identities through member reads, writes, and calls", async () => {
    const source = `export function run(bad: boolean){
  const intern = Symbol.for;
  const first = Symbol("rate"), second = Symbol("rate"), shared = intern("rate");
  class Ledger {
    #n = 9;
    get [first](){return this.#n;}
    set [first](n: number){this.#n = n;}
    [second](){return 7;}
    [shared](){return this[second]();}
    ["Symbol(rate)"](){return 3;}
  }
  const item = new Ledger();
  item[first] = item[intern("rate")]() + item["Symbol(rate)"]();
  return 1 / (item[first] - (bad ? 10 : 9));
}`
    const safe = source.replace("bad ? 10 : 9", "bad ? 8 : 9")
    const renamed = safe.replaceAll("first", "readKey").replaceAll("second", "callKey").replaceAll("Ledger", "Wallet")
    const actual = await replay<{ run: (bad: boolean) => number }>(source)
    expect(actual.run(false)).toBe(1)
    expect(actual.run(true)).toBe(Infinity)

    const result = await verify({ source, safe, renamed })
    expect(result.findings).toEqual([
      expect.objectContaining({ location: "src/source.ts:14", code: rule, severity: "error", level: "smt-proved", counterexample: "bad = true, divisor = 0" }),
    ])
    expect(result.proved).toEqual([
      expect.objectContaining({ subject: "src/safe.ts:14", ruleId: rule, level: "static-ir-proved" }),
      expect.objectContaining({ subject: "src/renamed.ts:14", ruleId: rule, level: "static-ir-proved" }),
    ])
  })

  test("keeps imported namespaces and registry keys across module initialization joins", async () => {
    const bindings = `export const text = "open";
export const registry = Symbol.for("diagnostic");
export const iterator = Symbol.iterator;`
    const entry = `import * as api from "./bindings";
import { registry } from "./bindings";
declare function ambient(): boolean;
if(ambient()) Number(api.text);
if(ambient()) Symbol.keyFor(api.registry);
if(ambient()) typeof api.iterator;
class Provider {
  [api.text](){return 5;}
  [registry](){return 7;}
  [api.iterator](){return 11;}
}
const provider = new Provider();
export function check(){return 1/(provider.open()+provider[Symbol.for("diagnostic")]()+provider[Symbol.iterator]());}`
    const result = await verify({ bindings, entry }, { onlyFiles: new Set(["src/entry.ts"]) })
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/entry.ts:13", ruleId: rule, level: "static-ir-proved" })])
  })

  test("executes the key expression and ToPrimitive hook before static initialization", async () => {
    const source = `export function main(bad:boolean){
  const effects = { step: 0 };
  const key = { [Symbol.toPrimitive](hint: string){ effects.step = hint === "string" ? 3 : 4; return Symbol.iterator; } };
  class Program {
    static step = effects.step;
    [(effects.step = 2, key as any)](){return 1;}
  }
  return 1/(Program.step + new Program()[Symbol.iterator]() - (bad ? 4 : 3));
}`
    const actual = await replay<{ main: (bad: boolean) => number }>(source)
    expect(actual.main(false)).toBe(1)
    expect(actual.main(true)).toBe(Infinity)
    const result = await verify({ source, safe: source.replace("bad ? 4 : 3", "bad ? 2 : 3") })
    expect(result.findings).toEqual([expect.objectContaining({ location: "src/source.ts:8", severity: "error", level: "smt-proved", counterexample: "bad = true, divisor = 0" })])
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/safe.ts:8", level: "static-ir-proved" })])
  })

  test("keeps unresolved property layouts local while retaining instance initializer effects", async () => {
    const source = `declare function ambient(): boolean;
const key = \`key\${Boolean(ambient())}\`;
const effects = { count: 1 };
class Panel { [key] = (effects.count = 3, 0); }
const panel = new Panel();
export function independent(n:number){return n === 0 ? 0 : 1/n;}
export function effect(){return 1/effects.count;}
export function depends(){return 1/(panel as any).keyfalse;}`
    const result = await verify({ source })
    expect(result.findings).toEqual([
      expect.objectContaining({
        location: "src/source.ts:8",
        code: rule,
        severity: "inconclusive",
        message: expect.stringContaining("class has an unresolved computed member key"),
      }),
    ])
    expect(result.proved).toEqual([
      expect.objectContaining({ subject: "src/source.ts:6", level: "smt-proved" }),
      expect.objectContaining({ subject: "src/source.ts:7", level: "static-ir-proved", property: expect.stringContaining("effects.count !== 0") }),
    ])
  })

  test("retains a genuine SMT dependency through a well-known symbol member", async () => {
    const source = `export function use(n:number){
  class Panel { [Symbol.iterator](){return n;} }
  const value = new Panel()[Symbol.iterator]();
  return Number.isFinite(value) && Math.abs(value) >= 0.5 ? 1/value : 0;
}`
    const checked = await verify({ source })
    expect(checked.findings).toEqual([])
    expect(checked.proved).toEqual([expect.objectContaining({ subject: "src/source.ts:4", level: "smt-proved", detail: expect.stringContaining("QF_FP") })])
    const skipped = await verify({ source }, { skipSmt: true })
    expect(skipped.proved).toEqual([])
    expect(skipped.findings).toEqual([])
    expect(skipped.trustBoundary).toContainEqual(expect.objectContaining({ surface: expect.stringContaining(`${rule}@src/source.ts:4`), reason: "SMT was skipped" }))
  })

  test("can prove an independent function with incomplete startup and keeps the class dependency open", async () => {
    const api = `declare function external(): any;
class Pending extends external() {}
const data = new Pending();
const safe = (n:number) => Number.isFinite(n) && Math.abs(n) >= 0.5;
export const check = (n:number) => safe(n) ? 1/n : 0;
export const depends = () => 1/(data as any).amount;
export const maybeUnsafe = () => 1/0;`
    const result = await verify({ api })
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/api.ts:5", level: "smt-proved", detail: expect.stringContaining("QF_FP") })])
    expect(result.findings).toEqual([
      expect.objectContaining({ location: "src/api.ts:6", severity: "inconclusive", message: expect.stringContaining("module initialization is unresolved for data") }),
      expect.objectContaining({ location: "src/api.ts:7", severity: "inconclusive", message: expect.stringContaining("without a reachable replay") }),
    ])
  })

  test("preserves own symbol keys in copies and reflection and dispatches a custom instance test", async () => {
    const source = `export function main(){
  const key = Symbol("same");
  class Entry {
    static [Symbol.hasInstance](value:{accept:boolean}){return value.accept;}
    [key] = 5;
    ["Symbol(same)"] = 2;
  }
  const item = new Entry();
  const spread = {...item};
  const symbols = Object.getOwnPropertySymbols(item);
  const keys = Object.keys(item);
  const you = {accept: true} instanceof Entry;
  return 1/(you && symbols[0] === key && keys[0] === "Symbol(same)" ? spread[key] + spread["Symbol(same)"] : 0);
}`
    const actual = await replay<{ main: () => number }>(source)
    expect(actual.main()).toBe(1 / 7)
    const result = await verify({ source })
    expect(result.findings).toEqual([])
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/source.ts:13", level: "static-ir-proved" })])
  })

  test("retains effects of unresolved public accessors and aliases in instance fields", async () => {
    const source = `declare function ambient(): boolean;
const key = \`member\${Boolean(ambient())}\`;
const exportedStore = { value: 2 };
let captured = 3;
export class Entry {
  [key] = exportedStore;
  get [\`get\${key}\`](){captured = 0; return 1;}
}
export const direct = () => 1/exportedStore.value;
export const closure = () => 1/captured;
export const independent = () => 1/2;`
    const result = await verify({ source })
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/source.ts:11", level: "static-ir-proved" })])
    expect(result.findings).toEqual([
      expect.objectContaining({ location: "src/source.ts:9", code: rule, severity: "inconclusive" }),
      expect.objectContaining({ location: "src/source.ts:10", code: rule, severity: "inconclusive" }),
    ])
    expect(result.trustBoundary).toContainEqual(
      expect.objectContaining({ surface: expect.stringContaining("auto-proof:class@src/source.ts:5"), reason: "class has an unresolved computed member key" })
    )
  })

  test("keeps an abstract symbol key separate from all string keys", async () => {
    const source = `export function input(key:symbol){
  class Entry {
    [key](){return 0;}
    stable(){return 2;}
  }
  return 1/new Entry().stable();
}
export function registry(name:string){
  const key = Symbol.for(name);
  class Entry {
    [key](){return 0;}
    stable(){return 2;}
  }
  return 1/(new Entry().stable() + new Entry()[Symbol.for(name)]());
}
export function lookup(key:symbol, other:symbol){
  class Entry { [key](){return 0;} }
  return 1/new Entry()[other]();
}`
    const actual = await replay<{ input: (key: symbol) => number; registry: (name: string) => number }>(source)
    expect(actual.input(Symbol("stable"))).toBe(1 / 2)
    expect(actual.registry("stable")).toBe(1 / 2)
    const result = await verify({ source })
    expect(result.proved).toEqual([
      expect.objectContaining({ subject: "src/source.ts:6", level: "static-ir-proved" }),
      expect.objectContaining({ subject: "src/source.ts:14", level: "static-ir-proved" }),
    ])
    expect(result.findings).toEqual([
      expect.objectContaining({ location: "src/source.ts:18", code: rule, severity: "inconclusive", message: expect.stringContaining("unresolved method key") }),
    ])
  })

  test("keeps namespace re-exports live and propagates effects if a namespace escapes", async () => {
    const keys = `export const key = Symbol.for("property read");
let rate = 2;
export const set = (n:number) => {rate=n;};
export const current = () => rate;`
    const relay = `export * as names from "./keys";`
    const entry = `import { names } from "./relay";
declare function opaque(ns:unknown): void;
export function check(){
  names.set(2);
  class Entry { [names.key](){return names.current();} }
  return 1/new Entry()[Symbol.for("property read")]();
}
export function escapes(){
  names.set(2);
  opaque(names);
  return 1/names.current();
}`
    const result = await verify({ keys, relay, entry }, { onlyFiles: new Set(["src/entry.ts"]) })
    expect(result.proved).toEqual([expect.objectContaining({ subject: "src/entry.ts:6", level: "static-ir-proved" })])
    expect(result.findings).toEqual([expect.objectContaining({ location: "src/entry.ts:11", code: rule, severity: "inconclusive" })])
  })
})
