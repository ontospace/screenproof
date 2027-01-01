import { describe, expect, test } from "bun:test"
import { angularFrameworkPlugin } from "../src/frameworks/angular/plugin"
import { solidFrameworkPlugin } from "../src/frameworks/solid/plugin"
import { svelteFrameworkPlugin } from "../src/frameworks/svelte/plugin"
import type { FrameworkPlugin } from "../src/frameworks/types"
import { vueFrameworkPlugin } from "../src/frameworks/vue/plugin"
import { verifySignalSource } from "../src/verify/signals/index"

const prove = async (plugin: FrameworkPlugin, path: string, text: string, rules: readonly string[], options: { skipSmt?: boolean; signal?: AbortSignal } = {}) =>
  plugin.verify({
    allProjectPaths: [path],
    codeFiles: [{ path, code: text }],
    tsxFiles: [],
    enabledRuleIds: new Set(rules),
    bayleafBackend: "native",
    timeoutMs: 15_000,
    ...options,
  })

describe("reactive source transitions and path evidence", () => {
  test("Vue source aliases resolve, and a fresh slot value distinguishes snapshots from refs", async () => {
    const rule = "vue/reactive-destructure-loss"
    const init = 'import { reactive as proxy, toRefs as refs } from "vue"; const model = proxy({ n: 0 }); const alias = model;'
    const a = await prove(vueFrameworkPlugin, "view.ts", init + "\nconst { n: snapshot } = alias;", [rule])
    const b = await prove(vueFrameworkPlugin, "view.ts", init + "\nconst { n: connected } = refs(alias);", [rule])
    expect(a.findings).toMatchObject([{ code: rule, severity: "error", level: "smt-proved", location: "view.ts:2" }])
    expect(b.proved).toMatchObject([{ ruleId: rule, level: "smt-proved", property: "view.ts:2 connected" }])
  }, 40_000)

  test("Vue watcher queues compose actual writes and preserve binary64 bailout", async () => {
    const rule = "vue/watch-cycle-divergence"
    const imports = 'import { ref as box, watch as observe } from "vue";'
    const paired = (writes: string) =>
      imports +
      `
const a = box(0), b = box(0);
observe([a,b], () => { if (a.value >= 0) { ${writes} } });
`
    const bad = await prove(vueFrameworkPlugin, "queue.ts", paired("a.value += 0.5;"), [rule])
    const fixed = await prove(vueFrameworkPlugin, "queue.ts", paired("a.value = a.value;"), [rule])
    const cross = await prove(
      vueFrameworkPlugin,
      "queue.ts",
      imports +
        `
const left=box(0),right=box(0);
observe(left,()=>{if(left.value>=0)right.value=right.value+1;});
observe(right,()=>{if(right.value>=0)left.value=left.value+1;});
`,
      [rule]
    )
    const plateau = await prove(
      vueFrameworkPlugin,
      "queue.ts",
      imports +
        `
const x=box(Number.MAX_SAFE_INTEGER+1);
observe(x,()=>{x.value=x.value+1;});
`,
      [rule]
    )
    expect(bad.findings[0]).toMatchObject({ code: rule, level: "bounded-model-checked" })
    expect(bad.findings[0]?.counterexample).toContain("a 0 → 0.5")
    expect(fixed.proved[0]).toMatchObject({ ruleId: rule, level: "model-checked" })
    expect(cross.findings).toHaveLength(2)
    expect(cross.findings[0]?.counterexample).toContain("right 0 → 1")
    expect(cross.findings[0]?.counterexample).toContain("left 0 → 1")
    expect(plateau.proved[0]).toMatchObject({ ruleId: rule, level: "model-checked" })
  })

  test("Vue branch equations reach Z3, replay a fractional witness, and fail closed when interrupted", async () => {
    const rule = "vue/computed-impure-write"
    const specimen = (comparison: string) => `
import { ref, computed as compute } from "vue";
const input = ref(1), stored = ref(false);
compute(() => {
  const samples = input.value;
  if (samples > 0 && samples < ${comparison}) stored.value = true;
  return samples;
});
`
    const unsafe = await prove(vueFrameworkPlugin, "proof.ts", specimen("0.5"), [rule])
    const safe = await prove(vueFrameworkPlugin, "proof.ts", specimen("0"), [rule])
    expect(unsafe.findings[0]).toMatchObject({ code: rule, level: "smt-proved", severity: "error" })
    const sample = Number(unsafe.findings[0]?.counterexample?.match(/input = ([^. ]+(?:\.[0-9e+-]+)?)/)?.[1])
    expect(sample > 0 && sample < 0.5).toBe(true)
    expect(safe.proved[0]).toMatchObject({ ruleId: rule, level: "smt-proved" })
    const skipped = await prove(vueFrameworkPlugin, "proof.ts", specimen("0.5"), [rule], { skipSmt: true })
    const cancelled = await prove(vueFrameworkPlugin, "proof.ts", specimen("0"), [rule], { signal: AbortSignal.abort() })
    for (const result of [skipped, cancelled]) {
      expect(result.findings[0]).toMatchObject({ code: rule, severity: "inconclusive", level: "unverified" })
      expect(result.proved).toEqual([])
    }
  })

  test("Vue async model continues through awaits only on reachable paths and runs cleanup before a newer request", async () => {
    const tracking = "vue/watch-effect-async-tracking-loss"
    const track = (guard: string) => `
import {ref,watchEffect} from "vue";
const x=ref(1);
watchEffect(async()=>{ if(${guard}) await Promise.resolve(); console.log(x.value); });
`
    expect((await prove(vueFrameworkPlugin, "track.ts", track("false"), [tracking])).proved[0]).toMatchObject({ ruleId: tracking, level: "model-checked" })
    expect((await prove(vueFrameworkPlugin, "track.ts", track("true"), [tracking])).findings[0]).toMatchObject({ code: tracking, level: "model-checked" })

    const race = "vue/watch-async-stale-race"
    const stale = (guard: string) => `
import { ref, watch } from "vue";
const next = ref(0), shown = ref("");
watch(next, async (value, old, invalidate) => {
  const ctrl = new AbortController();
  const register = invalidate;
  register(() => ctrl.abort());
  const response = await fetch("/value", { signal: ctrl.signal });
  ${guard === "before" ? "if (ctrl.signal.aborted) return;" : ""}
  const text = await response.text();
  ${guard === "after" ? "if (ctrl.signal.aborted) return;" : ""}
  shown.value = text;
});
`
    const unsafe = await prove(vueFrameworkPlugin, "race.ts", stale("before"), [race])
    const safe = await prove(vueFrameworkPlugin, "race.ts", stale("after"), [race])
    expect(unsafe.findings[0]).toMatchObject({ code: race, level: "model-checked", severity: "error" })
    expect(unsafe.findings[0]?.counterexample).toContain("newer run")
    expect(safe.proved[0]).toMatchObject({ ruleId: race, level: "model-checked" })
  })

  test("Solid reads and writes resolve through aliases, and resource handles retain identity", async () => {
    const cycle = "solid/effect-signal-cycle"
    const props = "solid/props-destructure-reactivity-loss"
    const purity = "solid/memo-impure-write"
    const owner = "solid/async-owner-loss"
    const cleanup = "solid/effect-missing-cleanup"
    const code = (safe: boolean) => `
import { createSignal, createEffect, createMemo, onCleanup } from "solid-js";
export function Counter(${safe ? "props" : "{label}"}: {label: string}) {
  const [flag, update] = createSignal(false);
  const [other, store] = createSignal(0);
  const read = flag, write = update;
  createEffect(() => { write(${safe ? "" : "!"}read()); });
  const derived = createMemo(() => { if (${safe ? "false" : "true"}) store(1); return other(); });
  createEffect(async () => {
    ${safe ? "console.log(read());" : ""}
    await Promise.resolve();
    ${safe ? "" : "console.log(read());"}
  });
  createEffect(() => {
    const first = setInterval(() => {}, 10), second = setInterval(() => {}, 10);
    const alias = second;
    onCleanup(() => { clearInterval(first); clearInterval(${safe ? "alias" : "first"}); });
  });
  return <div>{${safe ? "props.label" : "label"}}{derived()}</div>;
}
`
    const rules = [cycle, props, purity, owner, cleanup]
    const bad = await prove(solidFrameworkPlugin, "screen.tsx", code(false), rules)
    const good = await prove(solidFrameworkPlugin, "screen.tsx", code(true), rules)
    const errors = bad.findings.filter((f) => f.severity !== "inconclusive")
    for (const rule of rules) {
      expect(
        errors.some((f) => f.code === rule),
        rule
      ).toBe(true)
      expect(
        good.proved.some((p) => p.ruleId === rule),
        rule
      ).toBe(true)
    }
    expect(errors.find((f) => f.code === cycle)?.counterexample).toContain("flag false → true")
    expect(errors.find((f) => f.code === cleanup)?.counterexample).toContain("1 acquired")
  }, 40_000)

  test("Svelte follows derived values, tracks async IIFEs and compares exact raw references", async () => {
    const cycle = "svelte/effect-state-cycle"
    const purity = "svelte/derived-impure-write"
    const tracking = "svelte/effect-async-tracking-loss"
    const reference = "svelte/state-raw-inplace-mutation"
    const cleanup = "svelte/effect-missing-cleanup"
    const src = (safe: boolean) => `
let open = $state(false);
let derived = $derived(!open);
let log = $state.raw([0]);
$effect(() => { if (derived) open = ${safe ? "true" : "!open"}; ${safe ? "" : "else open = !open;"} });
let label = $derived.by(() => { if (${safe ? "false" : "true"}) open = true; return open; });
$effect(() => {
  const cb = () => {};
  window.addEventListener("resize", cb);
  return () => window.removeEventListener("resize", ${safe ? "cb" : "() => {}"});
});
$effect(() => {
  ${safe ? "console.log(open);" : ""}
  void (async () => { await Promise.resolve(); ${safe ? "" : "console.log(open);"} })();
});
function update(replace:boolean) {
  const same = log; same.push(1);
  if (${safe ? "true" : "replace"}) log = [...log];
}
`
    const all = [cycle, purity, tracking, reference, cleanup]
    const bad = await prove(svelteFrameworkPlugin, "Widget.svelte.ts", src(false), all)
    const good = await prove(svelteFrameworkPlugin, "Widget.svelte.ts", src(true), all)
    for (const id of all) {
      expect(
        bad.findings.some((f) => f.code === id && f.severity !== "inconclusive"),
        id
      ).toBe(true)
      expect(
        good.proved.some((r) => r.ruleId === id),
        id
      ).toBe(true)
    }
    expect(bad.findings.find((f) => f.code === reference)?.counterexample).toContain("replace = false")
  })

  test("Angular teardown, same-reference mutation and RxJS completion order use bound operations", async () => {
    const sub = "angular/subscription-lifecycle-leak"
    const race = "angular/unbounded-mergemap-state-race"
    const onpush = "angular/onpush-inplace-mutation-bailout"
    const cycle = "angular/effect-signal-cycle"
    const purity = "angular/computed-impure-write"
    const code = (safe: boolean) => `
import { Component, ChangeDetectionStrategy, Input, effect, computed, signal } from "@angular/core";
import { takeUntilDestroyed as own } from "@angular/core/rxjs-interop";
import { Observable, Subject, ${safe ? "switchMap as flatten" : "mergeMap as flatten"}, takeUntil } from "rxjs";
@Component({ template: "", changeDetection: ChangeDetectionStrategy.OnPush })
class ComponentModel {
  @Input() rows: number[] = [];
  on = signal(false);
  result = 0;
  end = new Subject<void>();
  projection = computed(() => { if (${safe ? "false" : "true"}) this.on.set(true); return this.on(); });
  constructor(values: Observable<number>, requests: Observable<Observable<number>>) {
    values.pipe(takeUntil(this.end)).subscribe(() => {});
    requests.pipe(flatten((stream:Observable<number>) => stream), own()).subscribe((value: number) => { this.result = value; });
  }
  ngOnInit() { effect(() => { this.on.set(${safe ? "" : "!"}this.on()); }); }
  ngOnDestroy() { this.end.${safe ? "next" : "complete"}(); }
  mutate() {
    const old = this.rows;
    old.push(1);
    ${safe ? "this.rows = [...old];" : ""}
  }
}
`
    const all = [sub, race, onpush, cycle, purity]
    const bad = await prove(angularFrameworkPlugin, "model.component.ts", code(false), all)
    const good = await prove(angularFrameworkPlugin, "model.component.ts", code(true), all)
    for (const id of all) {
      expect(
        bad.findings.some((f) => f.code === id && f.severity !== "inconclusive"),
        id
      ).toBe(true)
      expect(
        good.proved.some((r) => r.ruleId === id),
        id
      ).toBe(true)
    }
    expect(bad.findings.find((f) => f.code === race)).toMatchObject({ level: "smt-proved", counterexample: expect.stringContaining("deliver 1") })
    expect(good.proved.find((p) => p.ruleId === race)).toMatchObject({ level: "smt-proved" })
  }, 40_000)

  test("core signal graph distinguishes batch scopes from comments and evaluates source expressions", async () => {
    const source = (entry: string) => `
import { createSignal as cell, createMemo as derive, batch as grouped } from "solid-js";
const [min,writeMin] = cell(0);
const [max,writeMax] = cell(10);
const twice = derive(() => (min() + max()) * 2.5);
export function update() { ${entry} }
`
    const opts = { invariants: [{ id: "ordered", signals: ["min", "max"], predicate: (v: Readonly<Record<string, unknown>>) => Number(v.min) <= Number(v.max) }] }
    const bad = await verifySignalSource(source("/* grouped() */ writeMin(20); writeMax(30);"), opts)
    const good = await verifySignalSource(source("grouped(() => { writeMin(20); writeMax(30); });"), opts)
    const unknown = await verifySignalSource(source("if (readExternalState()) writeMin(20);"), opts)
    expect(bad.report.findings.some((f) => f.code === "unbatched-invariant-violation")).toBe(true)
    expect(good.report).toMatchObject({ ok: true, complete: true, proofLevel: "model-checked" })
    expect(unknown.report).toMatchObject({ ok: false, complete: false, findings: [expect.objectContaining({ severity: "inconclusive" })] })
  })
})

test("core dependency feasibility composes mutually exclusive guards on the same binding", async () => {
  const source = (other: string) => `
import { createSignal, createMemo } from "solid-js";
const [flag] = createSignal(false);
const a = createMemo(() => flag() ? b() : 1);
const b = createMemo(() => ${other}flag() ? a() : 2);
`
  const safe = await verifySignalSource(source("!"), { timeoutMs: 12_000 })
  const unsafe = await verifySignalSource(source(""), { timeoutMs: 12_000 })
  expect(safe.report.findings).toEqual([])
  expect(safe.report.complete).toBe(true)
  expect(unsafe.report.findings).toMatchObject([{ code: "dynamic-signal-cycle", level: "smt-proved", counterexample: expect.stringContaining("flag = true") }])
})
