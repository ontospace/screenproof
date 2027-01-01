// Paired positive/negative regression tests for reactive cycle, effect termination, Vue prop mutation, and Solid symbolic clamp verification.
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { verifySolidObligationsWithBayleaf } from "../src/frameworks/solid/compose"
import { extractSolidFromSourceFile } from "../src/frameworks/solid/extract"
import { verifyVueObligationsWithBayleaf } from "../src/frameworks/vue/compose"
import { extractVueObligationsFromCodeFile } from "../src/frameworks/vue/extract"
import { parseSourceFile } from "../src/verify/ast-utils"
import { verifyPingPong } from "../src/verify/deep/react-tree/ping-pong"
import { verifyReactComponent } from "../src/verify/react/index"

describe("reactive cycle: multi-component string-enum state machines", () => {
  test("catches 2-component 3-state cycle across parent else-if and child callback (smt-proved)", async () => {
    const res = await verifyPingPong([
      {
        path: "FilterPanel.tsx",
        code: `
import { useEffect, useState } from "react";
import { FilterSyncChild, type SyncPhase } from "./FilterSyncChild";

export function FilterPanel() {
  const [phase, setPhase] = useState<SyncPhase>("idle");
  useEffect(() => {
    if (phase === "idle") {
      setPhase("sync");
    } else if (phase === "ready") {
      setPhase("idle");
    }
  }, [phase]);
  return <FilterSyncChild phase={phase} onPhaseChange={setPhase} />;
}`,
      },
      {
        path: "FilterSyncChild.tsx",
        code: `
import { useEffect } from "react";
export type SyncPhase = "idle" | "sync" | "ready";
export function FilterSyncChild({ phase, onPhaseChange }: { phase: SyncPhase; onPhaseChange: (n: SyncPhase) => void }) {
  useEffect(() => {
    if (phase === "sync") {
      onPhaseChange("ready");
    }
  }, [phase, onPhaseChange]);
  return <span>{phase}</span>;
}`,
      },
    ])
    expect(res.ok).toBe(false)
    expect(res.proofLevel).toBe("smt-proved")
    const f = res.findings.find((x) => x.code === "react-tree-ping-pong-divergence")
    expect(f?.level).toBe("smt-proved")
    expect(f?.message).toContain("joint SCC cycle")
  })

  test("catches 3-state cycle even when child renames read prop and callback prop", async () => {
    const res = await verifyPingPong([
      {
        path: "Host.tsx",
        code: `
import { useEffect, useState } from "react";
import { Worker } from "./Worker";
export function Host() {
  const [mode, setMode] = useState("boot");
  useEffect(() => {
    if (mode === "boot") setMode("load");
    else if (mode === "done") setMode("boot");
  }, [mode]);
  return <Worker current={mode} notify={setMode} />;
}`,
      },
      {
        path: "Worker.tsx",
        code: `
import { useEffect } from "react";
export function Worker({ current, notify }: { current: string; notify: (s: string) => void }) {
  useEffect(() => {
    if (current === "load") notify("done");
  }, [current, notify]);
  return <span>{current}</span>;
}`,
      },
    ])
    expect(res.ok).toBe(false)
    expect(res.findings[0]?.code).toBe("react-tree-ping-pong-divergence")
    expect(res.findings[0]?.level).toBe("smt-proved")
  })

  test("proves terminating 2-component 3-state chain (no back-edge) safe via SMT", async () => {
    const res = await verifyPingPong([
      {
        path: "FilterPanel.tsx",
        code: `
import { useEffect, useState } from "react";
import { FilterSyncChild } from "./FilterSyncChild";
export function FilterPanel() {
  const [phase, setPhase] = useState("idle");
  useEffect(() => {
    if (phase === "idle") {
      setPhase("sync");
    } else if (phase === "ready") {
      setPhase("done");
    }
  }, [phase]);
  return <FilterSyncChild phase={phase} onPhaseChange={setPhase} />;
}`,
      },
      {
        path: "FilterSyncChild.tsx",
        code: `
import { useEffect } from "react";
export function FilterSyncChild({ phase, onPhaseChange }: { phase: string; onPhaseChange: (n: string) => void }) {
  useEffect(() => {
    if (phase === "sync") onPhaseChange("ready");
  }, [phase, onPhaseChange]);
  return <span>{phase}</span>;
}`,
      },
    ])
    expect(res.ok).toBe(true)
    expect(res.findings).toHaveLength(0)
    expect(res.proved.some((p) => p.property === "ping-pong-termination" && p.level === "smt-proved")).toBe(true)
  })
})

describe("reactive cycle: useCallback / useMemo fresh allocation loops", () => {
  test("catches useCallback returning cloned object inside self-updating effect", async () => {
    const res = await verifyPingPong([
      {
        path: "SelectionView.tsx",
        code: `
import { useCallback, useEffect, useState } from "react";
function cloneSelection(state: { activeId: string; tags: string[] }) {
  return { activeId: state.activeId, tags: [...state.tags] };
}
export function SelectionView() {
  const [selection, setSelection] = useState({ activeId: "default", tags: ["open"] });
  const rebuildSelection = useCallback(() => cloneSelection(selection), [selection]);
  useEffect(() => {
    setSelection(rebuildSelection());
  }, [rebuildSelection]);
  return <div>{selection.activeId}</div>;
}`,
      },
    ])
    expect(res.ok).toBe(false)
    expect(res.findings.some((f) => f.code === "react-tree-ping-pong-divergence")).toBe(true)
  })

  test("catches useMemo fresh clone in self-updating effect and spares non-fresh useCallback", async () => {
    const buggyMemo = await verifyPingPong([
      {
        path: "MemoLoop.tsx",
        code: `
import { useEffect, useMemo, useState } from "react";
const copy = (s: { id: string }) => ({ ...s });
export function MemoLoop() {
  const [item, setItem] = useState({ id: "a" });
  const next = useMemo(() => copy(item), [item]);
  useEffect(() => {
    setItem(next);
  }, [next]);
  return <div>{item.id}</div>;
}`,
      },
    ])
    expect(buggyMemo.ok).toBe(false)
    expect(buggyMemo.findings.some((f) => f.code === "react-tree-ping-pong-divergence")).toBe(true)

    const safeIdentityCb = await verifyPingPong([
      {
        path: "SafeCb.tsx",
        code: `
import { useCallback, useEffect, useState } from "react";
export function SafeCb() {
  const [item, setItem] = useState({ id: "a" });
  const same = useCallback(() => item, [item]);
  useEffect(() => {
    setItem(same());
  }, [same]);
  return <div>{item.id}</div>;
}`,
      },
    ])
    expect(safeIdentityCb.ok).toBe(true)
    expect(safeIdentityCb.findings).toHaveLength(0)

    const safePrimCb = await verifyPingPong([
      {
        path: "SafePrim.tsx",
        code: `
import { useCallback, useEffect, useState } from "react";
export function SafePrim() {
  const [item, setItem] = useState({ id: "a" });
  const [label, setLabel] = useState("");
  const getId = useCallback(() => item.id, [item]);
  useEffect(() => {
    setLabel(getId());
  }, [getId]);
  return <div>{label}</div>;
}`,
      },
    ])
    expect(safePrimCb.ok).toBe(true)
    expect(safePrimCb.findings).toHaveLength(0)
  })
})

describe("Vue 3: nested reactive prop mutations inside watchEffect", () => {
  test("prevents a nested props write from self-triggering its own watchEffect", async () => {
    const code = `
import { ref, watchEffect } from "vue";
interface SyncConfig { revision: number; label: string }
export function useSyncBanner(props: { config: SyncConfig }) {
  const observedRevision = ref(0);
  watchEffect(() => {
    const next = props.config.revision + 1;
    props.config.revision = next;
    observedRevision.value = next;
  });
  return { observedRevision };
}`
    const obs = await extractVueObligationsFromCodeFile(ts, undefined, "useSyncBanner.ts", code)
    const cyc = obs.filter((o) => o.ruleId === "vue/watch-cycle-divergence")
    expect(cyc.length).toBe(1)
    expect(cyc[0]!.safe).toBe(true)
    expect(cyc[0]!.subject).toBe("props.config.revision")
    const rep = await verifyVueObligationsWithBayleaf(cyc, { timeoutMs: 15_000 })
    expect(rep.proved.some((entry) => entry.ruleId === "vue/watch-cycle-divergence" && entry.level === "model-checked")).toBe(true)
  }, 45_000)

  test("keeps unresolved object mutation explicit and proves a disjoint prop read/write", async () => {
    const assignCode = `
import { watchEffect } from "vue";
export function useAssign(props: { config: { rev: number } }) {
  watchEffect(() => {
    Object.assign(props.config, { rev: props.config.rev + 1 });
  });
}`
    const assignObs = (await extractVueObligationsFromCodeFile(ts, undefined, "assign.ts", assignCode)).filter((o) => o.ruleId === "vue/watch-cycle-divergence")
    expect(assignObs.some((o) => !o.safe)).toBe(true)

    const disjointCode = `
import { watchEffect } from "vue";
export function useDisjoint(props: { sourceId: string; cache: { lastId: string } }) {
  watchEffect(() => {
    props.cache.lastId = props.sourceId;
  });
}`
    const disjointObs = (await extractVueObligationsFromCodeFile(ts, undefined, "disjoint.ts", disjointCode)).filter((o) => o.ruleId === "vue/watch-cycle-divergence")
    expect(disjointObs.every((o) => o.safe)).toBe(true)
  })

  test("fails closed as inconclusive when guarded nested prop write uses unmodeled update", async () => {
    const code = `
import { watchEffect } from "vue";
declare function shouldSync(v: number): boolean;
declare function computeNext(v: number): number;
export function useOpaque(props: { config: { revision: number } }) {
  watchEffect(() => {
    if (shouldSync(props.config.revision)) {
      props.config.revision = computeNext(props.config.revision);
    }
  });
}`
    const obs = (await extractVueObligationsFromCodeFile(ts, undefined, "opaque.ts", code)).filter((o) => o.ruleId === "vue/watch-cycle-divergence")
    expect(obs.length).toBe(1)
    const rep = await verifyVueObligationsWithBayleaf(obs, { timeoutMs: 15_000 })
    expect(rep.findings.some((f) => f.severity === "inconclusive" && f.code === "vue/watch-cycle-divergence")).toBe(true)
    expect(rep.proved).toHaveLength(0)
  }, 45_000)
})

describe("React effect-termination: pure identity helpers and conditional functional bailouts", () => {
  test("accepts pure identity helpers (0-2 hops) and rejects cloning helpers", async () => {
    const safe = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
function pass<T>(value: T): T { return value; }
const wrap = <T,>(x: T): T => pass(x);
export function DocumentEditor({ docId }: { docId: string }) {
  const [draft, setDraft] = useState({ id: docId, body: "" });
  useEffect(() => {
    setDraft((prev) => wrap(prev));
  }, [docId, draft]);
  return <textarea value={draft.body} readOnly />;
}`,
      { skipSmt: true }
    )
    expect(safe.findings.filter((f) => f.code === "effect-infinite-loop" || f.code === "effect-cycle-unresolved")).toHaveLength(0)

    const buggyClone = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
function cloneDoc<T extends object>(value: T): T { return { ...value }; }
export function DocumentEditor({ docId }: { docId: string }) {
  const [draft, setDraft] = useState({ id: docId, body: "" });
  useEffect(() => {
    setDraft((prev) => cloneDoc(prev));
  }, [docId, draft]);
  return <textarea value={draft.body} readOnly />;
}`,
      { skipSmt: true }
    )
    expect(buggyClone.findings.some((f) => f.code === "effect-infinite-loop")).toBe(true)
  })

  test("checks conditional functional bailouts and actual repeated object allocation", async () => {
    const safeTernary = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
export function ProfileCard({ incoming }: { incoming: { id: string; displayName: string } }) {
  const [selected, setSelected] = useState(incoming);
  useEffect(() => {
    setSelected((prev) => (prev.id === incoming.id ? prev : incoming));
  }, [incoming, selected]);
  return <h2>{selected.displayName}</h2>;
}`,
      { skipSmt: true }
    )
    expect(safeTernary.findings.filter((f) => f.code === "effect-infinite-loop" || f.code === "effect-cycle-unresolved")).toHaveLength(0)

    const safeIf = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
export function ProfileCard({ incoming }: { incoming: { id: string; displayName: string } }) {
  const [selected, setSelected] = useState(incoming);
  useEffect(() => {
    setSelected((prev) => {
      if (Object.is(prev.id, incoming.id)) return prev;
      return incoming;
    });
  }, [incoming, selected]);
  return <h2>{selected.displayName}</h2>;
}`,
      { skipSmt: true }
    )
    expect(safeIf.findings.filter((f) => f.code === "effect-infinite-loop" || f.code === "effect-cycle-unresolved")).toHaveLength(0)

    const safeNeg = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
export function ProfileCard({ incoming }: { incoming: { id: string; displayName: string } }) {
  const [selected, setSelected] = useState(incoming);
  useEffect(() => {
    setSelected((prev) => (prev.id !== incoming.id ? incoming : prev));
  }, [incoming, selected]);
  return <h2>{selected.displayName}</h2>;
}`,
      { skipSmt: true }
    )
    expect(safeNeg.findings.filter((f) => f.code === "effect-infinite-loop" || f.code === "effect-cycle-unresolved")).toHaveLength(0)

    const stableFallback = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
export function ProfileCard({ incoming, fallback }: { incoming: { id: string }; fallback: { id: string } }) {
  const [selected, setSelected] = useState(incoming);
  useEffect(() => {
    setSelected((prev) => (prev.id === incoming.id ? prev : fallback));
  }, [incoming, fallback, selected]);
  return <h2>{selected.id}</h2>;
}`,
      { skipSmt: true }
    )
    expect(stableFallback.termination.status).toBe("proved")
    expect(stableFallback.findings.some((f) => f.code === "effect-infinite-loop")).toBe(false)

    const freshMismatch = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
export function ProfileCard() {
  const incoming = { id: "incoming" };
  const [selected, setSelected] = useState({ id: "fallback" });
  useEffect(() => {
    setSelected((prev) => prev.id === incoming.id ? prev : { id: "fallback" });
  }, [incoming, selected]);
  return <h2>{selected.id}</h2>;
}`,
      { skipSmt: true }
    )
    expect(freshMismatch.findings.find((f) => f.code === "effect-infinite-loop")?.level).toBe("bounded-model-checked")

    const buggyDelta = await verifyReactComponent(
      `
import { useEffect, useState } from "react";
export function Meter() {
  const [count, setCount] = useState(0);
  useEffect(() => {
    setCount((prev) => prev + 1);
  }, [count]);
  return <div>{count}</div>;
}`,
      { skipSmt: true }
    )
    expect(buggyDelta.findings.some((f) => f.code === "effect-infinite-loop")).toBe(true)
  })
})

describe("SolidJS: guarded clamp to symbolic invariant prop", () => {
  test("checks a Solid clamp, increment, and mutation of the comparison bound", async () => {
    const safeCode = `
import { createSignal, createEffect } from "solid-js";
export function VolumeSlider(props: { total: number }) {
  const [level, setLevel] = createSignal(props.total + 10);
  createEffect(() => {
    const n = level();
    if (n > props.total) {
      setLevel(props.total);
    }
  });
  return <span>{level()} / {props.total}</span>;
}`
    const safeExt = await extractSolidFromSourceFile(ts, "VolumeSlider.tsx", await parseSourceFile(ts, "VolumeSlider.tsx", safeCode))
    const safeRep = await verifySolidObligationsWithBayleaf(safeExt.obligations, { timeoutMs: 20_000 })
    expect(safeRep.ok).toBe(true)
    expect(safeRep.findings).toHaveLength(0)
    expect(safeRep.proved.some((p) => p.ruleId === "solid/effect-signal-cycle" && p.level === "smt-proved")).toBe(true)

    const badIncCode = `
import { createSignal, createEffect } from "solid-js";
export function BadSlider(props: { total: number }) {
  const [level, setLevel] = createSignal(props.total + 10);
  createEffect(() => {
    const n = level();
    if (n > props.total) {
      setLevel(n + 1);
    }
  });
  return <span>{level()}</span>;
}`
    const badExt = await extractSolidFromSourceFile(ts, "BadSlider.tsx", await parseSourceFile(ts, "BadSlider.tsx", badIncCode))
    const badRep = await verifySolidObligationsWithBayleaf(badExt.obligations, { timeoutMs: 20_000 })
    expect(badRep.ok).toBe(false)
    expect(badRep.findings.some((f) => f.code === "solid/effect-signal-cycle" && f.severity === "inconclusive" && f.level === "unverified")).toBe(true)

    const badMutCode = `
import { createSignal, createEffect } from "solid-js";
export function MutBound(props: { total: number }) {
  const [level, setLevel] = createSignal(props.total + 10);
  createEffect(() => {
    const n = level();
    if (n > props.total) {
      props.total = props.total - 1;
      setLevel(props.total);
    }
  });
  return <span>{level()}</span>;
}`
    const mutExt = await extractSolidFromSourceFile(ts, "MutBound.tsx", await parseSourceFile(ts, "MutBound.tsx", badMutCode))
    const mutRep = await verifySolidObligationsWithBayleaf(mutExt.obligations, { timeoutMs: 20_000 })
    expect(mutRep.ok).toBe(false)
    expect(mutRep.findings.some((f) => f.code === "solid/effect-signal-cycle" && (f.severity === "error" || f.severity === "inconclusive"))).toBe(true)
  }, 60_000)
})
