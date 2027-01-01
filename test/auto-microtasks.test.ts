import { describe, expect, test } from "bun:test"
import { runAutoProofs } from "../src/verify/auto-proof"

const check = async (predictions: readonly (readonly [zero: boolean, body: string])[]) => {
  const source = []
  for (const [i, [zero, body]] of predictions.entries()) {
    const fn = "export async function q" + i + "(){" + body + "}"
    const raw = Function("return (" + fn.slice(7) + ")")() as () => Promise<number>
    expect([i, Number.isFinite(await raw())]).toEqual([i, !zero])
    source.push(fn)
  }
  const out = await runAutoProofs([{ path: "src/turn.ts", code: source.join("\n") }])
  const issues = out.findings.filter((f) => f.code === "ts/div-by-zero")
  const proofs = out.proved.filter((p) => p.ruleId === "ts/div-by-zero")
  for (const [i, [zero]] of predictions.entries()) {
    const path = "src/turn.ts:" + (i + 1)
    expect({ path, issues: issues.filter((f) => f.location === path).map((f) => f.severity), proved: proofs.some((p) => p.subject === path) }).toEqual({
      path,
      issues: zero ? ["error"] : [],
      proved: !zero,
    })
  }
}

describe("FIFO promise reactions, adoption and await", () => {
  test("uses queue order at each suspension, including work enqueued by a handler", async () =>
    check([
      [true, "let n=1; Promise.resolve().then(()=>{n=0});await 1;return 1/n"],
      [false, "let n=1; Promise.resolve().then(()=>{}).then(()=>{n=0});await 1;return 1/n"],
      [true, "let n=1;Promise.resolve().then(()=>{}).then(()=>{n=0});await 1;await 2;return 1/n"],
      [false, "let n=1;queueMicrotask(()=>{n=0});return 1/n"],
      [true, "let n=1;queueMicrotask(()=>{n=0});await undefined;return 1/n"],
      [false, "let n=1;Promise.resolve(0).then(x=>{n=x}).then(()=>{n=2});await Promise.resolve(0).then(()=>1);return 1/n"],
      [true, "let n=1;const p=Promise.resolve(0).then(v=>Promise.resolve(v));await p.then(x=>{n=x});return 1/n"],
    ]))
  test("propagates throws, rejection handlers, finally, and promise identity", async () =>
    check([
      [true, "const v=await Promise.resolve(0).then(x=>x);return 1/v"],
      [false, "const v=await Promise.reject(0).catch(x=>x+2).finally(()=>0);return 1/v"],
      [true, "const v=await Promise.resolve(1).then(()=>{throw 0}).catch(x=>x);return 1/v"],
      [true, "let n=1;try{await Promise.reject(0)}catch(e){n=e}return 1/n"],
      [false, "let n=1;try{await Promise.resolve(0).finally(()=>Promise.reject(2));n=0}catch(e){n=e}return 1/n"],
      [true, "const p=Promise.resolve(2);const q=Promise.resolve(p);return 1/(p===q?0:1)"],
      [false, "const p=Promise.resolve(2);return 1/(p===Promise.resolve(2)?0:1)"],
      [true, "async function init(){return 0}const p=init();const v=await p;return 1/v"],
    ]))
  test("settles finite promise groups in event order and reads results in input order", async () =>
    check([
      [true, "const xs=await Promise.all([Promise.resolve(2).then(()=>0),1]);return 1/xs[0]"],
      [false, "const v=await Promise.race([Promise.resolve().then(()=>0),2]);return 1/v"],
      [true, "const v=await Promise.any([Promise.reject(2),Promise.resolve(0)]);return 1/v"],
      [false, "const xs=await Promise.allSettled([Promise.reject(2),Promise.resolve(0)]);return 1/xs[0].reason"],
      [true, "let n=2;try{await Promise.all([1,Promise.reject(0)])}catch(e){n=e}return 1/n"],
    ]))
  test("runs thenable assimilation and executor bodies with first-call-wins resolution", async () =>
    check([
      [true, "const p=new Promise((resolve,reject)=>{resolve(0);reject(2);throw 3});const n=await p;return 1/n"],
      [false, "const p=new Promise((r,j)=>{r(Promise.resolve(2));j(0)});const n=await p.catch(()=>0);return 1/n"],
      [true, "const p=new Promise(r=>queueMicrotask(()=>r(0)));const n=await p;return 1/n"],
      [false, "const v=await {n:2,then(r){r(this.n)}};return 1/v"],
      [true, "const v=await Promise.resolve({then(ok,bad){bad(0);ok(4)}}).catch(v=>v);return 1/v"],
      [true, "let n=0;const p=new Promise(r=>{n=2;r(0)});const v=await p;return 1/(n===2?v:1)"],
      [false, "let n=0;const p=new Promise(()=>{throw 1});try{await p}catch(e){n=e}return 1/n"],
    ]))
  test("respects lexical shadowing and never treats a thenable as its resolution value", async () => {
    const out = await runAutoProofs([
      {
        path: "src/defer.ts",
        code: [
          "export async function p(){ const Promise={resolve:(v:number)=>v+1};const d=await Promise.resolve(0);return 1/d}",
          "export async function q(){ const d=await Promise.resolve({then(f:any){f(0)}}); return 1/d }",
          "export async function r(external:any){ const d=await Promise.resolve(external);return 1/d }",
        ].join("\n"),
      },
    ])
    expect(out.proved.filter((p) => p.ruleId === "ts/div-by-zero").map((p) => p.subject)).toEqual(["src/defer.ts:1"])
    expect(out.findings.filter((f) => f.code === "ts/div-by-zero").map((f) => f.severity)).toEqual(["error", "inconclusive"])
  })
})
