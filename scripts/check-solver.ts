// Run in a fresh consumer process. An empty child count after a query would
// miss short-lived version probes or a fallback executable that already exited.
export const solverCheck = (entry?: string): string => String.raw`
import assert from "node:assert/strict"
import child from "node:child_process"
import { syncBuiltinESMExports } from "node:module"
const calls = []
for (const method of ["spawn","spawnSync","exec","execSync","execFile","execFileSync","fork"]) {
  const original = child[method]
  child[method] = function(command, ...args) {
    calls.push(String(command).split(/[\\/]/).pop())
    return Reflect.apply(original, this, [command,...args])
  }
}
if (!process.versions.bun) syncBuiltinESMExports()
const { runZ3Smt2, proveDafnyWithBayleaf, createVcCache } = ${entry ? `await import(${JSON.stringify(entry)})` : `{...await import("./src/verify/smt.ts"), ...await import("./src/verify/bayleaf.ts"), ...await import("./src/verify/cache.ts")}`}
const [verified, refuted, dafny, broken] = await Promise.all([
  runZ3Smt2("(set-logic QF_LIA)\n(declare-const x Int)\n(assert (>= x 7))\n(assert (< (+ x 1) 8))\n(check-sat)", {logic:"QF_LIA"}),
  runZ3Smt2("(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 41))\n(assert (< (+ x 1) 43))\n(check-sat)\n(get-model)", {logic:"QF_LIA"}),
  proveDafnyWithBayleaf("lemma Step(x:int) requires x >= 1 ensures x + 1 > 1 {}", {backend:"native"}),
  proveDafnyWithBayleaf("lemma Broken(x:int) requires x >= 0 ensures x > 0 {}", {backend:"native"}),
])
assert.equal(verified.status,"unsat",JSON.stringify(verified))
assert.equal(verified.receipt?.status,"unsat")
assert.equal(refuted.status,"sat",JSON.stringify(refuted))
assert.equal(refuted.receipt?.status,"sat")
assert.match(refuted.model,/41/)
assert.equal(dafny.status,"verified",JSON.stringify(dafny))
assert.match(dafny.solverVersionTag,/^bayleaf-node-/)
assert.equal(broken.status,"sat",JSON.stringify(broken))
assert.equal(broken.members.some(m=>m.outcome==="Errors"),true)
assert.equal(broken.receipt,undefined)
const cache = createVcCache()
const query = "(set-logic QF_LIA)\n(declare-const x Int)\n(assert (= x 9))\n(assert (= x 10))\n(check-sat)"
assert.equal((await runZ3Smt2(query,{cache})).cached,false)
assert.equal((await runZ3Smt2(query,{cache})).cached,true)
const lemma = "lemma Cached(x:int) requires x >= 1 ensures x > 0 {}"
assert.equal((await proveDafnyWithBayleaf(lemma,{cache})).cached,false)
assert.equal((await proveDafnyWithBayleaf(lemma,{cache})).cached,true)
assert.deepEqual(calls.filter(name=>name!=="tar"),[])
console.log(JSON.stringify({bayleaf:dafny.solverVersionTag, z3:verified.solverVersionTag, childProcesses:calls}))
`

if (import.meta.main) {
  const result = Bun.spawnSync([process.execPath, "-e", solverCheck()], { stdout: "inherit", stderr: "inherit" })
  if (!result.success) process.exit(result.exitCode || 1)
}
