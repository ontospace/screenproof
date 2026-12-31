import { describe, expect, test } from "bun:test"
import { findBayleafBinary, loadFrameworkKernel, proveAgainstFrameworkKernel, KERNEL_MODULE_NAMES } from "../src/verify/index"
import { createVcCache } from "../src/verify/cache"

const PASSING_REACT_USER = `
module UserUpdateOk {
  import opened ReactUpdateQueue

  lemma DistinctRefDoesNotBailout(a: nat, b: nat)
    requires a != b
    ensures !ShouldBailout(Ref(a), Ref(b))
  {
  }
}
`

const FAILING_REACT_USER = `
module UserUpdateBad {
  import opened ReactUpdateQueue

  function MutateInPlace(prev: Value): Value { prev }

  lemma InPlaceMutationMustNotBailout(id: nat)
    ensures !ShouldBailout(Ref(id), MutateInPlace(Ref(id)))
  {
  }
}
`

const PASSING_EFFECT_USER = `
module UserEffectOk {
  import opened EffectCommandConcurrency

  lemma SwitchCancelsOlder(v1: int, v2: int)
    ensures var s1 := StartSwitch(InitCommand(Switch), v1);
            var s2 := StartSwitch(s1, v2);
            s2.active[0].seqNum == 1 && 0 in s2.canceledIds
  {
    var s0 := InitCommand(Switch);
    var s1 := StartSwitch(s0, v1);
    SwitchStartCancelsPriorFlights(s0, v1);
    assert s1.active == [Flight(0, 0, v1)];
    var s2 := StartSwitch(s1, v2);
    SwitchStartCancelsPriorFlights(s1, v2);
    assert s1.active[0].id in s2.canceledIds;
  }
}
`

const FAILING_EFFECT_USER = `
module UserEffectBad {
  import opened EffectCommandConcurrency

  lemma StaleMustOverwrite(v1: int, v2: int)
    ensures CompleteSwitch(StartSwitch(StartSwitch(InitCommand(Switch), v1), v2), 0).lastCommittedSeq == 0
  {
  }
}
`

const VACUOUS_USER = `
module UserVacuous {
  import opened ReactUpdateQueue

  lemma EmptyCheck()
  {
  }
}
`

describe("kernel-compose", () => {
  test("loads all 18 verified framework kernels", () => {
    const ids = Object.keys(KERNEL_MODULE_NAMES) as (keyof typeof KERNEL_MODULE_NAMES)[]
    expect(ids.length).toBe(18)
    for (const id of ids) {
      const text = loadFrameworkKernel(id)
      expect(text).toContain(`module ${KERNEL_MODULE_NAMES[id]}`)
    }
  })

  test("rejects vacuous user module before calling Bayleaf", async () => {
    const res = await proveAgainstFrameworkKernel({
      kernelId: "react/UpdateQueue",
      userModuleName: "UserVacuous",
      userModuleSource: VACUOUS_USER,
    })
    expect(res.ok).toBe(false)
    expect(res.status).toBe("vacuous")
  })

  test("proves and refutes React UpdateQueue and Effect CommandConcurrency on native backend", async () => {
    if (findBayleafBinary() === undefined) return
    const cache = createVcCache()
    const okReact = await proveAgainstFrameworkKernel({
      kernelId: "react/UpdateQueue",
      userModuleName: "UserUpdateOk",
      userModuleSource: PASSING_REACT_USER,
      backend: "native",
      cache,
    })
    expect(okReact.status).toBe("proved")
    expect(okReact.ok).toBe(true)
    expect(okReact.receipt).toBeDefined()
    expect(okReact.backendUsed).toBe("native")

    const badReact = await proveAgainstFrameworkKernel({
      kernelId: "react/UpdateQueue",
      userModuleName: "UserUpdateBad",
      userModuleSource: FAILING_REACT_USER,
      backend: "native",
      cache,
    })
    expect(badReact.ok).toBe(false)
    expect(badReact.status).toBe("refuted")

    const okEffect = await proveAgainstFrameworkKernel({
      kernelId: "effect/CommandConcurrency",
      userModuleName: "UserEffectOk",
      userModuleSource: PASSING_EFFECT_USER,
      backend: "native",
      cache,
    })
    expect(okEffect.status).toBe("proved")
    expect(okEffect.ok).toBe(true)

    const badEffect = await proveAgainstFrameworkKernel({
      kernelId: "effect/CommandConcurrency",
      userModuleName: "UserEffectBad",
      userModuleSource: FAILING_EFFECT_USER,
      backend: "native",
      cache,
    })
    expect(badEffect.ok).toBe(false)
    expect(badEffect.status).toBe("refuted")
  })

  test("proves and fails closed on WASM backend with member prefix filtering", async () => {
    const okRes = await proveAgainstFrameworkKernel({
      kernelId: "effect/CommandConcurrency",
      userModuleName: "UserEffectOk",
      userModuleSource: PASSING_EFFECT_USER,
      backend: "wasm",
      timeoutMs: 5000,
    })
    expect(okRes.status).toBe("proved")
    expect(okRes.ok).toBe(true)
    expect(okRes.backendUsed).toBe("wasm")
    expect(okRes.members.every((m) => m.name.startsWith("UserEffectOk."))).toBe(true)

    const badReact = await proveAgainstFrameworkKernel({
      kernelId: "react/UpdateQueue",
      userModuleName: "UserUpdateBad",
      userModuleSource: FAILING_REACT_USER,
      backend: "wasm",
      timeoutMs: 5000,
    })
    expect(badReact.ok).toBe(false)
    expect(badReact.backendUsed).toBe("wasm")
    expect(badReact.members.every((m) => m.name.startsWith("UserUpdateBad."))).toBe(true)
    expect(["refuted", "unknown", "timeout"]).toContain(badReact.status)
  }, 20_000)
})
