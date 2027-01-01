import { mapAsync } from "../src/lang/ts/async"
import { describe, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import {
  buildCfg,
  createDataflowProgram,
  createDataflowProgramCache,
  findLoops,
  getOrCreateDataflowProgram,
  isAwaitedResultOf,
  isUnmutatedAlias,
  mayAliases,
  queryFactDominates,
  runDataflow,
  stateAtOp,
  type CfgGraph,
  type CfgOp,
  type DataflowFile,
  type DataflowProgram,
} from "../src/verify/ts-dataflow"

const findFn = (prog: DataflowProgram, filePath: string, name: string): ts.FunctionLikeDeclaration => {
  const sf = prog.getSourceFile(filePath)
  if (!sf) throw new Error(`missing source file ${filePath}`)
  let found: ts.FunctionLikeDeclaration | undefined
  const visit = (node: ts.Node): void => {
    if (found) return
    if (ts.isFunctionDeclaration(node) && node.name?.text === name) {
      found = node
      return
    }
    if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.name.text === name && node.initializer) {
      if (ts.isArrowFunction(node.initializer) || ts.isFunctionExpression(node.initializer)) {
        found = node.initializer
        return
      }
    }
    ts.forEachChild(node, visit)
  }
  visit(sf)
  if (!found) throw new Error(`missing function ${name}`)
  return found
}

const findAllIdentifiers = (root: ts.Node, name: string): ts.Identifier[] => {
  const out: ts.Identifier[] = []
  const visit = (node: ts.Node): void => {
    if (ts.isIdentifier(node) && node.text === name) out.push(node)
    ts.forEachChild(node, visit)
  }
  visit(root)
  return out
}

const findFirstCall = (node: ts.Node, calleeText: string): ts.CallExpression => {
  let found: ts.CallExpression | undefined
  const visit = (n: ts.Node): void => {
    if (found) return
    if (ts.isCallExpression(n) && n.expression.getText() === calleeText) {
      found = n
      return
    }
    ts.forEachChild(n, visit)
  }
  visit(node)
  if (!found) throw new Error(`missing call ${calleeText}`)
  return found
}

const findBlockWithOp = (graph: CfgGraph, pred: (op: CfgOp) => boolean): { blockId: number; opIndex: number } => {
  for (const b of graph.blocks) {
    for (let i = 0; i < b.ops.length; i++) {
      if (pred(b.ops[i]!)) return { blockId: b.id, opIndex: i }
    }
  }
  throw new Error("no matching op found in CFG")
}

const callNamed =
  (name: string) =>
  (op: CfgOp): boolean =>
    op.kind === "call" && ts.isIdentifier(op.calleeExpr) && op.calleeExpr.text === name

describe("ts-dataflow program", () => {
  test("assigns distinct symbolIds to shadowed variables", async () => {
    const code = `
      function f(x: number) {
        const a = x
        {
          const x = "shadowed"
          const b = x
          return b
        }
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "shadow.ts", code }])
    const sf = prog.getSourceFile("shadow.ts")!
    const xs = findAllIdentifiers(sf, "x")
    const ids = await mapAsync(xs, async (id) => await prog.symbolId(id))
    expect(ids.length).toBe(4)
    expect(ids[0]).toBeDefined()
    expect(ids[0]).toBe(ids[1])
    expect(ids[2]).toBeDefined()
    expect(ids[2]).toBe(ids[3])
    expect(ids[0]).not.toBe(ids[2])
  })

  test("detects Promise<T> vs awaited result standalone with zero node_modules", async () => {
    const code = `
      declare function getSession(): Promise<{ userId: string } | null>
      async function handler() {
        const raw = getSession()
        const awaited = await getSession()
        const combined = Promise.all([getSession()])
        return { raw, awaited, combined }
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "auth.ts", code }])
    const sf = prog.getSourceFile("auth.ts")!
    const decls = new Map<string, ts.VariableDeclaration>()
    const visit = (n: ts.Node): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) decls.set(n.name.text, n)
      ts.forEachChild(n, visit)
    }
    visit(sf)
    expect(await prog.isPromiseType(decls.get("raw")!.initializer!)).toBe(true)
    expect(await prog.isPromiseType(decls.get("awaited")!.initializer!)).toBe(false)
    expect(await prog.isPromiseType(decls.get("combined")!.initializer!)).toBe(true)
  })

  test("detects numeric types, mutable collections, and TSX files", async () => {
    const code = `
      export function View() {
        const n = 42
        const s = "hi"
        const mutSet = new Set<string>()
        const roSet: ReadonlySet<string> = mutSet
        const mutArr = [1, 2, 3]
        const roArr: readonly number[] = [1, 2]
        const mutObj = { a: 1 }
        const roObj: { readonly a: number } = { a: 1 }
        return <div>{n}{s}{roObj.a}{mutArr.length}{roArr.length}{mutSet.size}{roSet.size}{mutObj.a}</div>
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "view.tsx", code }])
    const sf = prog.getSourceFile("view.tsx")!
    const decls = new Map<string, ts.Identifier>()
    const visit = (n: ts.Node): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name)) decls.set(n.name.text, n.name)
      ts.forEachChild(n, visit)
    }
    visit(sf)
    expect(await prog.isNumericType(decls.get("n")!)).toBe(true)
    expect(await prog.isNumericType(decls.get("s")!)).toBe(false)
    expect(await prog.isMutableCollection(decls.get("mutSet")!)).toBe(true)
    expect(await prog.isMutableCollection(decls.get("roSet")!)).toBe(false)
    expect(await prog.isMutableCollection(decls.get("mutArr")!)).toBe(true)
    expect(await prog.isMutableCollection(decls.get("roArr")!)).toBe(false)
    expect(await prog.isMutableCollection(decls.get("mutObj")!)).toBe(true)
    expect(await prog.isMutableCollection(decls.get("roObj")!)).toBe(false)
  })

  test("resolves cross-file callee declarations and shares symbolId across imports", async () => {
    const files: DataflowFile[] = [
      { path: "src/auth.ts", code: `export async function requireUser() { return { id: "u1" } }` },
      {
        path: "src/routes/item.ts",
        code: `
          import { requireUser } from "../auth.js"
          export async function handle() {
            return await requireUser()
          }
        `,
      },
    ]
    const prog = await createDataflowProgram(ts, files)
    const sfAuth = prog.getSourceFile("src/auth.ts")!
    const sfItem = prog.getSourceFile("src/routes/item.ts")!
    const call = findFirstCall(sfItem, "requireUser")
    const decl = await prog.resolveCalleeDecl(call)
    expect(decl).toBeDefined()
    expect<string>(decl!.getSourceFile().fileName).toBe("/src/auth.ts")
    const defFn = findFn(prog, "src/auth.ts", "requireUser")
    expect(await prog.symbolId(call.expression)).toBe(await prog.symbolId((defFn as ts.FunctionDeclaration).name!))
    expect<string>(sfAuth.fileName).toBe("/src/auth.ts")
  })

  test("evaluates constant boolean expressions including short-circuiting", async () => {
    const code = `
      function f(auth: boolean) {
        const cFalse = false
        const a = auth && false
        const b = false && auth
        const c = true || auth
        const d = auth || true
        const e = !false && true
        const g = auth && cFalse
        const h = auth
        return [a, b, c, d, e, g, h]
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "bool.ts", code }])
    const sf = prog.getSourceFile("bool.ts")!
    const decls = new Map<string, ts.Expression>()
    const visit = (n: ts.Node): void => {
      if (ts.isVariableDeclaration(n) && ts.isIdentifier(n.name) && n.initializer) decls.set(n.name.text, n.initializer)
      ts.forEachChild(n, visit)
    }
    visit(sf)
    expect(await prog.isKnownConstantBool(decls.get("a")!)).toBe(false)
    expect(await prog.isKnownConstantBool(decls.get("b")!)).toBe(false)
    expect(await prog.isKnownConstantBool(decls.get("c")!)).toBe(true)
    expect(await prog.isKnownConstantBool(decls.get("d")!)).toBe(true)
    expect(await prog.isKnownConstantBool(decls.get("e")!)).toBe(true)
    expect(await prog.isKnownConstantBool(decls.get("g")!)).toBe(false)
    expect(await prog.isKnownConstantBool(decls.get("h")!)).toBeUndefined()
  })

  test("reuses DataflowProgram via WeakMap and LRU caches", async () => {
    const files: DataflowFile[] = [{ path: "a.ts", code: "export const x = 1" }]
    const p1 = await getOrCreateDataflowProgram(ts, files)
    const p2 = await getOrCreateDataflowProgram(ts, files)
    expect(p1).toBe(p2)

    const cache = createDataflowProgramCache(1)
    const c1 = await cache.get(ts, [{ path: "a.ts", code: "export const x = 1" }])
    const c2 = await cache.get(ts, [{ path: "a.ts", code: "export const x = 1" }])
    expect(c1).toBe(c2)
    expect(cache.size()).toBe(1)
    await cache.get(ts, [{ path: "b.ts", code: "export const y = 2" }])
    expect(cache.size()).toBe(1)
    cache.clear()
    expect(cache.size()).toBe(0)
  })
})

describe("ts-dataflow CFG & loops", () => {
  test("models Promise.all/allSettled/race/any as concurrent where no branch dominates another", async () => {
    const code = `
      declare function auth(): Promise<boolean>
      declare function write(): Promise<void>
      async function handler() {
        await Promise.all([auth(), write()])
        await Promise.allSettled([auth(), write()])
        await Promise.race([auth(), write()])
        await Promise.any([auth(), write()])
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "conc.ts", code }])
    const graph = await buildCfg(prog, findFn(prog, "conc.ts", "handler"))
    const concOps = graph.blocks.flatMap((b) => b.ops).filter((op) => op.kind === "concurrent")
    expect(concOps.length).toBe(4)
    for (const op of concOps) {
      if (op.kind !== "concurrent") continue
      expect(op.branches.length).toBe(2)
      expect(op.branches[0]!.some(callNamed("auth"))).toBe(true)
      expect(op.branches[1]!.some(callNamed("write"))).toBe(true)
    }
    const res = await queryFactDominates<boolean>({
      graph,
      sinkBlockId: graph.exitIds[0]!,
      initialFact: false,
      transferOp: async (fact, op) => (op.kind === "call" && ts.isIdentifier(op.calleeExpr) && op.calleeExpr.text === "auth" ? true : fact),
      join: (a, b) => a && b,
      equals: (a, b) => a === b,
      factHolds: async (f) => f,
    })
    expect(res.status).toBe("refuted")
  })

  test("prunes dead constant branch so if (auth && false) return 401 does not guard next()", async () => {
    const code = `
      declare function next(): void
      function handler(auth: boolean) {
        if (auth && false) {
          return 401
        }
        next()
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "dead.ts", code }])
    const graph = await buildCfg(prog, findFn(prog, "dead.ts", "handler"))
    const nextLoc = findBlockWithOp(graph, callNamed("next"))
    const res = await queryFactDominates<boolean>({
      graph,
      sinkBlockId: nextLoc.blockId,
      sinkOpIndex: nextLoc.opIndex,
      initialFact: false,
      transferOp: async (fact, op) => (op.kind === "return" ? true : fact),
      transferEdge: async (fact, e) => (e.assume && !e.assume.negated && e.assume.condExpr.getText() === "auth && false" ? true : fact),
      join: (a, b) => a && b,
      equals: (a, b) => a === b,
      factHolds: async (f) => f,
    })
    expect(res.status).toBe("refuted")
    const entry = graph.blocks[graph.entryId]!
    expect(entry.succs.some((e) => e.kind === "true")).toBe(false)
  })

  test("nested guard inside if (auth) does not dominate next()", async () => {
    const code = `
      declare function next(): void
      function handler(auth: boolean) {
        if (auth) {
          if (!auth) return 401
        }
        next()
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "nested.ts", code }])
    const graph = await buildCfg(prog, findFn(prog, "nested.ts", "handler"))
    const nextLoc = findBlockWithOp(graph, callNamed("next"))
    const res = await queryFactDominates<boolean>({
      graph,
      sinkBlockId: nextLoc.blockId,
      sinkOpIndex: nextLoc.opIndex,
      initialFact: false,
      transferOp: async (fact, op) => (op.kind === "assume" && op.condExpr.getText() === "!auth" && op.negated ? true : fact),
      join: (a, b) => a && b,
      equals: (a, b) => a === b,
      factHolds: async (f) => f,
    })
    expect(res.status).toBe("refuted")
    expect(res.witnessBlockId).toBeDefined()
  })

  test("extracts natural loops for for, while, and do-while", async () => {
    const code = `
      function loops(n: number) {
        let sum = 0
        for (let i = 0; i < n; i++) {
          sum += i
        }
        while (sum > 0) {
          sum--
        }
        do {
          sum++
        } while (sum < 3)
        return sum
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "loops.ts", code }])
    const graph = await buildCfg(prog, findFn(prog, "loops.ts", "loops"))
    const loops = findLoops(graph)
    expect(loops.length).toBe(3)
    const guards = loops.map((l) => l.guardExpr?.getText())
    expect(guards).toEqual(["i < n", "sum > 0", "sum < 3"])
    for (const loop of loops) {
      expect(loop.backEdgeSources.length).toBeGreaterThanOrEqual(1)
      expect(loop.bodyBlocks.length).toBeGreaterThanOrEqual(2)
      expect(loop.bodyBlocks).toContain(loop.header)
      expect(loop.exitBlocks.length).toBeGreaterThanOrEqual(1)
    }
  })

  test("emits explicit unmodeled ops for unsupported constructs", async () => {
    const code = `
      function unmod(x: any, items: number[]) {
        eval("1")
        delete x.a
        Reflect.get(x, "a")
        Object.assign(x, { b: 2 })
        items.push(...items)
        x.getObj()[Math.random()] = 1
      }
      function* gen(xs: number[]) {
        yield* xs
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "unmod.ts", code }])
    const g1 = await buildCfg(prog, findFn(prog, "unmod.ts", "unmod"))
    const reasons1 = g1.blocks
      .flatMap((b) => b.ops)
      .filter((op) => op.kind === "unmodeled")
      .map((op) => op.reason)
    expect(reasons1).toContain("eval call")
    expect(reasons1).toContain("delete expression")
    expect(reasons1).toContain("Reflect call")
    expect(reasons1).toContain("Object.assign mutation")
    expect(reasons1).toContain("spread-mutate call")
    expect(reasons1).toContain("dynamic element write on unknown base")

    const g2 = await buildCfg(prog, findFn(prog, "unmod.ts", "gen"))
    const reasons2 = g2.blocks
      .flatMap((b) => b.ops)
      .filter((op) => op.kind === "unmodeled")
      .map((op) => op.reason)
    expect(reasons2).toContain("yield* delegation")
  })
})

describe("ts-dataflow facts & dominance", () => {
  test("reassignment kills reaching awaited auth definition", async () => {
    const code = `
      declare function getSession(): Promise<{ userId: string }>
      declare function sink(s: { userId: string }): void
      async function handler() {
        let s = await getSession()
        s = { userId: "sys" }
        sink(s)
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "reassign.ts", code }])
    const fn = findFn(prog, "reassign.ts", "handler")
    const graph = await buildCfg(prog, fn)
    const df = await runDataflow(prog, graph)
    const sinkLoc = findBlockWithOp(graph, callNamed("sink"))
    const state = await stateAtOp(prog, df, graph, sinkLoc.blockId, sinkLoc.opIndex)
    const sSym = (await prog.symbolId(findAllIdentifiers(fn, "s")[0]!))!
    expect(await isAwaitedResultOf(state, sSym, async (d) => d.fromCall)).toBe(false)
    expect(isUnmutatedAlias(state, sSym)).toBe(false)
  })

  test("preserves awaited auth definition when never overwritten", async () => {
    const code = `
      declare function getSession(): Promise<{ userId: string }>
      declare function sink(s: { userId: string }): void
      async function handler() {
        const s = await getSession()
        sink(s)
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "ok.ts", code }])
    const fn = findFn(prog, "ok.ts", "handler")
    const graph = await buildCfg(prog, fn)
    const df = await runDataflow(prog, graph)
    const sinkLoc = findBlockWithOp(graph, callNamed("sink"))
    const state = await stateAtOp(prog, df, graph, sinkLoc.blockId, sinkLoc.opIndex)
    const sSym = (await prog.symbolId(findAllIdentifiers(fn, "s")[0]!))!
    expect(await isAwaitedResultOf(state, sSym, async (d) => d.fromCall)).toBe(true)
    expect(isUnmutatedAlias(state, sSym)).toBe(true)
  })

  test("alias mutation kills both alias and original symbol facts", async () => {
    const code = `
      declare function sink(s: Set<string>): void
      function handler() {
        const ALLOWED = new Set<string>(["a"])
        const alias = ALLOWED
        alias.add("evil")
        sink(ALLOWED)
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "alias.ts", code }])
    const fn = findFn(prog, "alias.ts", "handler")
    const graph = await buildCfg(prog, fn)
    const df = await runDataflow(prog, graph)
    const sinkLoc = findBlockWithOp(graph, callNamed("sink"))
    const state = await stateAtOp(prog, df, graph, sinkLoc.blockId, sinkLoc.opIndex)
    const allowedSym = (await prog.symbolId(findAllIdentifiers(fn, "ALLOWED")[0]!))!
    const aliasSym = (await prog.symbolId(findAllIdentifiers(fn, "alias")[0]!))!
    expect(mayAliases(state, allowedSym).has(aliasSym)).toBe(true)
    expect(isUnmutatedAlias(state, allowedSym)).toBe(false)
    expect(isUnmutatedAlias(state, aliasSym)).toBe(false)
  })

  test("property write u.host = other kills u's validated fact", async () => {
    const code = `
      declare function fetchUrl(u: URL): void
      function handler(other: string) {
        const u = new URL("https://example.com")
        u.host = other
        fetchUrl(u)
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "url.ts", code }])
    const fn = findFn(prog, "url.ts", "handler")
    const graph = await buildCfg(prog, fn)
    const df = await runDataflow(prog, graph)
    const sinkLoc = findBlockWithOp(graph, callNamed("fetchUrl"))
    const state = await stateAtOp(prog, df, graph, sinkLoc.blockId, sinkLoc.opIndex)
    const uSym = (await prog.symbolId(findAllIdentifiers(fn, "u")[0]!))!
    expect(isUnmutatedAlias(state, uSym)).toBe(false)
  })

  test("passing mutable collection to unknown external function kills its unmutated fact", async () => {
    const code = `
      declare function unknownFn(s: Set<string>): void
      declare function sink(s: Set<string>): void
      function handler() {
        const allowed = new Set<string>(["a"])
        unknownFn(allowed)
        sink(allowed)
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "ext.ts", code }])
    const fn = findFn(prog, "ext.ts", "handler")
    const graph = await buildCfg(prog, fn)
    const df = await runDataflow(prog, graph)
    const sinkLoc = findBlockWithOp(graph, callNamed("sink"))
    const state = await stateAtOp(prog, df, graph, sinkLoc.blockId, sinkLoc.opIndex)
    const sym = (await prog.symbolId(findAllIdentifiers(fn, "allowed")[0]!))!
    expect(isUnmutatedAlias(state, sym)).toBe(false)
  })

  test("queryFactDominates returns inconclusive (never proved) when unmodeled op lies on path", async () => {
    const code = `
      declare function auth(): void
      declare function sink(): void
      function handler(x: any) {
        auth()
        eval("x")
        sink()
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "inc.ts", code }])
    const graph = await buildCfg(prog, findFn(prog, "inc.ts", "handler"))
    const sinkLoc = findBlockWithOp(graph, callNamed("sink"))
    const res = await queryFactDominates<boolean>({
      graph,
      sinkBlockId: sinkLoc.blockId,
      sinkOpIndex: sinkLoc.opIndex,
      initialFact: false,
      transferOp: async (fact, op) => (callNamed("auth")(op) ? true : fact),
      join: (a, b) => a && b,
      equals: (a, b) => a === b,
      factHolds: async (f) => f,
    })
    expect(res.status).toBe("inconclusive")
    expect(res.unmodeledReasons).toContain("eval call")
  })

  test("queryFactDominates returns proved when guard dominates all paths with zero unmodeled ops", async () => {
    const code = `
      declare function auth(): void
      declare function sink(): void
      function handler(flag: boolean) {
        if (flag) {
          auth()
        } else {
          return
        }
        sink()
      }
    `
    const prog = await createDataflowProgram(ts, [{ path: "proved.ts", code }])
    const graph = await buildCfg(prog, findFn(prog, "proved.ts", "handler"))
    const sinkLoc = findBlockWithOp(graph, callNamed("sink"))
    const res = await queryFactDominates<boolean>({
      graph,
      sinkBlockId: sinkLoc.blockId,
      sinkOpIndex: sinkLoc.opIndex,
      initialFact: false,
      transferOp: async (fact, op) => (callNamed("auth")(op) ? true : fact),
      join: (a, b) => a && b,
      equals: (a, b) => a === b,
      factHolds: async (f) => f,
    })
    expect(res.status).toBe("proved")
    expect(res.unmodeledReasons).toEqual([])
  })
})
