import { afterAll, expect, test } from "bun:test"
import * as ts from "../src/lang/ts"
import { closeCompiler, parseSource } from "../src/lang/ts/client"
import { verifySecurityDeep } from "../src/verify/deep/security"

afterAll(closeCompiler)

test("tsrs JSDoc @type does not corrupt function-like body across JS/TS forms", async () => {
  const cases = [
    ["fn-type", `/** @type {WebPluginModule} */\nexport function setup(web) { return web; }`, ts.SyntaxKind.Block, "{ return web; }"],
    ["fn-union", `/** @type {A | B} */\nfunction handle(x) { return x; }`, ts.SyntaxKind.Block, "{ return x; }"],
    ["fn-fntype", `/** @type {(a: number) => string} */\nfunction fmt(x) { return String(x); }`, ts.SyntaxKind.Block, "{ return String(x); }"],
    ["fn-expr", `const g = /** @type {Handler} */ function(x) { return x; };`, ts.SyntaxKind.Block, "{ return x; }"],
    ["arrow-block", `const a = /** @type {Handler} */ (x) => { return x; };`, ts.SyntaxKind.Block, "{ return x; }"],
    ["arrow-expr", `const b = /** @type {Mapper} */ (x) => x + 1;`, ts.SyntaxKind.BinaryExpression, "x + 1"],
    ["arrow-async", `const c = /** @type {AsyncFn} */ async (x) => x;`, ts.SyntaxKind.Identifier, "x"],
    ["method-obj", `const o = { /** @type {MethodFn} */ run(x) { return x; } };`, ts.SyntaxKind.Block, "{ return x; }"],
    ["method-cls", `class C { /** @type {MethodFn} */ run(x) { return x; } }`, ts.SyntaxKind.Block, "{ return x; }"],
  ] as const

  for (const [name, code, expectedKind, expectedText] of cases) {
    const sf = await parseSource(`${name}.js`, code)
    const bodies: ts.Node[] = []
    const visit = (node: ts.Node): void => {
      if (ts.isFunctionLike(node) && !ts.isFunctionTypeNode(node)) {
        const body = (node as ts.Node & { readonly body?: ts.Node }).body
        if (body !== undefined) bodies.push(body)
      }
      ts.forEachChild(node, visit)
    }
    visit(sf)
    expect(bodies.length, name).toBe(1)
    expect(bodies[0]!.kind, `${name} kind`).toBe(expectedKind)
    expect(bodies[0]!.getText(sf), `${name} text`).toBe(expectedText)
  }

  const ambient = await parseSource("ambient.d.ts", `/** @type {T} */\ndeclare function declOnly(x: number): void;`)
  const fn = ambient.statements[0] as ts.FunctionDeclaration
  expect(fn.body).toBeUndefined()
})

test("verifySecurityDeep analyzes JSDoc-@type JS function declarations instead of crashing (buggy vs safe)", async () => {
  const buggy = `
    /** @type {WebPluginModule} */
    export async function setup(web, data) {
      "use server";
      await prisma.invoice.create({ data });
      return web;
    }
  `
  const renamedBuggy = `
    /** @type {CustomModule} */
    export async function registerPlugin(ctx, payload) {
      "use server";
      await prisma.order.create({ data: payload });
      return ctx;
    }
  `
  const safe = `
    /** @type {WebPluginModule} */
    export async function setup(web, data) {
      "use server";
      const session = await auth();
      if (!session) throw new Error("unauthorized");
      await prisma.invoice.upsert({
        where: { id: data.idempotencyKey, tenantId: session.orgId },
        create: { id: data.idempotencyKey, tenantId: session.orgId },
        update: {},
      });
      return web;
    }
  `

  const [buggyRep, renamedRep, safeRep] = await Promise.all([
    verifySecurityDeep([{ path: "src/plugins/ext.js", code: buggy }]),
    verifySecurityDeep([{ path: "src/plugins/alt.js", code: renamedBuggy }]),
    verifySecurityDeep([{ path: "src/plugins/safe.js", code: safe }]),
  ])

  expect(buggyRep.rscBoundary.findings.some((f) => f.code === "rsc/unauthenticated-server-action")).toBe(true)
  expect(renamedRep.rscBoundary.findings.some((f) => f.code === "rsc/unauthenticated-server-action")).toBe(true)
  expect(safeRep.rscBoundary.findings).toEqual([])
})
