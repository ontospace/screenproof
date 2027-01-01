// Regression tests for structural DB/Drizzle/SQL cues, cross-file helper TOCTOU, Prisma create-first P2002, and parity-skip non-termination.
import { describe, expect, test } from "bun:test"
import { dbFrameworkPlugin } from "../src/frameworks/db/plugin"
import { prismaFrameworkPlugin } from "../src/frameworks/prisma/plugin"
import { runAutoProofs } from "../src/verify/auto-proof"

const verifyDb = async (files: readonly { readonly path: string; readonly code: string }[]) => {
  const ctx = { codeFiles: files, tsxFiles: [], allProjectPaths: files.map((f) => f.path), timeoutMs: 15_000 }
  expect(await dbFrameworkPlugin.cue(ctx)).toBe(true)
  return dbFrameworkPlugin.verify(ctx)
}

const verifyPrisma = async (files: readonly { readonly path: string; readonly code: string }[]) => {
  const ctx = { codeFiles: files, tsxFiles: [], allProjectPaths: files.map((f) => f.path), timeoutMs: 15_000 }
  expect(await prismaFrameworkPlugin.cue(ctx)).toBe(true)
  return prismaFrameworkPlugin.verify(ctx)
}

describe("DB/Prisma structural cues, helper TOCTOU, and P2002 create-first recovery", () => {
  test("1. catches cross-file helper SELECT FOR UPDATE used outside a transaction (?? null unwrap)", async () => {
    const out = await verifyDb([
      {
        path: "accountRepo.ts",
        code: `export interface DbClient {
  query<T = Record<string, unknown>>(sql: string, params?: unknown[]): Promise<{ rows: T[]; rowCount: number }>;
}
export async function getAccount(db: DbClient, accountId: string) {
  const res = await db.query<{ id: string; balance: number }>(
    "SELECT id, balance FROM accounts WHERE id = $1 FOR UPDATE",
    [accountId],
  );
  return res.rows[0] ?? null;
}`,
      },
      {
        path: "transfer.ts",
        code: `import { getAccount, type DbClient } from "./accountRepo";
export async function withdrawFromAccount(db: DbClient, accountId: string, amount: number) {
  const account = await getAccount(db, accountId);
  if (!account) throw new Error("Account not found");
  if (account.balance < amount) throw new Error("Insufficient funds");
  await db.query("UPDATE accounts SET balance = balance - $1 WHERE id = $2", [amount, accountId]);
}`,
      },
    ])
    const f = out.findings.find((x) => x.code === "db/toctou-double-spend" && x.location.startsWith("transfer.ts:"))
    expect(f?.severity).toBe("error")
    expect(f?.level).toBe("smt-proved")
    expect(f?.counterexample).toContain("Solver witness")
  }, 45_000)

  test("2. catches structural Drizzle select-check-update race without drizzle-orm import", async () => {
    const out = await verifyDb([
      {
        path: "billing/debit.ts",
        code: `declare const wallets: { id: unknown; credits: unknown };
declare function eq(col: unknown, val: unknown): unknown;
declare const db: {
  select(): { from(t: unknown): { where(cond: unknown): Promise<Array<{ id: string; credits: number }>> } };
  update(t: unknown): { set(vals: { credits: number }): { where(cond: unknown): Promise<void> } };
};
export async function spendCredits(walletId: string, cost: number) {
  const [wallet] = await db.select().from(wallets).where(eq(wallets.id, walletId));
  if (!wallet || wallet.credits < cost) throw new Error("Insufficient credits");
  await db.update(wallets).set({ credits: wallet.credits - cost }).where(eq(wallets.id, walletId));
}`,
      },
    ])
    const f = out.findings.find((x) => x.code === "db/toctou-double-spend")
    expect(f?.severity).toBe("error")
    expect(f?.level).toBe("smt-proved")
  }, 45_000)

  test("3. catches commented-out FOR UPDATE and weak WHERE stock >= 0 without pg import", async () => {
    const out = await verifyDb([
      {
        path: "inventory/reserve.ts",
        code: `interface Pool {
  query<T = Record<string, unknown>>(sql: string, params?: unknown[]): Promise<{ rows: T[]; rowCount: number }>;
}
export async function reserveStock(pool: Pool, sku: string, qty: number) {
  const current = await pool.query<{ stock: number }>(
    "SELECT stock FROM inventory WHERE sku = $1 -- FOR UPDATE",
    [sku],
  );
  if (!current.rows[0] || current.rows[0].stock < qty) throw new Error("Out of stock");
  const updated = await pool.query(
    "UPDATE inventory SET stock = stock - $1 WHERE sku = $2 AND stock >= 0",
    [qty, sku],
  );
  return { reserved: updated.rowCount > 0 };
}`,
      },
    ])
    const f = out.findings.find((x) => x.code === "db/toctou-double-spend")
    expect(f?.severity).toBe("error")
    expect(f?.level).toBe("smt-proved")
  }, 45_000)

  test("4. catches webhook ON CONFLICT keyed by event.type and proves event.id safe without pg import", async () => {
    const buggy = await verifyDb([
      {
        path: "webhooks/stripe.ts",
        code: `interface WebhookEvent { id: string; type: string; data: { invoiceId: string } }
interface Pool { query(sql: string, params?: unknown[]): Promise<{ rowCount: number }> }
declare function markInvoicePaid(invoiceId: string): Promise<void>;
export async function handleBillingWebhook(pool: Pool, event: WebhookEvent) {
  const inserted = await pool.query(
    "INSERT INTO webhook_events (dedupe_key) VALUES ($1) ON CONFLICT (dedupe_key) DO NOTHING",
    [event.type],
  );
  if (inserted.rowCount === 0) return { skipped: true };
  await markInvoicePaid(event.data.invoiceId);
  return { skipped: false };
}`,
      },
    ])
    expect(buggy.findings.some((x) => x.code === "db/webhook-non-idempotent" && x.severity === "error" && x.level === "smt-proved")).toBe(true)

    const safe = await verifyDb([
      {
        path: "webhooks/billing.ts",
        code: `interface WebhookEvent { id: string; type: string; data: { orderId: string } }
interface Pool { query<T = Record<string, unknown>>(sql: string, params?: unknown[]): Promise<{ rows: T[]; rowCount: number }> }
declare function fulfillOrder(orderId: string): Promise<void>;
export async function processPaymentWebhook(pool: Pool, event: WebhookEvent) {
  const inserted = await pool.query<{ event_id: string }>(
    "INSERT INTO processed_webhooks (event_id, received_at) VALUES ($1, NOW()) ON CONFLICT (event_id) DO NOTHING RETURNING event_id",
    [event.id],
  );
  if (inserted.rowCount === 0) return { duplicate: true };
  await fulfillOrder(event.data.orderId);
  return { duplicate: false };
}`,
      },
    ])
    expect(safe.findings).toEqual([])
    expect(safe.proved.some((p) => p.ruleId === "db/webhook-non-idempotent" && p.level === "smt-proved")).toBe(true)
    expect(safe.proved[0]?.property).toContain("preserve the identity and at-most-once effect properties")
  }, 45_000)

  test("5. catches dead P2002 branch + discarded lookup and proves valid P2002 recovery safe", async () => {
    const buggy = await verifyPrisma([
      {
        path: "users/signup.ts",
        code: `declare namespace Prisma { class PrismaClientKnownRequestError extends Error { code: string } }
interface UserRecord { id: string; email: string }
declare const prisma: { user: { create(a: { data: { email: string } }): Promise<UserRecord>; findUnique(a: { where: { email: string } }): Promise<UserRecord | null> } };
export async function registerOrLoadUser(email: string): Promise<UserRecord> {
  try {
    return await prisma.user.create({ data: { email } });
  } catch (e: unknown) {
    if (e instanceof Prisma.PrismaClientKnownRequestError && e.code === "P2002" && false) {
      const existing = await prisma.user.findUnique({ where: { email } });
      if (existing) return existing;
    }
    await prisma.user.findUnique({ where: { email } });
    throw e;
  }
}`,
      },
    ])
    const f = buggy.findings.find((x) => x.code === "prisma/find-then-create-race")
    expect(f?.severity).toBe("error")
    expect(f?.level).toBe("smt-proved")

    const safe = await verifyPrisma([
      {
        path: "customers/ensure.ts",
        code: `declare namespace Prisma { class PrismaClientKnownRequestError extends Error { code: string } }
interface Customer { id: string; externalId: string; email: string }
declare const prisma: { customer: { create(a: { data: { externalId: string; email: string } }): Promise<Customer>; findUnique(a: { where: { externalId: string } }): Promise<Customer | null> } };
export async function ensureCustomer(externalId: string, email: string): Promise<Customer> {
  try {
    return await prisma.customer.create({ data: { externalId, email } });
  } catch (e: unknown) {
    if (e instanceof Prisma.PrismaClientKnownRequestError && e.code === "P2002") {
      const existing = await prisma.customer.findUnique({ where: { externalId } });
      if (existing) return existing;
    }
    throw e;
  }
}`,
      },
    ])
    expect(safe.findings).toEqual([])
    expect(safe.proved.some((p) => p.ruleId === "prisma/find-then-create-race" && p.level === "smt-proved")).toBe(true)
  }, 45_000)

  test("6. safe atomic WHERE, optimistic CAS, and FOR UPDATE in tx stay clean with zero FPs", async () => {
    const atomic = await verifyDb([
      {
        path: "credits/spend.ts",
        code: `interface Pool { query<T = Record<string, unknown>>(sql: string, params?: unknown[]): Promise<{ rows: T[]; rowCount: number }> }
export async function debitWalletAtomic(pool: Pool, walletId: string, amount: number) {
  const result = await pool.query<{ balance: number }>(
    "UPDATE wallets SET balance = balance - $1 WHERE id = $2 AND balance >= $1 RETURNING balance",
    [amount, walletId],
  );
  if (result.rowCount === 0) throw new Error("Insufficient funds or missing wallet");
  return result.rows[0];
}`,
      },
    ])
    expect(atomic.findings).toEqual([])

    const cas = await verifyDb([
      {
        path: "orders/transition.ts",
        code: `interface Pool { query<T = Record<string, unknown>>(sql: string, params?: unknown[]): Promise<{ rows: T[]; rowCount: number }> }
export async function advanceOrderStatus(pool: Pool, orderId: string, expectedVersion: number, nextStatus: string) {
  const res = await pool.query<{ id: string; version: number }>(
    "UPDATE orders SET status = $1, version = version + 1 WHERE id = $2 AND version = $3 RETURNING id, version",
    [nextStatus, orderId, expectedVersion],
  );
  if (res.rowCount === 0) throw new Error("Optimistic concurrency conflict");
  return res.rows[0];
}`,
      },
    ])
    expect(cas.findings).toEqual([])

    const txLock = await verifyPrisma([
      {
        path: "ledger/withdraw.ts",
        code: `interface TxClient {
  $queryRaw<T = unknown>(query: TemplateStringsArray, ...values: unknown[]): Promise<T>;
  account: { update(args: { where: { id: string }; data: { balance: { decrement: number } } }): Promise<{ id: string; balance: number }> };
}
declare const prisma: { $transaction<T>(fn: (tx: TxClient) => Promise<T>): Promise<T> };
export async function withdrawSafely(accountId: string, amount: number) {
  return await prisma.$transaction(async (tx) => {
    const rows = await tx.$queryRaw<Array<{ id: string; balance: number }>>\`
      SELECT id, balance FROM accounts WHERE id = \${accountId} FOR UPDATE
    \`;
    const account = rows[0];
    if (!account) throw new Error("Account not found");
    if (account.balance < amount) throw new Error("Insufficient funds");
    return await tx.account.update({ where: { id: accountId }, data: { balance: { decrement: amount } } });
  });
}`,
      },
    ])
    expect(txLock.findings).toEqual([])
    expect(txLock.proved.some((p) => p.ruleId === "prisma/tx-client-escape" && p.level === "smt-proved")).toBe(true)
  }, 45_000)

  test("7. non-DB UI code stays out of DB cue", async () => {
    expect(
      await dbFrameworkPlugin.cue({
        codeFiles: [{ path: "src/components/List.tsx", code: 'import { useState } from "react"\nexport function List() { return document.querySelector(".item") }' }],
        tsxFiles: [],
        allProjectPaths: ["src/components/List.tsx"],
      })
    ).toBe(false)
  })
})

describe("auto-proof parity-skip and inductive non-termination witnesses", () => {
  test("replays non-termination with Z3 Float64 witnesses for parity-skip and overshoot loops", async () => {
    const code = [
      "export function stepDownToZero(x: number): number {",
      "  while (x !== 0) { x -= 2 }",
      "  return x",
      "}",
      "export function stepUpToTen(x: number): number {",
      "  while (x !== 10) { x += 3 }",
      "  return x",
      "}",
      "export function posParitySkip(x: number): number {",
      "  if (x > 0) { while (x !== 0) { x -= 2 } }",
      "  return x",
      "}",
      "export function branchedParitySkip(x: number, flag: boolean): number {",
      "  while (x !== 0) { if (flag) x -= 2; else x -= 4 }",
      "  return x",
      "}",
      "export function safeIneq(x: number): number { if (!Number.isSafeInteger(x)) return x",
      "  while (x > 0) { x -= 2 }",
      "  return x",
      "}",
      "export function safeMixedStepNonNeg(x: number): number {",
      "  if (Number.isSafeInteger(x) && x >= 0) { while (x !== 0) { if (x % 2 === 0) x -= 2; else x -= 1 } }",
      "  return x",
      "}",
      "export function negOvershootMixed(x: number): number {",
      "  while (x !== 0) { if (x % 2 === 0) x -= 2; else x -= 1 }",
      "  return x",
      "}",
    ].join("\n")
    const res = await runAutoProofs([{ path: "parity.ts", code }])
    const nt = res.findings.filter((f) => f.code === "ts/non-termination")
    for (const line of ["parity.ts:2", "parity.ts:6", "parity.ts:10", "parity.ts:14", "parity.ts:26"]) {
      const f = nt.find((x) => x.location === line)
      expect(f?.severity).toBe("error")
      expect(f?.level).toBe("smt-proved")
      expect(f?.counterexample).toContain("x =")
    }
    expect(nt.some((x) => x.location === "parity.ts:18")).toBe(false)
    expect(nt.some((x) => x.location === "parity.ts:22" && x.severity === "error")).toBe(false)
    expect(res.proved.some((p) => p.subject === "parity.ts:18" && p.property.includes("ts/non-termination"))).toBe(true)
  }, 45_000)
})

describe("Round 1 E auto-proof soundness regressions", () => {
  test("invalidates path facts across may-alias writes, switch, closures, opaque calls, and await", async () => {
    const cases: readonly { readonly path: string; readonly code: string; readonly rule: string }[] = [
      { path: "divlocal.ts", code: "export function f(a:{value:number}){const b=a; if(a.value===0)return 0;b.value=0;return 1/a.value}", rule: "ts/div-by-zero" },
      { path: "diva.ts", code: "export function f(a:{value:number}, b:{value:number}){if(a.value===0)return 0;b.value=0;return 1/a.value}", rule: "ts/div-by-zero" },
      { path: "divswitch.ts", code: "export function f(n:number,b:boolean){if(n===0)return 0;switch(b){case true: n=0;break;}return 1/n}", rule: "ts/div-by-zero" },
      { path: "divfn.ts", code: "export function f(o:{value:number},fn:()=>void){if(o.value===0)return 0;fn();return 10/o.value}", rule: "ts/div-by-zero" },
      { path: "divfn2.ts", code: "export function f(o:{value:number}){function reset(){o.value=0} if(o.value===0)return 0;reset();return 10/o.value}", rule: "ts/div-by-zero" },
      { path: "divawait.ts", code: "export async function f(o:{value:number}){if(o.value===0)return 0;await Promise.resolve();return 1/o.value}", rule: "ts/div-by-zero" },
      { path: "divclosure.ts", code: "export function f(n:number){if(n===0)return;const g=()=>1/n; n=0;return g()}", rule: "ts/div-by-zero" },
      { path: "idxpop.ts", code: "export function f(xs:string[],ys:string[]){if(!xs.length)return;ys.pop();return xs[0]}", rule: "ts/bounds-out-of-range" },
      { path: "idxescape.ts", code: "export function f(xs:string[], mutate:()=>void){if(xs.length>0){mutate();return xs[0]}}", rule: "ts/bounds-out-of-range" },
      {
        path: "nullish.ts",
        code: 'export function f(a:Map<string,string>,b:Map<string,string>){if(a.has("x")){b.delete("x");return a.get("x")!.toLowerCase()}}',
        rule: "ts/unsafe-non-null-assertion",
      },
      {
        path: "nullishalias.ts",
        code: 'export function f(a:Map<string,string>){const b=a;if(a.has("x")){b.clear();return a.get("x")!.toLowerCase()}}',
        rule: "ts/unsafe-non-null-assertion",
      },
      {
        path: "nullishcb.ts",
        code: 'export function f(a:Map<string,string>,fn:()=>void){if(a.has("x")){fn();return a.get("x")!.toLowerCase()}}',
        rule: "ts/unsafe-non-null-assertion",
      },
    ]
    const res = await runAutoProofs(cases.map((c) => ({ path: c.path, code: c.code })))
    for (const c of cases) {
      expect(res.proved.some((p) => p.subject.startsWith(`${c.path}:`))).toBe(false)
      expect(res.findings.some((f) => f.location.startsWith(`${c.path}:`) && f.code === c.rule && f.severity === "error")).toBe(true)
    }
  }, 45_000)

  test("preserves IEEE-754 semantics for nested arithmetic, subnormal mul, and fractional indices", async () => {
    const res = await runAutoProofs([
      { path: "divround.ts", code: "export function f(x:number){if (x < 1) return 0; return 5/((x+1)-x)}" },
      { path: "divsub.ts", code: "export function f(x:number){ if(x>1) return 5/((x-1)-x);return 0 }" },
      { path: "divmulus.ts", code: "export function f(x:number){ if(x!==0) return 5/(x*0.01);return 0 }" },
      { path: "idxfrac.ts", code: 'export function f(xs:string[]){if(xs.length>0)return xs[0.5];return "a"}' },
      { path: "divsafe.ts", code: "export function f(x:number){ if(x===0) return 0; return 5/x }" },
      { path: "idxgood.ts", code: "export function f(xs:string[]){for(let i=0;i<xs.length;i++){console.log(xs[i])}}" },
    ])
    for (const p of ["divround.ts", "divsub.ts", "divmulus.ts"]) {
      expect(res.proved.some((x) => x.subject.startsWith(`${p}:`))).toBe(false)
      expect(res.findings.some((x) => x.location.startsWith(`${p}:`) && x.severity === "error" && x.counterexample?.includes("divisor = 0"))).toBe(true)
    }
    expect(res.proved.some((x) => x.subject.startsWith("idxfrac.ts:"))).toBe(false)
    expect(res.findings.some((x) => x.location.startsWith("idxfrac.ts:") && x.code === "ts/bounds-out-of-range" && x.severity === "error")).toBe(true)
    expect(res.proved.some((x) => x.subject.startsWith("divsafe.ts:") && x.level === "smt-proved")).toBe(true)
    expect(res.proved.some((x) => x.subject.startsWith("idxgood.ts:") && x.property.includes("ts/non-termination") && x.level === "smt-proved")).toBe(true)
    expect(res.findings.some((x) => x.location.startsWith("idxgood.ts:"))).toBe(false)
  }, 45_000)

  test("rejects unsound recursion ranking, reconciles per-loop obligations, and accounts for collection aliasing", async () => {
    const res = await runAutoProofs([
      { path: "recgood.ts", code: "export function f(n:number):number{if(n<=0)return 0;return f(n-1)}" },
      { path: "recneg.ts", code: "export function f(n:number):number{if(n===0)return 0;return f(n-1)}" },
      { path: "recstep.ts", code: "export function f(n:number):number{if(n===0)return 0;return f(n-2)}" },
      { path: "recmixed.ts", code: "export function f(n:number):number{if(n===0)return 0;return n<0?f(n):f(n-1)}" },
      { path: "recmut.ts", code: "export function f(xs:string[]):number{if(!xs.length)return 0;return f(xs.slice(0))}" },
      { path: "lbig.ts", code: "export function f(){for(let i=9007199254740992;i<9007199254740996;i++){}}" },
      { path: "lcond.ts", code: "export function f(ok:boolean){let i=0;while(i<10){if(ok)i++}}" },
      { path: "lcont.ts", code: "export function f(stop:boolean){let i=0;while(i<10){if(stop)continue;i++}}" },
      { path: "lbound.ts", code: "export function f(n:number){for(let i=0;i<n;i++){n++}}" },
      { path: "lshift.ts", code: "export function f(xs:number[]){while(xs.length>0){xs.shift();xs.push(1)}}" },
      { path: "lboth.ts", code: "export function f(xs:number[],ys:number[]){while(xs.length>0){xs.pop();ys.push(1)}}" },
      { path: "lfinite.ts", code: "export function f(xs:number[]){while(xs.length>0){xs.pop()}}" },
    ])
    expect(res.findings.some((p) => p.location.startsWith("recgood.ts:") && p.severity === "error" && p.counterexample?.includes("n = 18014398509481984"))).toBe(true)
    expect(res.proved.some((p) => p.subject.startsWith("recgood.ts:"))).toBe(false)
    for (const p of ["recneg.ts", "recstep.ts", "recmixed.ts", "recmut.ts", "lbig.ts", "lcond.ts", "lcont.ts", "lbound.ts", "lshift.ts", "lboth.ts"]) {
      expect(res.proved.some((x) => x.subject.startsWith(`${p}:`))).toBe(false)
    }
    for (const p of ["lbig.ts", "lcond.ts", "lcont.ts", "lbound.ts", "lshift.ts"]) {
      expect(res.findings.filter((x) => x.location.startsWith(`${p}:`) && x.code === "ts/non-termination" && x.severity === "error")).toHaveLength(1)
    }
    expect(res.findings.some((x) => x.location.startsWith("lboth.ts:") && x.code === "ts/non-termination")).toBe(true)
    expect(res.proved.filter((x) => x.subject.startsWith("lfinite.ts:") && x.property.includes("ts/non-termination"))).toHaveLength(1)
    expect(res.proved.find((x) => x.subject.startsWith("lfinite.ts:"))?.level).toBe("smt-proved")
  }, 45_000)
})
