// Unit tests for the deep security formal verification suite.
import { describe, expect, test } from "bun:test"
import { verifyAuthProtocol, verifyPermissionXsLeak, verifyRscBoundary, verifySecurityDeep, verifyTenantPurge } from "../src/verify/deep/security/index"

describe("tenant-purge 2-safety verification", () => {
  test("catches uncleared Zustand, Redux, Jotai, Context, QueryClient, Map, localStorage, indexedDB, Cache API, and stale fetch/WebSocket writes", async () => {
    const report = await verifyTenantPurge([
      {
        path: "src/stores.ts",
        code: `
          import { create } from "zustand"
          import { createSlice } from "@reduxjs/toolkit"
          import { atom } from "jotai"
          import { createContext } from "react"
          import { QueryClient } from "@tanstack/react-query"
          export const useDocStore = create((set) => ({ docs: [], setDocs: (docs: string[]) => set({ docs }) }))
          export const billingSlice = createSlice({ name: "billing", initialState: { items: [] }, reducers: {} })
          export const profileAtom = atom({ name: "" })
          export const TenantCtx = createContext(null)
          export const queryClient = new QueryClient()
          const cacheMap = new Map<string, string>()
          let activeDraft = ""
          export function saveDraft(val: string) {
            activeDraft = val
            localStorage.setItem("draft", val)
            sessionStorage.setItem("tab-filter", val)
            indexedDB.open("app-docs")
            caches.open("api-cache")
            cacheMap.set("latest", val)
          }
          export function loadAsync(url: string, ws: WebSocket) {
            fetch(url).then((r) => r.json()).then((d) => useDocStore.setState({ docs: d }))
            ws.onmessage = (e) => {
              useDocStore.setState({ docs: [e.data] })
            }
          }
        `,
      },
      {
        path: "src/auth.ts",
        code: `
          export function switchTenant(nextId: string) {
            localStorage.setItem("token", nextId)
          }
        `,
      },
    ])

    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.findings.length).toBeGreaterThanOrEqual(8)
    const names = report.findings.map((f) => f.stateName)
    expect(names.some((n) => n.includes("useDocStore"))).toBe(true)
    expect(names.some((n) => n.includes("billing"))).toBe(true)
    expect(names.some((n) => n.includes("profileAtom"))).toBe(true)
    expect(names.some((n) => n.includes("TenantCtx"))).toBe(true)
    expect(names.some((n) => n.includes("queryClient"))).toBe(true)
    expect(names.some((n) => n.includes("draft"))).toBe(true)
    expect(names.some((n) => n.includes("app-docs"))).toBe(true)
    expect(names.some((n) => n.includes("api-cache"))).toBe(true)
    expect(report.findings.some((f) => f.code === "tenant-purge/stale-async-write")).toBe(true)
    expect(report.findings[0]?.witnessSteps.length).toBe(4)
  })

  test("catches partial-path clear in switchTenant early return", async () => {
    const report = await verifyTenantPurge([
      {
        path: "src/state.ts",
        code: `
          import { create } from "zustand"
          export const useOrgStore = create((set) => ({ items: [], reset: () => set({ items: [] }) }))
          export function switchTenant(skip: boolean) {
            if (skip) {
              return
            }
            useOrgStore.getState().reset()
          }
        `,
      },
    ])
    expect(report.ok).toBe(false)
    expect(report.findings.some((f) => f.code === "tenant-purge/partial-path-clear")).toBe(true)
  })

  test("passes clean app with full reset, tenant keying, and AbortSignal/epoch guards", async () => {
    const report = await verifyTenantPurge([
      {
        path: "src/clean-state.ts",
        code: `
          import { QueryClient } from "@tanstack/react-query"
          import { create } from "zustand"
          export const useOrgStore = create((set) => ({ items: [], reset: () => set({ items: [] }) }))
          export const queryClient = new QueryClient()
          const cacheMap = new Map<string, string>()
          export function saveForTenant(tenantId: string, val: string) {
            cacheMap.set(tenantId + ":doc", val)
            localStorage.setItem("draft:" + tenantId, val)
            indexedDB.open("docs-" + tenantId)
            caches.open("api-" + tenantId)
          }
          export function logout() {
            useOrgStore.getState().reset()
            queryClient.clear()
          }
          export async function loadSafe(url: string, controller: AbortController) {
            const res = await fetch(url, { signal: controller.signal })
            if (controller.signal.aborted) return
            const data = await res.json()
            useOrgStore.setState({ items: data })
          }
        `,
      },
    ])
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe("smt-proved")
  })
})

describe("rsc-boundary cache invalidation, authority, Flight leak, and idempotency", () => {
  test("catches Z3 QF_SLIA tag mismatch, unauthenticated Server Action, Flight secret leak, and non-idempotent create", async () => {
    const report = await verifyRscBoundary([
      {
        path: "app/ClientCard.tsx",
        code: `
          "use client"
          export function ClientCard(props: { passwordHash: string; user: unknown }) {
            return <div>{props.passwordHash}</div>
          }
        `,
      },
      {
        path: "app/invoices/page.tsx",
        code: `
          import { cacheTag } from "next/cache"
          import { ClientCard } from "../ClientCard"
          export async function getOrgInvoices(orgId: string) {
            "use cache"
            cacheTag("org:" + orgId + ":invoices")
            return prisma.invoice.findMany({ where: { orgId } })
          }
          export async function ProfilePage(id: string) {
            const user = await prisma.user.findUnique({ where: { id } })
            return <ClientCard passwordHash={user.passwordHash} user={user} />
          }
        `,
      },
      {
        path: "app/actions/invoices.ts",
        code: `
          "use server"
          import { revalidateTag } from "next/cache"
          export async function updateInvoice(id: string, paid: boolean) {
            await prisma.invoice.update({ where: { id }, data: { paid } })
            revalidateTag("invoice:" + id)
          }
          export async function createInvoice(orgId: string, amount: number) {
            const session = await auth()
            if (!session) throw new Error("unauthorized")
            await prisma.invoice.create({ data: { orgId: session.orgId, amount } })
            revalidateTag("org:" + orgId + ":invoices")
          }
        `,
      },
    ])

    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("smt-proved")
    expect(report.findings.some((f) => f.code === "rsc/cache-invalidation-mismatch")).toBe(true)
    expect(report.findings.some((f) => f.code === "rsc/unauthenticated-server-action")).toBe(true)
    expect(report.findings.some((f) => f.code === "rsc/flight-secret-leak")).toBe(true)
    expect(report.findings.some((f) => f.code === "rsc/non-idempotent-action")).toBe(true)
    const mismatch = report.findings.find((f) => f.code === "rsc/cache-invalidation-mismatch")
    expect(mismatch?.witness).toContain("Z3 QF_SLIA")
  })

  test("passes clean RSC cache invalidation, auth, tenant scoping, safe DTO, and idempotency", async () => {
    const report = await verifyRscBoundary([
      {
        path: "app/SafeCard.tsx",
        code: `
          "use client"
          export function SafeCard(props: { name: string }) {
            return <div>{props.name}</div>
          }
        `,
      },
      {
        path: "app/invoices/page.tsx",
        code: `
          import { cacheTag } from "next/cache"
          import { SafeCard } from "../SafeCard"
          export async function getOrgInvoices(orgId: string) {
            "use cache"
            cacheTag("org:" + orgId + ":invoices")
            return prisma.invoice.findMany({ where: { orgId } })
          }
          export async function ProfilePage(id: string) {
            const user = await prisma.user.findUnique({ where: { id }, select: { id: true, name: true } })
            return <SafeCard name={user.name} />
          }
        `,
      },
      {
        path: "app/actions/invoices.ts",
        code: `
          "use server"
          import { revalidateTag } from "next/cache"
          export async function updateInvoice(id: string, paid: boolean) {
            const session = await auth()
            if (!session) throw new Error("unauthorized")
            await prisma.invoice.update({ where: { id, orgId: session.orgId }, data: { paid } })
            revalidateTag("org:" + session.orgId + ":invoices")
          }
          export async function createInvoice(idempotencyKey: string, amount: number) {
            const session = await auth()
            if (!session) throw new Error("unauthorized")
            await prisma.invoice.upsert({ where: { idempotencyKey }, create: { orgId: session.orgId, amount, idempotencyKey }, update: {} })
            revalidateTag("org:" + session.orgId + ":invoices")
          }
        `,
      },
    ])

    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe("smt-proved")
  })
  test("structural auth: flags empty auth() stub and proves guarded loadPrincipal() safe", async () => {
    const stub = await verifyRscBoundary([
      { path: "app/actions/stub.ts", code: `"use server"\nasync function auth() {}\nexport async function act(id: string) { await auth(); await db.update("items").set({ id }) }` },
    ])
    expect(stub.findings.some((f) => f.code === "rsc/unauthenticated-server-action")).toBe(true)
    const safe = await verifyRscBoundary([
      {
        path: "app/actions/safe.ts",
        code: `"use server"\nexport async function act(id: string) { const who = await loadPrincipal(); if (who === null || !who.admin) throw new Error("denied"); await db.update("items").set({ id, userId: who.id }) }`,
      },
    ])
    expect(safe.mutations[0]?.hasAuthDominance).toBe(true)
    expect(safe.findings.some((f) => f.code === "rsc/unauthenticated-server-action")).toBe(false)
  })
})

describe("auth-protocol symbolic Web-Attacker", () => {
  test("catches Login CSRF, RFC 9207 IdP Mix-Up, PKCE downgrade/leak, popup hijack, and WebAuthn flaws", async () => {
    const report = await verifyAuthProtocol([
      {
        path: "src/oauth/providers.ts",
        code: `export const providers = { google: "https://accounts.google.com", github: "https://github.com" }`,
      },
      {
        path: "src/oauth/login.ts",
        code: `
          export function startLogin(url: URL, verifier: string) {
            url.searchParams.set("response_type", "code")
            url.searchParams.set("code_challenge_method", "plain")
            url.searchParams.set("code_verifier", verifier)
          }
        `,
      },
      {
        path: "src/oauth/callback.ts",
        code: `
          export function handleCallback(params: URLSearchParams) {
            const code = params.get("code")
            if (params.get("state")) {
              window.opener.postMessage({ code }, "*")
            }
          }
          export function listenPopup() {
            window.addEventListener("message", (e) => {
              exchangeCode(e.data.code)
            })
          }
        `,
      },
      {
        path: "src/webauthn/verify.ts",
        code: `
          export async function verifyStepUp(response: unknown, challenge: string) {
            return verifyAuthenticationResponse({ response, expectedChallenge: challenge })
          }
        `,
      },
    ])

    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("smt-proved")
    const codes = new Set(report.findings.map((f) => f.code))
    expect(codes.has("auth/login-csrf")).toBe(true)
    expect(codes.has("auth/idp-mixup")).toBe(true)
    expect(codes.has("auth/pkce-downgrade")).toBe(true)
    expect(codes.has("auth/pkce-verifier-leak")).toBe(true)
    expect(codes.has("auth/popup-postmessage-wildcard")).toBe(true)
    expect(codes.has("auth/popup-message-unverified")).toBe(true)
    expect(codes.has("auth/webauthn-missing-origin")).toBe(true)
    expect(codes.has("auth/webauthn-missing-rpid")).toBe(true)
    expect(codes.has("auth/webauthn-challenge-replay")).toBe(true)
    expect(codes.has("auth/webauthn-missing-uv")).toBe(true)
    expect(report.findings.every((f) => f.trace.length >= 3)).toBe(true)
  })

  test("passes hardened OAuth/OIDC/PKCE/popup/WebAuthn implementation", async () => {
    const report = await verifyAuthProtocol([
      {
        path: "src/oauth/providers.ts",
        code: `export const providers = { google: "https://accounts.google.com", github: "https://github.com" }`,
      },
      {
        path: "src/oauth/login.ts",
        code: `
          export function startLogin(url: URL, challenge: string) {
            url.searchParams.set("response_type", "code")
            url.searchParams.set("code_challenge", challenge)
            url.searchParams.set("code_challenge_method", "S256")
          }
        `,
      },
      {
        path: "src/oauth/callback.ts",
        code: `
          export function handleCallback(params: URLSearchParams, selfOrigin: string) {
            const code = params.get("code")
            const state = params.get("state")
            const iss = params.get("iss")
            const stored = JSON.parse(sessionStorage.getItem("oauth_state") || "{}")
            if (!stored.state || state !== stored.state || stored.issuer !== iss) {
              throw new Error("Invalid state or issuer")
            }
            window.opener.postMessage({ code }, selfOrigin)
          }
          export function listenPopup(popup: Window, selfOrigin: string) {
            window.addEventListener("message", (e) => {
              if (e.origin !== selfOrigin || e.source !== popup) return
              exchangeCode(e.data.code)
            })
          }
        `,
      },
      {
        path: "src/webauthn/verify.ts",
        code: `
          export async function verifyStepUp(response: unknown, challengeId: string, expectedChallenge: string) {
            const res = await verifyAuthenticationResponse({
              response,
              expectedChallenge,
              expectedOrigin: "https://app.example.com",
              expectedRPID: "app.example.com",
              requireUserVerification: true,
            })
            await deleteChallenge(challengeId)
            return res
          }
        `,
      },
    ])

    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe("smt-proved")
  })
})

describe("permission-xsleak refinement and XS-Leak oracles", () => {
  test("catches client-only SSR guard, RBAC UI-vs-action drift, frame-count oracle, and redirect/fragment oracle", async () => {
    const report = await verifyPermissionXsLeak([
      {
        path: "app/admin/page.tsx",
        code: `
          export async function AdminPage() {
            const auditLogs = await prisma.auditLog.findMany()
            return <AdminGuard><AuditTable rows={auditLogs} /></AdminGuard>
          }
        `,
      },
      {
        path: "app/admin/Toolbar.tsx",
        code: `
          export function Toolbar({ role, userId }: { role: string; userId: string }) {
            return (
              <div onKeyDown={() => fetch("/api/users/" + userId, { method: "DELETE" })}>
                {role === "admin" && (
                  <button onClick={() => fetch("/api/users/" + userId, { method: "DELETE" })}>Delete</button>
                )}
              </div>
            )
          }
        `,
      },
      {
        path: "app/search/Results.tsx",
        code: `
          export function Results({ results }: { results: { id: string; url: string }[] }) {
            return <div>{results.map((r) => <iframe key={r.id} src={r.url} />)}</div>
          }
        `,
      },
      {
        path: "app/lookup/route.ts",
        code: `
          export async function GET(exists: boolean) {
            if (exists) {
              return redirect("/status#found")
            } else {
              return redirect("/status#missing")
            }
          }
        `,
      },
    ])

    expect(report.ok).toBe(false)
    expect(report.proofLevel).toBe("smt-proved")
    const codes = new Set(report.findings.map((f) => f.code))
    expect(codes.has("perm/client-only-guard")).toBe(true)
    expect(codes.has("perm/rbac-ui-action-drift")).toBe(true)
    expect(codes.has("xsleak/frame-count-oracle")).toBe(true)
    expect(codes.has("xsleak/redirect-fragment-oracle")).toBe(true)
  })

  test("passes hardened SSR auth, uniform RBAC guards, and XS-Leak-free UI", async () => {
    const report = await verifyPermissionXsLeak([
      {
        path: "app/admin/page.tsx",
        code: `
          export async function AdminPage() {
            const session = await auth()
            if (!session || session.user.role !== "admin") {
              redirect("/login")
            }
            const auditLogs = await prisma.auditLog.findMany()
            return <AuditTable rows={auditLogs} />
          }
        `,
      },
      {
        path: "app/admin/Toolbar.tsx",
        code: `
          export function Toolbar({ role, userId }: { role: string; userId: string }) {
            const isAdmin = role === "admin"
            const onDelete = () => {
              if (!isAdmin) return
              fetch("/api/users/" + userId, { method: "DELETE" })
            }
            return (
              <div onKeyDown={onDelete}>
                {role === "admin" && <button onClick={onDelete}>Delete</button>}
              </div>
            )
          }
        `,
      },
    ])

    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.proofLevel).toBe("smt-proved")
  })
})

describe("verifySecurityDeep unified barrel", () => {
  test("aggregates all 4 deep security checks with unified receipts and trust boundaries", async () => {
    const report = await verifySecurityDeep([{ path: "src/clean.ts", code: `export const getHealth = () => ({ ok: true })` }])
    expect(report.ok).toBe(true)
    expect(report.findings).toHaveLength(0)
    expect(report.receipts).toHaveLength(4)
    expect(report.trustBoundary.length).toBeGreaterThanOrEqual(4)
  })

  test("uses explicit fallback to static-ir-proved when z3Path is missing", async () => {
    const report = await verifySecurityDeep(
      [
        {
          path: "src/oauth/callback.ts",
          code: `export function cb(params: URLSearchParams) { const code = params.get("code"); if (params.get("state")) return code; return null }`,
        },
      ],
      { z3Path: "/nonexistent/z3-binary" }
    )
    expect(report.ok).toBe(false)
    expect(report.authProtocol.proofLevel).toBe("static-ir-proved")
    expect(report.proofLevel).toBe("static-ir-proved")
    expect(report.findings.some((f) => f.code === "auth/login-csrf")).toBe(true)
  })

  test("regression: fixture/test logout does not poison unrelated production modules", async () => {
    const report = await verifyTenantPurge([
      { path: "js/tests/fixtures/castle.ts", code: `export function logout() { return true }` },
      { path: "host/web-js/facts.ts", code: `let cached = 0; export function bump() { cached += 1 }` },
    ])
    expect(report.findings.filter((f) => f.code === "tenant-purge/uncleared-state")).toHaveLength(0)
  })

  test("regression R3: ignores constant Set allowlists, BroadcastChannel/Worker onmessage, Playwright hooks, and static SFX loaders", async () => {
    const report = await verifyTenantPurge([
      {
        path: "src/schema.ts",
        code: `
          export const TENANT_FIELD_NAMES = new Set(["tenantId", "organizationId", "orgId", "workspaceId"])
          export const READONLY_FIELDS: ReadonlySet<string> = new Set(["tenantId"])
        `,
      },
      {
        path: "src/comms.ts",
        code: `
          export function waitBroadcast(ch: BroadcastChannel, resolve: (v: string) => void) {
            const settle = (v: string) => resolve(v)
            ch.onmessage = (e) => { settle(e.data) }
          }
          globalThis.onmessage = (e: MessageEvent) => { last = e.data }
          export async function loadSfx(prefix: string, name: string, sfxBuffers: Map<string, ArrayBuffer>) {
            const res = await fetch(prefix + name + ".mp3")
            sfxBuffers.set(name, await res.arrayBuffer())
          }
          export async function seedQa(page: any) {
            await page.route("**/*", async (r: any) => {
              await page.addInitScript(() => localStorage.setItem("seed", "1"))
              await r.continue()
            })
          }
        `,
      },
    ])
    expect(report.stateCells).toHaveLength(0)
    expect(report.proved).toHaveLength(0)
    expect(report.findings).toHaveLength(0)
  })

  test("regression R3: does not fabricate RBAC permissions from FN names", async () => {
    const report = await verifyPermissionXsLeak([
      {
        path: "web/src/Settings.tsx",
        code: `
          export function Settings({ can, removeKey, k }: any) {
            return (
              <div>
                {can("approvals") && <button onClick={() => void removeKey(k)}>Revoke</button>}
                <button onClick={() => void removeKey(k)}>Remove</button>
              </div>
            )
          }
        `,
      },
    ])
    expect(report.findings.filter((f) => f.code === "perm/rbac-ui-action-drift")).toHaveLength(0)
  })

  test("regression R3: inter-procedural caller consumeChallenge clears webauthn-challenge-replay", async () => {
    const report = await verifyAuthProtocol([
      {
        path: "api/src/auth/webauthn.ts",
        code: `
          export async function verifyRegistration(response: unknown, expectedChallenge: string) {
            return verifyRegistrationResponse({
              response,
              expectedChallenge,
              expectedOrigin: "https://app.example.com",
              expectedRPID: "app.example.com",
            })
          }
        `,
      },
      {
        path: "api/src/routes/auth.ts",
        code: `
          import { verifyRegistration } from "../auth/webauthn"
          export async function registerRoute(env: any, b: any) {
            const row = await consumeChallenge(env, b.challengeId, "register")
            return verifyRegistration(b.resp, row.challenge)
          }
        `,
      },
    ])
    expect(report.findings.filter((f) => f.code === "auth/webauthn-challenge-replay")).toHaveLength(0)
  })
})
