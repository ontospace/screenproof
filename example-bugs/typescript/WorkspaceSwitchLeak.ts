/**
 * Multi-tenant session-purge 2-safety leak:
 * `switchTenant` clears the auth token from localStorage, but forgets to clear
 * the module-level `tenantDocs` cache and leaves an unguarded async fetch that
 * can write the previous tenant's rows into the new tenant's session.
 */
let tenantDocs: readonly string[] = []

export function recordDocs(docs: readonly string[]): void {
  tenantDocs = docs
}

export function loadWorkspaceDocs(url: string): void {
  void fetch(url)
    .then((res) => res.json() as Promise<readonly string[]>)
    .then((rows) => {
      tenantDocs = rows
    })
}

export function readDocs(): readonly string[] {
  return tenantDocs
}

export function switchTenant(): void {
  localStorage.removeItem("token")
}
