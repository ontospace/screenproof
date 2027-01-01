import { URL } from "node:url"
import { BLOB, seq, term, type Issue, type Observation, type Site } from "./model"
import { RecordValue, type Value } from "./values"

export class BlobValue extends RecordValue {
  constructor() {
    super("Blob")
  }
}

interface BlobStep {
  readonly operation: "Create" | "Revoke" | "Dereference" | "Capture" | "Consume"
  readonly handle?: number
  readonly token: number
  readonly site: Site
  readonly via: string
  readonly time: number
}

interface BlobEntry {
  readonly id: number
  readonly url: string
  readonly site: Site
  readonly steps: BlobStep[]
  readonly captures: Set<number>
  revoked: boolean
  escaped: boolean
}

export class BlobStore {
  private readonly entries = new Map<string, BlobEntry>()
  private handle = 0
  constructor(
    readonly origin: string,
    readonly rows: Observation[],
    readonly issues: Issue[],
    readonly enabled: boolean
  ) {}

  create(site: Site, time: number): string {
    const id = this.entries.size + 1
    const url = `blob:${this.origin}/screenproof-object-${id}`
    this.entries.set(url, {
      id,
      url,
      site,
      revoked: false,
      escaped: false,
      captures: new Set(),
      steps: [{ operation: "Create", token: id, site, time, via: "URL.createObjectURL" }],
    })
    return url
  }

  private lookup(url: string, dereference = true): BlobEntry | undefined {
    try {
      const parsed = new URL(url)
      if (dereference) parsed.hash = ""
      return this.entries.get(parsed.href)
    } catch {
      return undefined
    }
  }

  tracks(url: string): boolean {
    return this.lookup(url) !== undefined
  }

  revoked(url: string): boolean {
    return this.lookup(url)?.revoked ?? false
  }

  revoke(url: string, site: Site, time: number): void {
    // Removal serializes the full URL. The fetch resolver separately
    // excludes its fragment when finding the resource.
    const entry = this.lookup(url, false)
    if (!entry) return
    entry.steps.push({ operation: "Revoke", token: entry.id, via: "URL.revokeObjectURL", site, time })
    entry.revoked = true
  }

  capture(url: string, site: Site, time: number): number | undefined {
    const entry = this.lookup(url)
    if (!entry) return undefined
    const handle = ++this.handle
    entry.steps.push({ operation: "Capture", token: entry.id, handle, via: "Request URL capture", site, time })
    if (!entry.revoked) entry.captures.add(handle)
    return handle
  }

  acquire(url: string, via: string, site: Site, time: number, handle?: number): boolean {
    const entry = this.lookup(url)
    if (!entry) return false
    const op = handle === undefined ? { operation: "Dereference" as const } : { operation: "Consume" as const, handle }
    entry.steps.push({ ...op, token: entry.id, via, site, time })
    if (this.enabled && entry.steps.length <= 24) {
      this.rows.push({
        rule: BLOB,
        site,
        obligation: "Blob URL dereference",
        proposition: term("BlobUseComesBeforeRelease", this.encode(entry), entry.id),
        property: "The consumer resolves a live Blob URL or uses a request that already captured it.",
        violation: "The consumer cannot resolve the Blob URL after revocation.",
        model: { token: entry.id, url: entry.url, consumer: via, steps: [...entry.steps] },
      })
    } else if (this.enabled) this.issues.push({ rule: BLOB, site, reason: "The object URL trace exceeds 24 lifecycle operations." })
    return handle === undefined ? !entry.revoked : entry.captures.has(handle)
  }

  transfer(value: Value, visited = new Set<Value>()): void {
    if (visited.has(value)) return
    visited.add(value)
    if (typeof value === "string") {
      const entry = this.lookup(value)
      if (entry !== undefined) entry.escaped = true
    } else if (Array.isArray(value)) {
      for (const item of value) this.transfer(item, visited)
    } else if (value instanceof RecordValue && value.type === "Object") {
      for (const field of value.fields.values()) this.transfer(field, visited)
    }
  }

  uncertain(url: string, site: Site, reason: string): void {
    if (this.enabled && this.lookup(url)) this.issues.push({ rule: BLOB, site, reason })
  }

  finish(): void {
    if (!this.enabled) return
    for (const entry of this.entries.values()) {
      if (entry.escaped && !entry.revoked) {
        this.issues.push({ rule: BLOB, site: entry.site, reason: "The object URL is returned to a caller outside the projected ownership boundary." })
        continue
      }
      if (entry.steps.length > 24) {
        this.issues.push({ rule: BLOB, site: entry.site, reason: "The object URL trace exceeds 24 lifecycle operations." })
        continue
      }
      this.rows.push({
        rule: BLOB,
        site: entry.site,
        obligation: "Blob URL lifetime",
        proposition: term("BlobEventuallyReleased", this.encode(entry), entry.id),
        property: "The Blob URL is released when its modeled use and cleanup finish.",
        violation: "The Blob URL is still registered after the modeled use and cleanup finish in the live document.",
        model: { token: entry.id, url: entry.url, steps: [...entry.steps], boundary: "live document before automatic unload cleanup" },
      })
    }
  }

  private encode(entry: BlobEntry): string {
    return seq(entry.steps.map(({ operation, token, handle }) => (handle === undefined ? term(operation, token) : term(operation, token, handle))))
  }
}
