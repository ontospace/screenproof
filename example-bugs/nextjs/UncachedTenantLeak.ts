// lemmascript-exempt(io-adapter): Minimal Next.js example bug illustrating cross-tenant cache leak via unstable_cache missing tenantId in key.
import { unstable_cache } from "next/cache"

declare const db: {
  readonly invoice: {
    readonly findMany: (args: { readonly where: { readonly tenantId: string } }) => Promise<readonly { readonly id: string; readonly total: number }[]>
  }
}

export const makeInvoicesLoader = (tenantId: string) =>
  // BUG: tenantId is captured from closure without appearing in cache keyParts or function parameters.
  unstable_cache(
    async () => {
      return db.invoice.findMany({ where: { tenantId } })
    },
    ["invoices"],
    { revalidate: 60 }
  )
