"use server"

/**
 * @screenproof-persistence
 * Next.js Server Action missing auth guard (`nextjs/server-action-auth`):
 * Server Actions are public HTTP endpoints; any caller can invoke
 * `refundInvoice` without verifying a session first.
 */
declare const db: {
  readonly invoice: {
    readonly update: (args: { readonly where: { readonly id: string }; readonly data: { readonly status: string } }) => Promise<void>
  }
}

export async function refundInvoice(invoiceId: string): Promise<void> {
  await db.invoice.update({
    where: { id: invoiceId },
    data: { status: "refunded" },
  })
}
