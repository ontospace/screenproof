/**
 * @screenproof-persistence
 * Next.js App Router POST Route Handler missing in-handler auth guard
 * (`nextjs/route-handler-auth`):
 * Relying solely on middleware.ts leaves the route handler exposed if reached
 * directly or re-routed.
 */
declare const db: {
  readonly invoice: {
    readonly create: (args: { readonly data: unknown }) => Promise<{ readonly id: string }>
  }
}

export async function POST(req: Request): Promise<Response> {
  const body = await req.json()
  const created = await db.invoice.create({ data: body })
  return Response.json(created, { status: 201 })
}
