// Example bug: Transaction client escape + find-then-create race in Prisma.
import type { PrismaClient } from "@prisma/client"

export async function createInvoiceWithAudit(prisma: PrismaClient, orgId: string, userId: string, slug: string, amountCents: number): Promise<void> {
  await prisma.$transaction(async (tx) => {
    await tx.invoice.create({
      data: { organizationId: orgId, userId, slug, amountCents },
    })
    // Bug: escapes to outer `prisma` client; rollback will not undo this write.
    await prisma.user.update({
      where: { id: userId },
      data: { name: "Billed" },
    })
  })
}

export async function ensureUserAccount(prisma: PrismaClient, email: string, name: string, passwordHash: string) {
  const existing = await prisma.user.findUnique({ where: { email } })
  if (!existing) {
    return prisma.user.create({
      data: { email, name, passwordHash },
    })
  }
  return existing
}
