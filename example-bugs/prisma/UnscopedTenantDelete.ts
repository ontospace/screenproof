// Example bug: Unscoped tenant delete + sensitive field leak on direct Prisma return.
import type { PrismaClient } from "@prisma/client"

export async function deleteInvoiceById(prisma: PrismaClient, invoiceId: string): Promise<void> {
  // Bug: Invoice has organizationId in schema.prisma, but where omits organizationId.
  await prisma.invoice.delete({
    where: { id: invoiceId },
  })
}

export async function getUserProfile(prisma: PrismaClient, userId: string) {
  // Bug: returns full User record including passwordHash and refreshToken.
  return prisma.user.findUnique({
    where: { id: userId },
  })
}
