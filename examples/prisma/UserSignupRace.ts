// Example bugs: Prisma find-then-create race and sensitive field leak.
import type { PrismaClient } from "@prisma/client"

export async function registerUserByEmail(prisma: PrismaClient, email: string, name: string, passwordHash: string) {
  // Bug: findUnique followed by create races under concurrent signups (`prisma/find-then-create-race`).
  const existing = await prisma.user.findUnique({ where: { email } })
  if (!existing) {
    return prisma.user.create({
      data: { email, name, passwordHash },
    })
  }
  return existing
}

export async function fetchAccountProfile(prisma: PrismaClient, userId: string) {
  // Bug: returns full User record including passwordHash and refreshToken (`prisma/sensitive-field-leak`).
  return prisma.user.findUnique({
    where: { id: userId },
  })
}
