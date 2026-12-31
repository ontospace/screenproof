// Example bug: TOCTOU double-spend during checkout + non-idempotent webhook fulfillment.
import type { PrismaClient } from "@prisma/client"
import type Stripe from "stripe"

export async function checkoutCredits(prisma: PrismaClient, userId: string, amount: number): Promise<void> {
  const wallet = await prisma.wallet.findUnique({ where: { id: userId } })
  if (!wallet || wallet.balance < amount) {
    throw new Error("Insufficient balance")
  }
  await prisma.wallet.update({
    where: { id: userId },
    data: { balance: { decrement: amount } },
  })
}

export async function handleStripeWebhook(stripe: Stripe, prisma: PrismaClient, rawBody: string, sig: string, secret: string): Promise<void> {
  const event = stripe.webhooks.constructEvent(rawBody, sig, secret)
  if (event.type === "checkout.session.completed") {
    await prisma.order.create({
      data: { externalId: event.id, status: "paid" },
    })
  }
}
