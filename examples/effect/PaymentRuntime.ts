import { Context, Effect } from "effect"

interface CommandNamespace {
  readonly Service: (config: { readonly id: string; readonly concurrency: "switch" | "queue" | "drop" | "exhaust" }) => unknown
}

declare const Command: CommandNamespace

class PaymentGateway extends Context.Tag("PaymentGateway")<PaymentGateway, { readonly charge: (cents: number) => Effect.Effect<void> }>() {}

/**
 * Effect runtime and concurrency bugs:
 * 1. Command.Service with `concurrency: "switch"` does not cancel in-flight requests,
 *    allowing an older request to overwrite a newer commit.
 * 2. PaymentGateway is yielded before Effect.runPromise with no matching Layer/provideService.
 */
export const saveProfile = Command.Service({
  id: "save-profile",
  concurrency: "switch",
})

export const runCheckout = (cents: number): Promise<void> =>
  Effect.runPromise(
    Effect.gen(function* () {
      const gateway = yield* PaymentGateway
      yield* gateway.charge(cents)
    })
  )
