import { Context, Effect, Schema } from "effect"
import { Command } from "effect/ui"

interface Gateway {
  readonly charge: (cents: number) => Effect.Effect<void>
}

const PaymentGateway = Context.Service<Gateway>("PaymentGateway")
const SandboxGateway = Context.Service<Gateway>("SandboxGateway")

// The caller expects switch semantics, but the dispatcher uses concurrent mode.
// An older result can arrive after a newer request has completed.
const dispatch = { args: { name: Schema.String, delayMs: Schema.Number }, mode: "concurrent", concurrency: "switch" } as const
export const saveProfile = Command.make("save-profile", dispatch, ({ name, delayMs }) => Effect.delay(Effect.succeed({ _tag: "Saved", name }), delayMs))

// Both keys have the same service type. Providing the sandbox key satisfies
// that type, but the checkout still looks up the missing production key.
export const runCheckout = (cents: number): Promise<void> =>
  Effect.runPromise(
    Effect.provideService(
      Effect.gen(function* () {
        const gateway = yield* PaymentGateway
        yield* gateway.charge(cents)
      }),
      SandboxGateway,
      { charge: () => Effect.void }
    )
  )
