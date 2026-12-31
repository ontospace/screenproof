/**
 * Prototype pollution via untrusted webhook JSON merge (`core/proto-clobber`):
 * Copying dynamic keys from an incoming webhook payload onto a plain object
 * without rejecting `__proto__`, `constructor`, or `prototype` lets attackers
 * pollute `Object.prototype` across the process.
 */
export function mergeWebhookMetadata(target: Record<string, unknown>, payload: Record<string, unknown>): void {
  for (const key of Object.keys(payload)) {
    target[key] = payload[key]
  }
}
