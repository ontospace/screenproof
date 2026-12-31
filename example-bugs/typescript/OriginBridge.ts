/**
 * Cross-origin bypass: checking `event.origin.includes(...)` accepts lookalike
 * domains such as `https://app.example.com.attacker.test` and `https://attacker.app.example.com`.
 */
export const attachOriginBridge = (onTrustedMessage: (data: unknown) => void): void => {
  window.addEventListener("message", (event: MessageEvent) => {
    if (!event.origin.includes("app.example.com")) return
    onTrustedMessage(event.data)
  })
}
