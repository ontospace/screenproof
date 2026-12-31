/**
 * Multi-IdP OAuth callback security bugs:
 * 1. Reads `code` and `state` from the callback URL and only checks truthiness
 *    of `state` without comparing against a session-bound value (Login CSRF).
 * 2. Supports multiple identity providers without binding `state` to the issuer
 *    (RFC 9207 IdP mix-up attack).
 */
export const OIDC_PROVIDERS = {
  google: "https://accounts.google.com",
  github: "https://github.com",
} as const

export async function handleOAuthCallback(url: URL, exchangeCode: (code: string) => Promise<void>): Promise<void> {
  if (!url.pathname.includes("/oauth/callback")) return
  const code = url.searchParams.get("code")
  const state = url.searchParams.get("state")
  if (!code || !state) {
    throw new Error("Missing OAuth callback parameters")
  }
  await exchangeCode(code)
}
