// lemmascript-exempt(io-adapter): Minimal Next.js example bug illustrating redirect() swallowed inside try/catch without rethrowing.
import { redirect } from "next/navigation"

declare const loadProfile: (id: string) => Promise<{ readonly id: string } | null>

export async function openProfile(id: string): Promise<{ readonly error: string } | undefined> {
  try {
    const profile = await loadProfile(id)
    if (profile === null) {
      // BUG: Next.js redirect() throws a control-flow error that this catch block swallows.
      redirect("/login")
    }
    return undefined
  } catch {
    return { error: "Could not load profile" }
  }
}
