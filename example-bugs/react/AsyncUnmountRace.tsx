import { useEffect, useState } from "react"

interface UserProfile {
  readonly id: string
  readonly displayName: string
}

/**
 * Unmount race and StrictMode leak: the fetch resolves after userId changes or unmount,
 * updating stale state, and leaves duplicate requests in flight on double-mount.
 */
export const AsyncUnmountRace = ({ userId }: { readonly userId: string }) => {
  const [profile, setProfile] = useState<UserProfile | null>(null)

  useEffect(() => {
    fetch(`/api/users/${encodeURIComponent(userId)}`)
      .then((res) => res.json() as Promise<UserProfile>)
      .then((data) => {
        setProfile(data)
      })
  }, [userId])

  return <article>{profile ? profile.displayName : "Loading profile..."}</article>
}
