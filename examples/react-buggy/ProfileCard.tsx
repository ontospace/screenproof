import { useEffect, useState } from "react"

interface Profile {
  readonly name: string
}

/** Demonstrates an async `useEffect` unmount race caught by `react/async-unmount-race`. */
export const ProfileCard = ({ userId }: { readonly userId: string }) => {
  const [profile, setProfile] = useState<Profile | null>(null)

  useEffect(() => {
    fetch(`/api/users/${encodeURIComponent(userId)}`)
      .then((res) => res.json() as Promise<Profile>)
      .then((data) => {
        setProfile(data)
      })
  }, [userId])

  return <div>{profile ? profile.name : "Loading..."}</div>
}
