import { startTransition, useState } from "react"

declare const savePreferences: (theme: string) => Promise<void>

/**
 * React 19 async `startTransition` scope loss:
 * State updates after `await` leave the transition scope unless wrapped in
 * a nested `startTransition(() => setSaved(true))`.
 */
export const ThemeSaver = () => {
  const [saved, setSaved] = useState(false)

  const handleSave = (): void => {
    startTransition(async () => {
      await savePreferences("dark")
      setSaved(true)
    })
  }

  return (
    <button type="button" onClick={handleSave}>
      {saved ? "Saved" : "Save theme"}
    </button>
  )
}
