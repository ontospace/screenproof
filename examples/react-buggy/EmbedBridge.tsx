import { useEffect } from "react"

/** Demonstrates wildcard `postMessage` caught by `core/postmessage-sandbox`. */
export const EmbedBridge = ({ payload }: { readonly payload: { readonly token: string } }) => {
  useEffect(() => {
    window.parent.postMessage(payload, "*")
  }, [payload])

  return <div>Embedded bridge active</div>
}
