import { useEffect, useState } from "react"
import { Text, View } from "react-native"

interface FeedItem {
  readonly id: string
  readonly title: string
}

/**
 * Expo / React Native screen race: navigating away before the fetch settles triggers
 * setItems on an unmounted screen, and StrictMode leaks duplicate in-flight fetches.
 */
export const FeedRefresh = ({ topic }: { readonly topic: string }) => {
  const [items, setItems] = useState<readonly FeedItem[]>([])

  useEffect(() => {
    fetch(`https://api.example.com/feed/${encodeURIComponent(topic)}`)
      .then((res) => res.json() as Promise<readonly FeedItem[]>)
      .then((rows) => {
        setItems(rows)
      })
  }, [topic])

  return (
    <View>
      <Text>
        {topic}: {items.length}
      </Text>
    </View>
  )
}
