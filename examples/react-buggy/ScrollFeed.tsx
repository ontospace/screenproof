import { useEffect, useState } from "react"

/** Demonstrates a non-passive scroll listener caught by `deep/jank/non-passive-scroll-listener`. */
export const ScrollFeed = () => {
  const [offset, setOffset] = useState(0)

  useEffect(() => {
    const onScroll = (): void => {
      setOffset(document.documentElement.scrollTop)
    }
    window.addEventListener("scroll", onScroll)
    return () => {
      window.removeEventListener("scroll", onScroll)
    }
  }, [])

  return <section>Scroll offset: {offset}px</section>
}
