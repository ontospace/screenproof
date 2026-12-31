import { useEffect, useRef } from "react"

/**
 * Browser performance and jank bugs:
 * - `deep/jank/forced-reflow-loop-cycle`: read `offsetHeight` then write `style.width` in a loop.
 * - `deep/jank/frame-budget-exceeded`: Z3 QF_LRA solves exact item count N* exceeding 16.67ms.
 * - `deep/jank/non-passive-scroll-listener`: blocks compositor scroll thread (auto-fixable).
 * - `deep/jank/layout-triggering-animation`: animates `left` instead of compositor `transform`.
 */
export const VirtualListScroller = ({ itemCount }: { readonly itemCount: number }) => {
  const listRef = useRef<HTMLDivElement | null>(null)

  useEffect(() => {
    const container = listRef.current
    if (!container) return

    container.animate([{ left: "0px" }, { left: "24px" }], { duration: 250 })

    const onScroll = (): void => {
      const items = document.querySelectorAll<HTMLElement>(".virtual-row")
      const raw = localStorage.getItem("row-layout")
      JSON.parse(raw || "{}")
      items.forEach((el) => {
        const h = el.offsetHeight
        el.style.width = `${h}px`
      })
    }

    window.addEventListener("scroll", onScroll)
    return () => {
      window.removeEventListener("scroll", onScroll)
    }
  }, [itemCount])

  return <div ref={listRef}>Virtual rows: {itemCount}</div>
}
