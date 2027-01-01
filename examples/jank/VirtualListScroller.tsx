import { useEffect, useRef } from "react"

/**
 * Browser performance and jank bugs:
 * - `deep/jank/forced-reflow-loop-cycle`: read `offsetHeight` then write `style.width` in a loop.
 * - `deep/jank/frame-budget-exceeded`: model the item count at which the estimated frame cost exceeds 16.67 ms.
 * - `deep/jank/non-passive-scroll-listener`: the browser must wait for a cancelable wheel handler.
 * - `deep/jank/layout-triggering-animation`: animates `left` instead of compositor `transform`.
 */
export const VirtualListScroller = ({ itemCount }: { readonly itemCount: number }) => {
  const listRef = useRef<HTMLDivElement | null>(null)

  useEffect(() => {
    const container = listRef.current
    if (!container) return

    container.animate([{ left: "0px" }, { left: "24px" }], { duration: 250 })

    const onWheel = (): void => {
      const items = document.querySelectorAll<HTMLElement>(".virtual-row")
      const raw = localStorage.getItem("row-layout")
      JSON.parse(raw || "{}")
      items.forEach((el) => {
        const h = el.offsetHeight
        el.style.width = `${h}px`
      })
    }

    container.addEventListener("wheel", onWheel, { passive: false })
    return () => {
      container.removeEventListener("wheel", onWheel)
    }
  }, [itemCount])

  return <div ref={listRef}>Virtual rows: {itemCount}</div>
}
