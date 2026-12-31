/**
 * Layout thrashing and scroll jank: mutating element height then reading offsetHeight
 * inside a loop forces synchronous layout on every iteration, and the scroll listener
 * blocks the compositor thread because `{ passive: true }` is missing.
 */
export const syncCardHeights = (cards: readonly HTMLElement[], targetHeight: number): number => {
  let maxHeight = 0
  for (const card of cards) {
    card.style.height = `${targetHeight}px`
    const measured = card.offsetHeight
    if (measured > maxHeight) maxHeight = measured
  }
  return maxHeight
}

export const trackScroll = (cards: readonly HTMLElement[], onOffset: (top: number) => void): (() => void) => {
  const onScroll = (): void => {
    for (const card of cards) {
      card.style.height = "64px"
      const measured = card.offsetHeight
      onOffset(measured)
    }
    onOffset(document.documentElement.scrollTop)
  }
  window.addEventListener("scroll", onScroll)
  return () => {
    window.removeEventListener("scroll", onScroll)
  }
}
