const bumpRef = (ref: { current: number }) => {
  ref.current = ref.current + 1
}

export function RefMutation() {
  const renderCount = useRef(0)
  bumpRef(renderCount)
  const snap = useSyncExternalStore(subscribeStatus, () => ({ ok: true }))
  return (
    <div>
      {renderCount.current}
      {String(snap.ok)}
    </div>
  )
}
