const cachedStatus = { ok: true }
const getStatusSnapshot = () => cachedStatus

export function RefMutation() {
  const renderCount = useRef(0)
  const snap = useSyncExternalStore(subscribeStatus, getStatusSnapshot, getStatusSnapshot)
  useEffect(() => {
    renderCount.current = renderCount.current + 1
  }, [])
  return <div>{String(snap.ok)}</div>
}
