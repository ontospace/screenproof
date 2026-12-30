export function UserCard({ id }: { id: string }) {
  const [user, setUser] = useState<unknown>(null)
  useEffect(() => {
    let cancelled = false
    const ctrl = new AbortController()
    fetch("/api/users/" + id, { signal: ctrl.signal }).then((r) => {
      if (!cancelled) {
        setUser(r)
      }
    })
    return () => {
      cancelled = true
      ctrl.abort()
    }
  }, [id])
  return <div>{String(user)}</div>
}
