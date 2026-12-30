export function UserCard({ id }: { id: string }) {
  const [user, setUser] = useState<unknown>(null)
  useEffect(() => {
    fetch("/api/users/" + id).then((r) => {
      setUser(r)
    })
  }, [id])
  return <div>{String(user)}</div>
}
