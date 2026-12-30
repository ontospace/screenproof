export function Poller() {
  useEffect(() => {
    window.addEventListener("resize", () => {})
    setInterval(() => {}, 1000)
  }, [])
  return <div>Polling</div>
}
