export function Poller() {
  useEffect(() => {
    const onResize = () => {}
    window.addEventListener("resize", onResize)
    const timer = setInterval(() => {}, 1000)
    return () => {
      window.removeEventListener("resize", onResize)
      clearInterval(timer)
    }
  }, [])
  return <div>Polling</div>
}
