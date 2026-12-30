export function EffectLoop() {
  const [count, setCount] = useState(0)
  useEffect(() => {
    setCount(count + 1)
  }, [count])
  return <div>{count}</div>
}
