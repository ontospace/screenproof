export function EffectLoop() {
  const [remaining, setRemaining] = useState(5)
  //@ screenproof decreases(remaining)
  useEffect(() => {
    if (remaining > 0) {
      setRemaining(remaining - 1)
    }
  }, [remaining])
  return <div>{remaining}</div>
}
