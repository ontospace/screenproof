export function Counter() {
  const [count, setCount] = useState(0)
  const doubleIncrement = () => {
    setCount((prev) => prev + 1)
    setCount((prev) => prev + 1)
  }
  return <button onClick={doubleIncrement}>Count: {count}</button>
}
