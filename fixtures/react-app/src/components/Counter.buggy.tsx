export function Counter() {
  const [count, setCount] = useState(0)
  const doubleIncrement = () => {
    setCount(count + 1)
    setCount(count + 1)
  }
  return <button onClick={doubleIncrement}>Count: {count}</button>
}
