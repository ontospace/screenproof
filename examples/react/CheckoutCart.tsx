import { useEffect, useState } from "react"

interface CartSummary {
  readonly totalCents: number
  readonly itemCount: number
}

/**
 * Real-world React checkout cart combining three classic bugs:
 * - `react/lost-updates`: batched `setQuantity(quantity + 1)` calls (auto-fixable).
 * - `react/async-unmount-race`: async `useEffect` sets state without abort/cleanup.
 * - `deep/concurrency/stale-response-overwrite`: slower earlier fetch overwrites newer cart total.
 */
export const CheckoutCart = ({ cartId }: { readonly cartId: string }) => {
  const [quantity, setQuantity] = useState(1)
  const [summary, setSummary] = useState<CartSummary | null>(null)
  const [loading, setLoading] = useState(false)

  const addBundle = (): void => {
    setQuantity(quantity + 1)
    setQuantity(quantity + 1)
  }

  useEffect(() => {
    const loadCart = async (): Promise<void> => {
      setLoading(true)
      try {
        const res = await fetch(`/api/carts/${encodeURIComponent(cartId)}`)
        const data = (await res.json()) as CartSummary
        setSummary(data)
      } finally {
        setLoading(false)
      }
    }
    void loadCart()
  }, [cartId])

  return (
    <section>
      <p>Quantity: {quantity}</p>
      <p>{loading ? "Calculating..." : `Total: ${summary ? summary.totalCents : 0}c`}</p>
      <button type="button" onClick={addBundle}>
        Add pair
      </button>
    </section>
  )
}
