export function SsrBanner() {
  const now = Date.now()
  const formatted = new Date().toLocaleString()
  const nonce = Math.random()
  const viewportWidth = typeof window !== "undefined" ? window.innerWidth : 0
  const token = fetchThemeToken(nonce)
  return (
    <section>
      <p>
        <div>
          {now} {formatted} {viewportWidth} {nonce} {token}
        </div>
      </p>
      <table>
        <tr>
          <td>Timezone sensitive row</td>
        </tr>
      </table>
    </section>
  )
}
