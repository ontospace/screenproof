export function SsrBanner({ formattedDate, heading }: { formattedDate: string; heading: string }) {
  return (
    <section>
      <h1>{String(heading)}</h1>
      <p>{String(formattedDate)}</p>
      <time suppressHydrationWarning>{Date.now()}</time>
    </section>
  )
}
