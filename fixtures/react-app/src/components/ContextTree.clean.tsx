import { ThemeLabel } from "./ThemeLabel"

export function App() {
  return (
    <ThemeContext.Provider value="dark">
      <main>
        <ThemeLabel />
      </main>
    </ThemeContext.Provider>
  )
}
