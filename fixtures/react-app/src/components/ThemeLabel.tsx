export function ThemeLabel() {
  const theme = useContext(ThemeContext)
  return <span>{theme}</span>
}
