const OPEN = "menu--open"

export const showMenu = (menu, wide) => {
  menu.classList.add(OPEN)
  menu.classList.toggle(wide ? "menu--wide" : "menu--narrow")
}
