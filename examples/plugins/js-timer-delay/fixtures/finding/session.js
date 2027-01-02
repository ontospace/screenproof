const DAY = 24 * 60 * 60 * 1000

export const expireSession = (logout) => {
  setTimeout(logout, 30 * DAY)
}
