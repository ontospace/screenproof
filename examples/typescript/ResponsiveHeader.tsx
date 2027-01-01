import React from "react"

/**
 * Both boxes start at the top left. The dropdown's z-index of 50 only
 * applies inside the stacking context created by its absolute ancestor.
 * The fixed header paints over the top 48 pixels of the dropdown.
 */
export const ResponsiveHeader = () => (
  <main>
    <div style={{ position: "absolute", top: 0, left: 0, width: 240, height: 180, willChange: "transform" }}>
      <div className="dropdown" style={{ position: "absolute", top: 0, left: 0, width: 240, height: 180, zIndex: 50 }}>
        Menu
      </div>
    </div>
    <header style={{ position: "fixed", top: 0, left: 0, width: 320, height: 48, zIndex: 10, background: "#fff" }}>Header</header>
  </main>
)
