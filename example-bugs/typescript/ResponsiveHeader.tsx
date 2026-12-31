import React from "react"

/**
 * Symbolic CSS stacking-context occlusion bug (Z3 QF_LRA):
 * The dropdown declares `z-50`, higher than the sticky header's `z-10`, yet its
 * ancestor has `will-change-transform`, creating a new stacking context that
 * traps the dropdown underneath the header across responsive viewports.
 */
export const ResponsiveHeader = () => (
  <main>
    <div className="will-change-transform relative">
      <div className="dropdown absolute z-50">Menu</div>
    </div>
    <header className="sticky top-0 z-10">Header</header>
  </main>
)
