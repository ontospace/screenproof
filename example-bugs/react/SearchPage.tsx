import React, { useState } from "react"
import { FilterBar } from "./FilterBar"

export interface SearchFilters {
  readonly page: number
  readonly q: string
}

/**
 * Cross-component render/effect ping-pong cycle:
 * Passes ESLint and `react-hooks/exhaustive-deps` in every file individually,
 * but `setFilters({ ...next })` allocates a fresh object every commit, triggering
 * FilterBar's effect again whenever `totalPages === 0 && filters.page === 1`.
 */
export const SearchPage = () => {
  const [filters, setFilters] = useState<SearchFilters>({ page: 1, q: "" })
  const totalPages = 0
  return <FilterBar filters={filters} totalPages={totalPages} onFiltersChange={(next) => setFilters({ ...next })} />
}
