import React, { useEffect } from "react"
import type { SearchFilters } from "./SearchPage"

interface FilterBarProps {
  readonly filters: SearchFilters
  readonly totalPages: number
  readonly onFiltersChange: (next: SearchFilters) => void
}

/**
 * Companion component to SearchPage.tsx:
 * In isolation this effect looks well-behaved and satisfies exhaustive-deps,
 * but combined with SearchPage's cloning setter it forms a non-terminating loop.
 */
export const FilterBar = ({ filters, totalPages, onFiltersChange }: FilterBarProps) => {
  useEffect(() => {
    if (totalPages === 0 && filters.page === 1) {
      onFiltersChange({ ...filters, page: 1 })
    }
  }, [filters, totalPages, onFiltersChange])
  return <div>{filters.page}</div>
}
