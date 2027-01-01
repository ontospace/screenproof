// lemmascript-exempt(io-adapter): Angular OnPush example bug combining in-place mutation, impure computed(), and an effect signal cycle.
import { ChangeDetectionStrategy, Component, computed, effect, signal } from "@angular/core"

@Component({
  selector: "app-board-filters",
  changeDetection: ChangeDetectionStrategy.OnPush,
  template: `
    <p>{{ itemSummary() }} — rev {{ syncVersion() }}</p>
    <button (click)="addItem('Urgent')">Add filter</button>
  `,
})
export class BoardFiltersComponent {
  readonly items = signal<string[]>(["Open"])
  readonly draftCount = signal(0)
  readonly syncVersion = signal(0)

  // BUG 1: computed() writes another signal during derivation (NG0600).
  readonly itemSummary = computed(() => {
    const next = this.items().length
    this.draftCount.set(next)
    return `${next} filter(s)`
  })

  constructor() {
    // BUG 2: effect() reads and writes syncVersion without untracked() or a converging guard.
    effect(() => {
      const current = this.syncVersion()
      this.syncVersion.set(current === 0 ? 1 : 0)
    })
  }

  // BUG 3: In-place mutation under OnPush keeps the same array reference, so change detection bails out.
  addItem(label: string): void {
    this.items().push(label)
  }
}
