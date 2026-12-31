// lemmascript-exempt(io-adapter): Minimal Angular example bug illustrating an uncleaned RxJS subscription leak on destroy.
import { Component, type OnInit } from "@angular/core"
import type { Observable } from "rxjs"

@Component({
  selector: "app-live-feed",
  template: `<div>{{ latest }}</div>`,
})
export class LiveFeedComponent implements OnInit {
  latest = ""

  constructor(private readonly feed$: Observable<string>) {}

  ngOnInit(): void {
    // BUG: subscribe() has no takeUntilDestroyed(), takeUntil(destroy$), DestroyRef.onDestroy, or ngOnDestroy unsubscribe().
    this.feed$.subscribe((value) => {
      this.latest = value
    })
  }
}
