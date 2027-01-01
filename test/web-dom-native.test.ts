import { expect, test } from "bun:test"
import { findChromiumBinary, launchBrowser } from "../src/browser/launcher"

const chrome = findChromiumBinary()
test.skipIf(chrome === undefined)(
  "Chromium replays fixed blocks, top-layer focus, retargeting, live collections and event waits",
  async () => {
    const browser = await launchBrowser({ engine: "chromium", chromiumPath: chrome! })
    if (browser.status !== "ready") throw new Error("A real Chromium session is required for DOM replay.")
    const { page } = browser
    try {
      await page.navigate("data:text/html,<!doctype html><html><body></body></html>")
      const blocks = await page.evaluate<{
        before: number
        transformed: number
        filtered: number
        hinted: number
        contained: number
        after: number
        delayed: number
        finished: number
      }>(`(async () => {
      document.body.innerHTML = '<div id="shell" style="margin-left:100px;width:150px;height:100px"><div id="fixed" style="position:fixed;top:0;left:0;width:5px;height:5px"></div></div>';
      const shell = document.getElementById('shell');
      const fixed = document.getElementById('fixed');
      const where = () => fixed.getBoundingClientRect().left;
      const before = where();
      shell.style.transform = 'translateX(10px)';
      const transformed = where();
      shell.style.transform = '';
      shell.style.filter = 'blur(0px)';
      const filtered = where();
      shell.style.filter = '';
      shell.style.willChange = 'transform';
      const hinted = where();
      shell.style.willChange = '';
      shell.style.contain = 'layout';
      const contained = where();
      shell.style.contain = '';
      const after = where();
      const style = document.createElement('style');
      style.textContent = '@keyframes motion {from {transform:none} to {transform:translateX(10px)}}';
      document.head.append(style);
      let done = new Promise(resolve => shell.addEventListener('animationend', resolve, {once:true}));
      shell.style.animation = 'motion 50ms 200ms';
      const delayed = where();
      await done;
      const finished = where();
      return {before, transformed, filtered, hinted, contained, after, delayed, finished};
    })()`)
      expect(blocks.before).toBe(0)
      expect(blocks.transformed).toBeGreaterThan(100)
      expect(blocks.filtered).toBeGreaterThan(100)
      expect(blocks.hinted).toBeGreaterThan(100)
      expect(blocks.contained).toBeGreaterThan(100)
      expect(blocks.after).toBe(0)
      expect(blocks.delayed).toBeGreaterThan(100)
      expect(blocks.finished).toBe(0)

      const focus = await page.evaluate<{ ariaHidden: boolean; inert: boolean; modal: boolean; above: string }>(`(() => {
      document.body.innerHTML = '<section aria-hidden="true"><button id="exposed" tabindex="-1">a</button></section><dialog id="native"><button>native</button></dialog><section id="custom" role="dialog" aria-modal="true" style="position:fixed;inset:0;z-index:9999;background:blue"><button id="outside">custom</button></section>';
      const button = document.getElementById('exposed');
      button.focus();
      const ariaHidden = document.activeElement === button;
      button.parentElement.inert = true;
      button.blur();
      button.focus();
      const inert = document.activeElement !== button;
      const dialog = document.getElementById('native');
      dialog.showModal();
      const outside = document.getElementById('outside');
      outside.focus();
      const modal = dialog.contains(document.activeElement);
      const box = dialog.getBoundingClientRect();
      const above = document.elementFromPoint(box.x+10, box.y+10).closest('dialog,section').id;
      return {ariaHidden,inert,modal,above};
    })()`)
      expect(focus).toEqual({ ariaHidden: true, inert: true, modal: true, above: "native" })

      const events = await page.evaluate<{ target: string; original: string; naive: boolean; composed: boolean; hostSafe: boolean; missing: string[]; snapshot: number }>(`(() => {
      document.body.innerHTML = '<div id="host"></div><ul id="list"><li>a</li><li>b</li><li>c</li><li>d</li></ul>';
      const host = document.getElementById('host');
      const root = host.attachShadow({mode:'open'});
      const panel = document.createElement('section');
      const inside = document.createElement('button');
      inside.id='inside';
      panel.appendChild(inside);
      root.appendChild(panel);
      let click;
      document.addEventListener('click', e => {
        click = {target:e.target.id,original:e.composedPath()[0].id,naive:!panel.contains(e.target),composed:!e.composedPath().includes(panel),hostSafe:host.contains(e.target)};
      }, {once:true});
      inside.click();
      const list = document.getElementById('list');
      const live = list.children;
      for(let i=0;i<live.length;i++) live[i].remove();
      const missing = Array.from(live).map(el=>el.textContent);
      const copy = Array.from(live);
      for(let i=0;i<copy.length;i++) copy[i].remove();
      return {...click,missing,snapshot:live.length};
    })()`)
      expect(events).toEqual({ target: "host", original: "inside", naive: true, composed: false, hostSafe: true, missing: ["b", "d"], snapshot: 0 })

      const overlay = await page.evaluate<{ opened: string; restored: string; visible: boolean; autoCloses: boolean }>(`(() => {
      document.body.innerHTML = '<button id="opener">open</button><dialog id="dialog"><button id="first">first</button><button id="focus" autofocus>focus</button></dialog><div id="a" popover="auto">a</div><div id="b" popover="auto">b</div>';
      const opener = document.getElementById('opener');
      const dialog = document.getElementById('dialog');
      const a = document.getElementById('a');
      const b = document.getElementById('b');
      opener.focus();
      dialog.showModal();
      const opened = document.activeElement.id;
      dialog.close();
      const restored = document.activeElement.id;
      a.showPopover();
      b.showPopover();
      return { opened, restored, visible: b.matches(':popover-open'), autoCloses: !a.matches(':popover-open') };
    })()`)
      expect(overlay).toEqual({ opened: "focus", restored: "opener", visible: true, autoCloses: true })

      await page.send("Emulation.setEmulatedMedia", { features: [{ name: "prefers-reduced-motion", value: "reduce" }] })
      const time = await page.evaluate<{ reduced: boolean; ended: string[] }>(`(async () => {
      document.body.innerHTML = '<div id="zero"></div><div id="delay"></div><div id="anim"></div>';
      const style = document.createElement('style');
      style.textContent = '@keyframes fade { from { opacity:1 } to {opacity:0} } @media (prefers-reduced-motion: reduce) { #zero,#delay {opacity:1;transition:opacity 0s} #delay {transition-delay:10ms} #zero.out,#delay.out{opacity:0} #anim.out {animation:fade 0s 5ms} }';
      document.head.append(style);
      const ended = [];
      for (const el of document.body.children) {
        el.addEventListener('transitionend', () => ended.push(el.id));
        el.addEventListener('animationend', () => ended.push(el.id));
        void el.offsetWidth;
      }
      for (const el of document.body.children) el.classList.add('out');
      await new Promise(resolve=>setTimeout(resolve, 200));
      return {reduced:matchMedia('(prefers-reduced-motion: reduce)').matches,ended:ended.sort()};
    })()`)
      expect(time).toEqual({ reduced: true, ended: ["anim", "delay"] })
    } finally {
      await browser.close()
    }
  },
  30_000
)
