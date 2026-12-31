"use strict";

// This runs independently of the Lean proof. Slot zero is unused.
function split(h, n, i) {
  const a = h[i], b = h[n - i], v = 255 * a + (255 - a) * b;
  return {i, j: n - i, a, b, v, lo: Math.floor(v / 255), hi: Math.ceil(v / 255)};
}

function bounds(h, n) {
  let low = split(h, n, 1), high = low;
  for (let i = 2; i < n; ++i) {
    const s = split(h, n, i);
    if (s.lo > low.lo) low = s;
    if (s.hi < high.hi || (s.hi === high.hi && i <= n / 2)) high = s;
  }
  return {low, high};
}

// All histories for these seeds strictly increase up to the first failure.
// Consequently an input code identifies its length and no cell is reused
// at two different lengths. Check that invariant as we go.
function search(seed) {
  let live = [[0, seed]];
  const widths = [0, 1];
  for (let n = 2; n <= 60; ++n) {
    const next = [];
    for (const h of live) {
      const {low, high} = bounds(h, n);
      for (let v = low.lo; v <= high.hi; ++v) {
        if (v <= h[n - 1]) throw Error("A repeated code needs a table consistency check");
        next.push(h.concat(v));
      }
    }
    widths.push(next.length);
    if (!next.length) return {n, live, widths};
    live = next;
  }
  throw Error("No conclusion within the search limit");
}

function table(h) {
  const t = new Uint8Array(65536);
  for (let a = 0; a <= 255; ++a)
    for (let b = 0; b <= 255; ++b)
      t[256 * a + b] = Math.round((255 * a + (255 - a) * b) / 255);
  for (let n = 2; n < h.length; ++n)
    for (let i = 1; i < n; ++i) t[256 * h[i] + h[n - i]] = h[n];
  return t;
}

function draw() {
  const el = id => document.getElementById(id);
  const set = (id, text) => { el(id).textContent = text; };
  const seedButtons = document.querySelectorAll("[data-seed]");
  const steps = document.querySelectorAll("[data-step]");
  let state, index = 0, last = true;

  function line(id, s, h, n) {
    set(id + "Split", s.i + " + " + s.j);
    set(id + "Math", "(" + s.a + ", " + s.b + ") → " + (s.v / 255).toFixed(3));
    for (let k = 0; k < 2; ++k) {
      const box = el(id + k);
      const value = s.lo + k;
      box.hidden = value > s.hi;
      box.textContent = value;
      box.className = last ? "apart" : h[n] === value ? "shared" : "";
    }
  }

  function update() {
    const h = state.live[index], n = state.n - (last ? 0 : 1);
    const {low, high} = bounds(h, n);
    steps.forEach(b => b.setAttribute("aria-pressed", String(last === (b.dataset.step === "last"))));
    set("stepGood", state.n - 1 + " layers");
    set("stepBad", state.n + " layers");
    set("which", "Sequence " + (index + 1) + " of " + state.live.length);
    el("switch").disabled = state.live.length === 1;
    set("history", h.slice(1).join("  "));
    line("a", low, h, n);
    line("b", high, h, n);
    set("verdict", last ? "No common byte" : "Common byte " + h[n]);
    el("verdict").className = last ? "fail" : "pass";
    set("why", last ? "These two splits alone rule out every answer for this sequence." :
      "All " + (n - 1) + " possible final splits allow this byte. The table uses it for each one.");
    set("length", n);
    set("width", state.widths[n]);
    el("chart").querySelectorAll("rect").forEach((bar, i) => {
      bar.setAttribute("class", i + 1 === n ? (last ? "stop" : "current") : "");
    });
  }

  function choose(seed) {
    state = search(seed);
    index = 0;
    last = true;
    seedButtons.forEach(b => b.setAttribute("aria-pressed", String(Number(b.dataset.seed) === seed)));
    const svg = el("chart");
    svg.replaceChildren();
    const max = Math.max(...state.widths), w = 600 / state.n;
    for (let i = 1; i <= state.n; ++i) {
      const r = document.createElementNS("http://www.w3.org/2000/svg", "rect");
      const height = Math.max(2, 74 * state.widths[i] / max);
      for (const [key, value] of Object.entries({x: w * (i - 1), y: 76 - height, width: w - 3, height, rx: 1.5}))
        r.setAttribute(key, value);
      const title = document.createElementNS("http://www.w3.org/2000/svg", "title");
      title.textContent = i + " layers · " + state.widths[i] + " sequences";
      r.append(title);
      svg.append(r);
    }
    set("end", state.n);
    svg.setAttribute("aria-label", "Surviving sequences by length, from 1 through " +
      state.n + " layers. " + state.widths.slice(1).join(", "));
    update();
  }

  seedButtons.forEach(b => b.addEventListener("click", () => choose(Number(b.dataset.seed))));
  steps.forEach(b => b.addEventListener("click", () => {
    last = b.dataset.step === "last";
    update();
  }));
  el("switch").addEventListener("click", () => {
    index = (index + 1) % state.live.length;
    update();
  });
  el("save").addEventListener("click", () => {
    const h = state.live[index];
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([table(h)], {type: "application/octet-stream"}));
    a.download = "alpha-" + h[1] + "-through-" + (state.n - 1) + "-sequence-" + (index + 1) + ".bin";
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 10000);
  });
  choose(3);
  el("experiment").hidden = false;
}

if (typeof module !== "undefined") module.exports = {search, bounds, split, table};
if (typeof document !== "undefined") draw();
