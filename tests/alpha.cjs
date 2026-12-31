// Independently check every byte in each downloadable table.
"use strict";
const assert = require("node:assert/strict");
const {search, bounds, table} = require("../site/alpha/alpha.js");

for (const [seed, limit, count] of [[2, 53, 1], [3, 27, 2], [4, 40, 4]]) {
  const {n, live, widths} = search(seed);
  assert.equal(n, limit);
  assert.equal(live.length, count);
  assert.equal(widths[n], 0);
  if (seed === 3) {
    assert.deepEqual(widths.slice(1), [1,2,4,6,10,12,18,22,28,32,41,37,36,28,16,15,17,14,11,9,8,7,6,5,3,2,0]);
    assert.deepEqual(live.map(h => h[n-1]), [55, 69]);
  }
  for (const h of live) {
    const lut = table(h);
    assert.equal(lut.length, 65536);
    let choices = 0;
    for (let a = 0; a <= 255; ++a) {
      for (let b = 0; b <= 255; ++b) {
        const v = 65025 - (255 - a) * (255 - b);
        if (v % 255) choices++;
        assert.ok(Math.abs(lut[256*a+b]*255 - v) < 255);
      }
    }
    assert.equal(choices, 63540);
    for (let k = 2; k < n; ++k) {
      for (let i = 1; i < k; ++i)
        assert.equal(lut[256*h[i] + h[k-i]], h[k]);
    }
    const {low, high} = bounds(h, n);
    assert.ok(low.lo > high.hi);
    assert.notEqual(lut[256*low.a+low.b], lut[256*high.a+high.b]);
  }
}
console.log("All seven tables pass every split through their limit and fail at the next layer.");
