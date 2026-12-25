// Run the browser's pure rule logic against App.frontier and the saved Lean strategy.
'use strict'
const assert = require('node:assert/strict')
const fs = require('node:fs')
const path = require('node:path')
const vm = require('node:vm')
const dir = path.join(__dirname, '../../site/interface')
const source = ['evidence.js', 'rules.js'].map(file => fs.readFileSync(path.join(dir, file), 'utf8'))
const {example, solve, accepts, representative, minimum, conflictRows} = vm.runInNewContext(
  source.join('\n') + '\n;({example, solve, accepts, representative, minimum, conflictRows})'
)

assert.equal(example.rows.length, 6)
assert.equal(example.rows.reduce((n, row) => n + row[3], 0), 128)
assert.equal(example.bounded, 1)
assert.equal(example.violation.path.length, 61)
// The walkthrough follows this particular wrong answer back to the C++ call.
assert.deepEqual(Array.from(example.rows[example.violation.index]).slice(0, 3), [224, 128, 0])
assert.deepEqual(Array.from(example.violation.actual), ['normal', '1'])
const fork = example.choices.find(c => c.site.includes('first'))
assert.equal(fork.branch, 1)
assert.equal(example.violation.path[fork.step], fork.branch)
assert.match(example.original.split('\n')[Number(fork.site.split(':')[1]) - 1], /first\(lead\+\+, lead\+\+\)/)
assert.match(example.saved, /const int saved = lead\+\+;\s+return in_range\(first\(saved, lead\+\+\)/)
assert.equal(minimum, 3)
const pair = conflictRows()
assert.deepEqual(Array.from(pair, row => row.index), [2, 4])
for (let rule = 0; rule < 3; rule++) assert.ok(pair.some(row => row.attempts[rule] !== row.required))
for (const row of pair) assert.equal(row.answer, row.required)
assert.match(example.terminal[0], /incompatible input indices \[2, 4\]/)
assert.match(example.terminal[1], /current  E0, ED   cost 2/)
assert.equal(example.terminal[0].split('lock ')[1].slice(0,12), example.terminal[1].split('lock ')[1].slice(0,12))
let best = Infinity
for (let mask = 0; mask < 16; mask++) {
  const {cost, works, rows} = solve(mask)
  assert.equal(works, (mask & 3) === 3 || Boolean(mask & 12))
  if (works) best = Math.min(cost, best)
  for (const row of rows) {
    if (row.range) assert.equal(+accepts(row.range, row.middle), row.expected)
    if (!(mask & 8)) {
      for (const other of rows) {
        if (row.group === other.group) assert.equal(row.range, other.range)
      }
    }
  }
}
assert.equal(best, example.repaired.price)
assert.equal(solve(minimum).cost, best)

const answers = new Map(example.repaired.table.map(([key, answer]) => [key.join(), answer]))
for (let a = 224; a <= 239; a++) {
  for (let b = 128; b <= 191; b++) {
    const [x, y, expected] = representative(a, b)
    const flag = i => answers.get([i, +(a === 224), +(a === 237)].join())
    const allowed = flag(0) ? true : flag(1) ? b >= 160 : b < 160
    assert.equal(x, a === 224 || a === 237 ? a : 225)
    assert.equal(y < 160, b < 160)
    assert.equal(expected, +allowed)
    assert.equal(allowed, a === 224 ? b >= 160 : a !== 237 || b < 160)
  }
}
console.log('Checked all 16 settings and 1,024 byte pairs against the recorded strategy')
