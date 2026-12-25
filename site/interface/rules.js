'use strict'

// Same menu as examples/interface/Rules.lean. Each group must share one rule.
const prices = [1, 1, 8, 4]
const ranges = [[128, 191], [160, 191], [128, 159]]
const lookup = a => a === 224 ? ranges[1] : a === 237 ? ranges[2] : ranges[0]
const accepts = ([lo, hi], b) => lo <= b && b <= hi
const minimum = example.repaired.mask.reduce((mask, i) => mask | (1 << i), 0)

function solve(mask) {
  const cost = prices.reduce((n, p, i) => mask & (1 << i) ? n + p : n, 0)
  const groups = new Map()
  const rows = example.rows.map(([first, middle, expected]) => {
    const clues = []
    if (mask & 1) clues.push(first === 224)
    if (mask & 2) clues.push(first === 237)
    if (mask & 4) clues.push(first)
    const key = clues.join()
    if (!groups.has(key)) groups.set(key, {clues, options: ranges})
    const group = groups.get(key)
    group.options = group.options.filter(range => accepts(range, middle) === Boolean(expected))
    return {first, middle, expected, group}
  })
  for (const row of rows) {
    row.range = mask & 8 ? lookup(row.first) : row.group.options[0]
  }
  return {cost, rows, works: rows.every(row => row.range)}
}

// Map a square to the example with the same clues and the same half of the range.
function representative(a, b) {
  return example.rows.find(([x, y]) => lookup(x) === lookup(a) && (y < 160) === (b < 160))
}

// Decode the table actually returned by Theseus. The two sites choose one of
// the three menu entries in Rules.lean, in order. This is separate from solve().
function recordedRange(first) {
  const view = [+(first === 224), +(first === 237)]
  function branch(site) {
    const entry = example.repaired.table.find(([[s, key]]) => s === site && key.join() === view.join())
    if (!entry) throw Error('Missing decision in recorded strategy')
    return entry[1]
  }
  return branch(0) ? ranges[0] : branch(1) ? ranges[1] : ranges[2]
}

function conflictRows() {
  return example.hidden.conflict.map(index => {
    const [first, second, required] = example.rows[index]
    const selected = recordedRange(first)
    return {index, first, second, required, selected,
      attempts: ranges.map(range => +accepts(range, second)), answer: +accepts(selected, second)}
  })
}
