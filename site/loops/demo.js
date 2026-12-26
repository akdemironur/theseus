'use strict'

const byId = id => document.getElementById(id)
const all = sel => document.querySelectorAll(sel)
function el(tag, text, cls) {
  const node = document.createElement(tag)
  if (text !== undefined) node.textContent = text
  if (cls) node.className = cls
  return node
}

// Step 1: Candidate invariant tester on count_equal([7, 4, 7], 3, 7)
const candidates = {
  bounds: {
    code: '// Candidate 1: bounds\nassert(count <= i && i <= size);',
    badge: 'Refuted at Exit · App.boundsFail',
    differs: true,
    rules: [
      ['Entry', 'pass', 'i = 0, count = 0 satisfies 0 <= 0 <= 3.'],
      ['Step', 'pass', 'Incrementing i (and optionally count) keeps count <= i <= 3.'],
      ['Exit', 'fail', 'At i = 3, count = 0 is still allowed — but expected count is 2!']
    ],
    explain: 'Too weak: bounds alone lets the loop finish with count = 0 instead of 2. Notice Theseus proves App.boundsFail without proving count_equal is correct first.',
    json: [
      ['{"kind":"invariant","candidate":"bounds","status":"refuted",', 'term-warn'],
      [' "phase":"exit","theorem":"App.boundsFail",', 'term-warn'],
      [' "input":{"data":[7,4,7],"key":7,"expected":2},', 'term-dim'],
      [' "constraint":{"exclude":{"i":3,"count":0},"exclusionTheorem":"App.boundsFail.exclude"}}', 'term-ok']
    ]
  },
  exitOnly: {
    code: '// Candidate 2: bounds + require right answer at exit\nassert(count <= i && i <= size && (i < size || count == expected));',
    badge: 'Refuted at Step · App.exitOnlyFails',
    differs: true,
    rules: [
      ['Entry', 'pass', 'i = 0 < 3, so the entry guard passes.'],
      ['Step', 'fail', 'Admits (i = 2, count = 0). Reading data[2] = 7 gives (i = 3, count = 1) != 2!'],
      ['Exit', 'pass', 'Forces count == 2 when i == 3, but too late to stop (2, 0).']
    ],
    explain: 'The key diagnostic: every valid invariant must ACCEPT (i = 2, count = 1) after reading [7, 4], and REJECT (i = 2, count = 0) before the last read. That immediately tells the agent to track prefix matches.',
    json: [
      ['{"kind":"invariant","candidate":"exitOnly","status":"refuted",', 'term-warn'],
      [' "phase":"step","theorem":"App.exitOnlyFails",', 'term-warn'],
      [' "input":{"data":[7,4,7],"key":7,"expected":2},', 'term-dim'],
      [' "constraint":{"ifIncluded":{"i":2,"count":0},"mustInclude":{"i":3,"count":1},', 'term-warn'],
      ['               "exclude":{"i":2,"count":0},"exclusionTheorem":"App.exitOnlyFails.exclude"}}', 'term-ok']
    ]
  },
  prefixCount: {
    code: '// Candidate 3: bounds + prefix matches\nassert(count <= i && i <= size && count == matches(data[0..i], key));',
    badge: 'not_refuted → universal proof verified',
    differs: false,
    rules: [
      ['Entry', 'pass', 'Empty prefix data[0..0] has 0 matches == count.'],
      ['Step', 'pass', 'Reading data[i] adds 1 iff data[i] == key, preserving the prefix count.'],
      ['Exit', 'pass', 'At i == size, data[0..size] is the whole array, so count == expected.']
    ],
    explain: 'Zero probes failed (not_refuted emits no theorem on its own). Proving Valid scan prefixCount universally closes App.result for every array up to INT_MAX.',
    json: [
      ['{"kind":"invariant","candidate":"prefixCount","status":"not_refuted","samples":10}', 'term-ok'],
      ['// Universal proof closed & replayed:', 'term-dim'],
      ['verified  App.result : App.Claim App.program', 'term-ok'],
      ['replayed  ["Imported","Spec","Model","Proof","TerminalAudit"]', 'term-ok']
    ]
  }
}

const candButtons = all('[data-cand]')
function showCand(name) {
  const c = candidates[name]
  candButtons.forEach(b => b.setAttribute('aria-pressed', String(b.dataset.cand === name)))
  byId('cand-assert').textContent = c.code
  const badge = byId('cand-verdict')
  badge.textContent = c.badge
  badge.classList.toggle('differs', c.differs)
  const strip = byId('cand-rules')
  strip.replaceChildren()
  for (const [title, state, desc] of c.rules) {
    const card = el('div', undefined, 'rule-pill ' + state)
    card.append(el('strong', (state === 'pass' ? '✓ ' : '✕ ') + title), el('span', desc))
    strip.append(card)
  }
  byId('cand-explain').textContent = c.explain
  const box = byId('cand-json')
  box.replaceChildren()
  for (const [line, cls] of c.json) box.append(el('span', line, 'tline ' + cls))
}
candButtons.forEach(b => b.addEventListener('click', () => showCand(b.dataset.cand)))
showCand('exitOnly')

// Step 2: Identical observation pair ([7,4,4,7] vs [4,4,7,7])
const twinButtons = all('[data-twin]')
function showTwins(mode) {
  const running = mode === 'run'
  twinButtons.forEach(b => b.setAttribute('aria-pressed', String(b.dataset.twin === mode)))
  const grid = byId('twin-grid')
  grid.replaceChildren()

  const items = [
    {
      title: 'Array A: [7, 4, 4, 7]',
      cls: 'accept',
      tag: 'Must ACCEPT',
      tagCls: 'badge',
      cells: running ? [['7','seen'],['4','seen'],['4','seen'],['7','hit']] : [['7','seen'],['4',''],['4',''],['7','']],
      desc: running
        ? 'Continuing from (i=1, count=1) reads 4, 4, 7 → ends at count = 2. Matches expected = 2.'
        : 'Real execution starts at (0,0), reads data[0]=7, and genuinely lands on (i=1, count=1). Every valid invariant must accept it.'
    },
    {
      title: 'Array B: [4, 4, 7, 7]',
      cls: 'reject',
      tag: 'Must REJECT',
      tagCls: 'badge differs',
      cells: running ? [['4','seen'],['4','seen'],['7','bad'],['7','bad']] : [['4','seen'],['4',''],['7',''],['7','']],
      desc: running
        ? 'Continuing from (i=1, count=1) reads 4, 7, 7 → ends at count = 3 != 2! Wrong exit proves any valid invariant must reject (1, 1).'
        : 'Hypothetical state at (i=1, count=1): next element is still 4 and expected total is still 2 — indistinguishable from Array A!'
    }
  ]

  for (const item of items) {
    const card = el('div', undefined, 'twin-card ' + item.cls)
    const head = el('div', undefined, 'twin-head')
    head.append(el('strong', item.title), el('b', item.tag, item.tagCls))
    const row = el('div', undefined, 'twin-cells')
    for (const [val, st] of item.cells) row.append(el('span', val, st))
    card.append(head, row, el('p', item.desc))
    grid.append(card)
  }

  const verdict = byId('twin-verdict')
  verdict.classList.toggle('works', false)
  verdict.querySelector('strong').textContent = running
    ? 'Same 6 visible numbers → Array A exits with 2 (valid), Array B exits with 3 (invalid).'
    : 'No formula over (size, key, total, i, count, next) can tell these two states apart.'
  verdict.querySelector('p').textContent = running
    ? 'Because every valid invariant must accept Array A and reject Array B at (i=1, count=1), cpp_check_view proves ¬ Visible locals j in Lean. Adding any arithmetic trick over those 6 numbers is mathematically futile.'
    : 'Click “Simulate rest of loop →” above to watch why accepting (i=1, count=1) on Array B forces a wrong answer at exit.'
}
twinButtons.forEach(b => b.addEventListener('click', () => showTwins(b.dataset.twin)))
showTwins('cut')

// Step 3: Three C++ loops + learner playground
const loops = {
  count: {
    cpp: `int count_equal(const int* data, int size, int key) {\n    int i = 0, count = 0;\n    while (i < size) {\n        if (data[i] == key) ++count;\n        ++i;\n    }\n    return count;\n}`,
    modes: [
      {
        label: 'Suffix · comparisons only (=, <=)',
        badge: 'no_candidate (language impossible)',
        differs: true,
        formula: 'Impossible: no conjunction of = and <= over (count, total, unread) works.',
        note: 'Even with all three numbers available, ordering them loses the conservation law. Theseus proves Learn.NoConjunction in Lean before widening the language.',
        lean: `cpp_learn_invariant residual for scan requiring bounds from remaining on twins limit 2000\n-- Lean theorem: Learn.NoConjunction scan bounds remaining`
      },
      {
        label: 'Suffix · with addition (+)',
        badge: 'Learned · conservation law',
        differs: false,
        formula: 'assert(count <= i && i <= size && total == count + unread);',
        note: 'Adding with_sums lets the learner discover the conservation law total = count + matches(data[i..size]). At exit unread = 0, so count = total.',
        lean: `cpp_learn_invariant residual for scan requiring bounds from remaining on twins limit 2000 with_sums\n-- residual.impossible rules out (=, <=); with_sums discovers total = count + unread.`
      },
      {
        label: 'Prefix measures',
        badge: 'Learned · 1 equation',
        differs: false,
        formula: 'assert(count <= i && i <= size && count == matches(data[0..i]));',
        note: 'Given counters (count, i) and prefix/suffix match counts, the learner rejects bounds alone (RulesOut ... 1) and discovers the exact prefix-count invariant.',
        lean: `cpp_learn_invariant learned for scan requiring bounds from measures on twins limit 2000\nexample : Learn.RulesOut scan bounds measures 1 := learned.lower`
      }
    ]
  },
  binary: {
    cpp: `int lower_bound(const int* data, int size, int key) {\n    int lo = 0, hi = size, mid = 0;\n    while (lo < hi) {\n        mid = lo + (hi - lo) / 2;\n        if (data[mid] < key) lo = mid + 1;\n        else                 hi = mid;\n    }\n    return lo;\n}`,
    modes: [
      {
        label: 'Only lo <= answer',
        badge: 'insufficient_view (needRight)',
        differs: true,
        formula: 'Impossible: knowing only (lo <= answer) cannot separate [1,3,5] from [1,2,5].',
        note: 'cpp_check_view needRight proves that seeing the locals plus only the left inequality is not enough.',
        lean: `cpp_check_view needRight for search observing leftOnly on probes\ncpp_check_view needLeft  for search observing rightOnly on probes`
      },
      {
        label: 'Comparisons (=, <=) on lo, hi, answer',
        badge: 'Learned · 2 inequalities (no + needed)',
        differs: false,
        formula: 'assert(0 <= lo && lo <= hi && hi <= size && lo <= answer && answer <= hi);',
        note: 'Unlike suffix counting, plain comparisons suffice here! The learner proves 1 test is impossible (RulesOut ... 2) and learns both window bounds. At exit lo == hi forces lo == answer.',
        lean: `cpp_learn_invariant learned for search requiring bounds from fields on probes limit 2000\nexample : Learn.RulesOut search bounds fields 2 := learned.lower\ntheorem result : Claim program := viaInvariant learned learned.safe laws`
      }
    ]
  },
  ends: {
    cpp: `int count_from_ends(const int* data, int size, int key) {\n    int lo = 0, hi = size, count = 0;\n    while (lo < hi) {\n        if (data[lo] == key) { ++count; ++lo; }\n        else { hi = hi - 1; if (data[hi] == key) ++count; }\n    }\n    return count;\n}`,
    modes: [
      {
        label: 'Comparisons only (=, <=)',
        badge: 'no_candidate (language impossible)',
        differs: true,
        formula: 'Impossible: no conjunction of = and <= over (count, total, unread) works.',
        note: 'Just like one-ended suffix counting, ordering count, total, and unread[lo..hi) cannot capture how they add up.',
        lean: `example : Learn.NoConjunction scan bounds measures := learned.impossible`
      },
      {
        label: 'With addition (with_sums)',
        badge: 'Learned · works for ANY policy',
        differs: false,
        formula: 'assert(0 <= lo && lo <= hi && hi <= size && total == count + unread(data[lo..hi]));',
        note: 'Discovered from samples of one policy, yet everyPolicy proves it works for ANY deterministic rule picking lo or hi — and ScalarInfer now proves this C++ loop automatically via data.take lo ++ data.drop hi.',
        lean: `cpp_learn_invariant learned for scan requiring bounds from measures on probes limit 2000 with_sums\ntheorem everyPolicy (left : Policy) : Valid (sweep left) learned := ...`
      }
    ]
  }
}

let activeLoop = 'count'
let activeMode = 0
const loopButtons = all('[data-loop]')

function showLoop(name, modeIdx = 0) {
  activeLoop = name
  activeMode = modeIdx
  const data = loops[name]
  loopButtons.forEach(b => b.setAttribute('aria-pressed', String(b.dataset.loop === name)))
  byId('loop-cpp').textContent = data.cpp
  const modeBar = byId('loop-modes')
  modeBar.replaceChildren(el('span', 'Try:'))
  data.modes.forEach((m, i) => {
    const btn = el('button', m.label)
    btn.type = 'button'
    btn.setAttribute('aria-pressed', String(i === modeIdx))
    btn.addEventListener('click', () => showLoop(name, i))
    modeBar.append(btn)
  })
  const cur = data.modes[modeIdx]
  const status = byId('loop-status')
  status.textContent = cur.badge
  status.classList.toggle('differs', cur.differs)
  const formula = byId('loop-learned')
  formula.textContent = cur.formula
  formula.classList.toggle('impossible', cur.differs)
  byId('loop-note').textContent = cur.note
  byId('loop-lean').textContent = cur.lean
}
loopButtons.forEach(b => b.addEventListener('click', () => showLoop(b.dataset.loop, 0)))
showLoop('count', 1)

// Step 4: Interactive 6-cell query lower bound puzzle ([7,7,7 | 4,4,4])
const baseArr = [7, 7, 7, 4, 4, 4]
const inspected = new Set([0, 3]) // start with 1 left + 1 right so user immediately sees why 2 fails

function renderQueries() {
  const row = byId('q-cells')
  row.replaceChildren()

  const missedLeft = [0, 1, 2].find(i => !inspected.has(i))
  const missedRight = [3, 4, 5].find(i => !inspected.has(i))
  const foolable = missedLeft !== undefined && missedRight !== undefined

  for (let i = 0; i < 6; i++) {
    if (i === 3) row.append(el('div', '|', 'cell-divider'))
    const isRead = inspected.has(i)
    const isSwap = foolable && (i === missedLeft || i === missedRight)
    const btn = el('button', undefined, 'q-cell' + (isSwap ? ' swapped' : ''))
    btn.type = 'button'
    btn.setAttribute('aria-pressed', String(isRead))
    const shownVal = isSwap ? (i < 3 ? '7→4' : '4→7') : String(baseArr[i])
    const tag = isRead ? '✓ Read' : isSwap ? 'Swapped!' : 'Unread'
    btn.append(el('span', 'data[' + i + ']', 'idx'), el('span', shownVal, 'val'), el('span', tag, 'tag'))
    btn.addEventListener('click', () => {
      if (inspected.has(i)) inspected.delete(i)
      else inspected.add(i)
      renderQueries()
    })
    row.append(btn)
  }

  byId('q-count').textContent = String(inspected.size)
  const badge = byId('q-badge')
  badge.classList.toggle('differs', foolable)
  const box = byId('q-result')
  box.classList.toggle('works', !foolable)

  if (foolable) {
    badge.textContent = 'Foolable by swap'
    box.querySelector('strong').textContent =
      'Adversary swaps data[' + missedLeft + '] (7 → 4) with data[' + missedRight + '] (4 → 7).'
    box.querySelector('p').textContent =
      'Every cell you read still has the exact same value and total is still 3 — but the processed prefix now has only 2 sevens instead of 3! Inspect all of one side (at least 3 cells) to block every swap.'
  } else {
    const side = missedLeft === undefined ? 'left half (prefix count)' : 'right half (total = count + suffix)'
    badge.textContent = inspected.size === 3 ? 'Optimal! (3 reads)' : 'Safe (' + inspected.size + ' reads)'
    box.querySelector('strong').textContent =
      'Unbreakable: you read the entire ' + side + '.'
    box.querySelector('p').textContent = inspected.size === 3
      ? 'No swap can hide a changed prefix count. You just matched the Lean-certified lower bound min(3, 6 - 3) = 3.'
      : 'No swap can fool your check, though 3 reads (reading only the shorter side) already suffices.'
  }
}

byId('q-left').addEventListener('click', () => { inspected.clear(); [0, 1, 2].forEach(i => inspected.add(i)); renderQueries() })
byId('q-right').addEventListener('click', () => { inspected.clear(); [3, 4, 5].forEach(i => inspected.add(i)); renderQueries() })
byId('q-clear').addEventListener('click', () => { inspected.clear(); renderQueries() })
renderQueries()
