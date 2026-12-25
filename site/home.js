'use strict'

// Homepage interactive previews using the recorded Dart VM and UTF-8 runs.
const tabButtons = document.querySelectorAll('[data-preview-tab]')
const tabPanels = document.querySelectorAll('[data-preview-panel]')

function showTab(name) {
  for (const btn of tabButtons) {
    btn.setAttribute('aria-selected', String(btn.dataset.previewTab === name))
  }
  for (const panel of tabPanels) {
    panel.hidden = panel.dataset.previewPanel !== name
  }
}
for (const btn of tabButtons) {
  btn.addEventListener('click', () => showTab(btn.dataset.previewTab))
}

// Preview 1: Dart VM IsPowerOfTwo
const dartSamples = [
  ['0', true, false, false, 'For unsigned 32-bit x = 0, x - 1 wraps to 4,294,967,295. Bitwise AND with 0 is 0, so the original function returns true.'],
  ['1', true, true, true, '1 is 2⁰. Subtracting 1 gives 0, so (1 & 0) == 0 is true.'],
  ['2', true, true, true, '2 is 2¹. In binary, 10 & 01 = 00.'],
  ['3', false, false, false, '3 is not a power of two. In binary, 11 & 10 = 10 (nonzero).'],
  ['4', true, true, true, '4 is 2². In binary, 100 & 011 = 000.'],
  ['2147483648', true, true, true, '2,147,483,648 is 2³¹, the largest 32-bit unsigned power of two.'],
  ['4294967295', false, false, false, 'All 32 bits are set. Clearing the lowest bit still leaves 31 bits set.']
]

let dartSelected = dartSamples[0]
let dartFixed = false
const dartVersions = document.querySelectorAll('[data-dart-version]')
const dartInputs = document.querySelectorAll('[data-dart-input]')
const dartPredicate = document.getElementById('home-dart-predicate')
const dartActual = document.getElementById('home-dart-actual')
const dartWanted = document.getElementById('home-dart-wanted')
const dartVerdict = document.getElementById('home-dart-verdict')
const dartReason = document.getElementById('home-dart-reason')

function renderDart() {
  const [x, before, after, expected, note] = dartSelected
  const actual = dartFixed ? after : before
  for (const b of dartVersions) {
    b.setAttribute('aria-pressed', String((b.dataset.dartVersion === 'fixed') === dartFixed))
  }
  for (const b of dartInputs) {
    b.setAttribute('aria-pressed', String(b.textContent === x))
  }
  dartPredicate.textContent = dartFixed ? '((x & (x - 1)) == 0) && (x != 0)' : '(x & (x - 1)) == 0'
  dartPredicate.classList.toggle('changed', dartFixed)
  dartActual.textContent = String(actual)
  dartWanted.textContent = String(expected)
  const mismatch = actual !== expected
  dartVerdict.classList.toggle('differs', mismatch)
  dartVerdict.textContent = mismatch ? 'Mismatch (bug)' : 'Match'
  dartReason.textContent = x === '0' && dartFixed
    ? 'The bit test still yields 0, but x != 0 rejects zero. Lean verified this fix for all 4,294,967,296 unsigned 32-bit inputs.'
    : note
}

for (const b of dartVersions) {
  b.addEventListener('click', () => {
    dartFixed = b.dataset.dartVersion === 'fixed'
    renderDart()
  })
}
for (const b of dartInputs) {
  b.addEventListener('click', () => {
    dartSelected = dartSamples.find(row => row[0] === b.textContent)
    renderDart()
  })
}
renderDart()

// Preview 2: UTF-8 evaluation-order bug
const orderButtons = document.querySelectorAll('[data-order-mode]')
const orderCode = document.getElementById('home-order-code')
const orderRows = document.getElementById('home-order-rows')
const orderVerdict = document.getElementById('home-order-verdict')
const orderReason = document.getElementById('home-order-reason')

const orderViews = {
  one: {
    code: 'int accept(int lead, int second) {\n    return in_range(first(lead++, lead++), second);\n}',
    rows: [
      ['Left argument runs first', 'first() receives lead = 224 (0xE0)', 'Reject', 'yes'],
      ['Right argument runs first', 'Not explored by a single-order test', 'Not checked', 'skipped']
    ],
    badge: 'Unknown · order skipped',
    differs: true,
    reason: 'Running one evaluation order passes the test on invalid UTF-8 (224 128 128). Because another C++20 order was skipped, Theseus refuses to mark it verified.'
  },
  all: {
    code: 'int accept(int lead, int second) {\n    return in_range(first(lead++, lead++), second);\n}',
    rows: [
      ['Left argument runs first', 'first() receives lead = 224 (0xE0)', 'Reject', 'yes'],
      ['Right argument runs first', 'Right lead++ runs first → left gets 225 (0xE1)', 'Accept (wrong)', 'no']
    ],
    badge: 'Bug found · 61-step witness',
    differs: true,
    reason: 'C++20 lets either argument evaluate first. When the right side increments lead first, the function checks 225 instead of 224 and accepts invalid UTF-8. Lean checks the 61-step failing trace.'
  },
  fixed: {
    code: 'int accept(int lead, int second) {\n    const int saved = lead++;\n    return in_range(first(saved, lead++), second);\n}',
    rows: [
      ['Left argument runs first', 'saved is already 224 (0xE0)', 'Reject', 'yes'],
      ['Right argument runs first', 'saved is still 224 (0xE0)', 'Reject', 'yes']
    ],
    badge: 'Verified · all 128 paths',
    differs: false,
    reason: 'Saving lead++ before the call fixes the value passed to first(). Theseus checks all 128 C++20 execution paths across the six boundary cases and replays the proof in Lean.'
  }
}

function renderOrder(mode) {
  const view = orderViews[mode]
  for (const b of orderButtons) {
    b.setAttribute('aria-pressed', String(b.dataset.orderMode === mode))
  }
  orderCode.textContent = view.code
  orderRows.replaceChildren()
  for (const [label, detail, tag, cls] of view.rows) {
    const row = document.createElement('div')
    row.className = 'order-row'
    const s1 = document.createElement('span')
    s1.textContent = label
    const s2 = document.createElement('span')
    s2.className = 'muted'
    s2.textContent = detail
    const b = document.createElement('b')
    b.className = cls
    b.textContent = tag
    row.append(s1, s2, b)
    orderRows.append(row)
  }
  orderVerdict.textContent = view.badge
  orderVerdict.classList.toggle('differs', view.differs)
  orderReason.textContent = view.reason
}

for (const b of orderButtons) {
  b.addEventListener('click', () => renderOrder(b.dataset.orderMode))
}
renderOrder('all')

// Preview 3: Real scripts/theseus-interface diagnosis output
const diagButtons = document.querySelectorAll('[data-diag-mode]')
const diagTerminal = document.getElementById('home-diag-terminal')
const diagBadge = document.getElementById('home-diag-badge')
const diagSummary = document.getElementById('home-diag-summary')
const diagNotes = document.getElementById('home-diag-notes')

const diagViews = {
  missing: {
    badge: 'insufficient_abstraction · C++ OK, rules too blind',
    differs: true,
    summary: 'When a proof gets stuck, Theseus tells you whether to debug C++, retry tactics, or widen the proof interface — and proves all three claims in Lean.',
    lines: [
      ['gate   insufficient_abstraction   lock 2b1c17829ac9   rules 17fcb915e7d3', 'term-warn'],
      ['  [0] (224, 128) -> 0   557 nodes   15 forks   16 leaves', 'term-dim'],
      ['  [1] (225, 128) -> 1   549 nodes   15 forks   16 leaves', 'term-dim'],
      ['  [2] (237, 160) -> 0   1077 nodes   31 forks   32 leaves', 'term-warn'],
      ['  [3] (225, 160) -> 1   549 nodes   15 forks   16 leaves', 'term-dim'],
      ['  [4] (224, 191) -> 1   557 nodes   15 forks   16 leaves', 'term-warn'],
      ['  [5] (237, 159) -> 1   1077 nodes   31 forks   32 leaves', 'term-dim'],
      ['  current  ∅   cost 0', 'term-warn'],
      ['  incompatible input indices [2, 4]', 'term-warn'],
      ['  minimum  E0, ED   cost 2', 'term-ok'],
      ['  leanchecker  Imported Spec Rules Proof', 'term-ok']
    ],
    notes: [
      ['gate insufficient_abstraction', 'Do not edit the C++ — all 6 inputs pass across all 128 execution paths. The proof interface is what is missing information.'],
      ['incompatible input indices [2, 4]', 'Inputs (237, 160) -> Reject and (224, 191) -> Accept contradict every available rule when lead is hidden. Retrying tactics cannot succeed.'],
      ['minimum E0, ED cost 2', 'Cheapest repair: expose just two 1-bit checks (lead == 0xE0 and lead == 0xED) instead of leaking the full first byte (cost 8).'],
      ['leanchecker Imported Spec Rules Proof', 'Lean independently verified all three theorems: C++ passes (App.result), current rules cannot prove it (App.missing), and cost 2 is optimal (App.optimal).']
    ]
  },
  fixed: {
    badge: 'verified · cost 2 · same C++ lock',
    differs: false,
    summary: 'Exposing just E0 (lead == 224) and ED (lead == 237) unblocks the proof immediately — with zero edits to decoder.cpp or Spec.lean.',
    lines: [
      ['gate   verified   lock 2b1c17829ac9   rules 17fcb915e7d3', 'term-ok'],
      ['  [0] (224, 128) -> 0   557 nodes   15 forks   16 leaves', 'term-dim'],
      ['  [1] (225, 128) -> 1   549 nodes   15 forks   16 leaves', 'term-dim'],
      ['  [2] (237, 160) -> 0   1077 nodes   31 forks   32 leaves', 'term-dim'],
      ['  [3] (225, 160) -> 1   549 nodes   15 forks   16 leaves', 'term-dim'],
      ['  [4] (224, 191) -> 1   557 nodes   15 forks   16 leaves', 'term-dim'],
      ['  [5] (237, 159) -> 1   1077 nodes   31 forks   32 leaves', 'term-dim'],
      ['  current  E0, ED   cost 2', 'term-ok'],
      ['  minimum  E0, ED   cost 2', 'term-ok'],
      ['  leanchecker  Imported Spec Rules Proof', 'term-ok']
    ],
    notes: [
      ['lock 2b1c17829ac9 (unchanged)', 'Exact same C++ source and specification lock as the failing run — confirming the code was right all along.'],
      ['current E0, ED cost 2', 'The proof interface now answers two yes/no questions about lead, separating the inputs into three clean groups.'],
      ['minimum E0, ED cost 2', 'Matches the proven lower bound: App.optimal certifies no combination costing less than 2 points works.'],
      ['leanchecker Imported Spec Rules Proof', 'Full proof replayed in an empty Lean kernel, including the decision-table strategy and 1,024-pair policy lift.']
    ]
  }
}

function renderDiag(mode) {
  const view = diagViews[mode]
  for (const b of diagButtons) {
    b.setAttribute('aria-pressed', String(b.dataset.diagMode === mode))
  }
  diagTerminal.replaceChildren()
  view.lines.forEach(([text, cls], idx) => {
    const span = document.createElement('span')
    span.className = cls
    span.textContent = text
    diagTerminal.append(span)
    if (idx < view.lines.length - 1) diagTerminal.append('\n')
  })
  diagBadge.textContent = view.badge
  diagBadge.classList.toggle('differs', view.differs)
  diagSummary.textContent = view.summary
  diagNotes.replaceChildren()
  for (const [key, desc] of view.notes) {
    const li = document.createElement('li')
    const code = document.createElement('code')
    code.textContent = key
    const span = document.createElement('span')
    span.textContent = desc
    li.append(code, span)
    diagNotes.append(li)
  }
}

for (const b of diagButtons) {
  b.addEventListener('click', () => renderDiag(b.dataset.diagMode))
}
renderDiag('missing')
