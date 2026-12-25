'use strict'

const byId = id => document.getElementById(id)
const all = selector => document.querySelectorAll(selector)
function make(tag, text, className) {
  const el = document.createElement(tag)
  if (text !== undefined) el.textContent = text
  if (className) el.className = className
  return el
}

function buttons(selector, attribute, initial, render) {
  const group = all(selector)
  function select(value) {
    group.forEach(b => b.setAttribute('aria-pressed', String(b.dataset[attribute] === value)))
    render(value)
  }
  group.forEach(b => b.addEventListener('click', () => select(b.dataset[attribute])))
  select(initial)
}

const verdict = expected => expected ? 'Accept' : 'Reject'

// Step 1: Evaluation-order bug in decoder.cpp
function showSource(target, saved) {
  const source = saved ? example.saved : example.original
  const text = source.slice(source.indexOf('int accept')).trimEnd()
  const parts = text.split(saved ? /(const int saved = lead\+\+;|saved)/ : /(lead\+\+)/)
  target.replaceChildren(...parts.map((s, i) => i % 2 ? make('span', s, saved ? 'fn' : 'changed') : s))
}

const witness = example.violation
const fork = example.choices.find(c => c.site.includes('first'))
byId('source-line').textContent = fork.site.split(':')[1]
const wrongAnswer = verdict(Number(witness.actual[1]))
const [lead, middle, expected] = example.rows[witness.index]
byId('cpp').textContent = example.original
showSource(byId('snippet'), false)

buttons('[data-run]', 'run', 'both', mode => {
  const limited = mode === 'limited'
  const orders = byId('orders')
  orders.replaceChildren()
  for (const other of [false, true]) {
    const line = make('div')
    const skipped = other && limited
    const checked = other ? lead + 1 : lead
    line.append(
      make('span', other ? 'Right argument runs first' : 'Left argument runs first'),
      make('span', skipped ? 'Skipped in single-order run' : 'first() receives lead = ' + checked),
      make('b', skipped ? 'Not checked' : other ? wrongAnswer + ' (wrong)' : verdict(expected),
        skipped ? 'skipped' : other ? 'no' : 'yes')
    )
    orders.append(line)
  }
  byId('finding').textContent = limited
    ? 'Status: unknown — another C++20 order was not checked.'
    : 'Status: incorrect — valid C++20 execution accepts invalid UTF-8.'
  byId('reason').textContent = limited
    ? 'A test using left-to-right order passes. Because the second order was cut off, Theseus refuses to report verified.'
    : 'When the right lead++ runs first, it increments lead from 224 to 225 before the left side reads it. Theseus recorded the ' +
      witness.path.length + '-step failing execution and Lean verified it.'
})

// Step 2: Fix and all-order verification
const paths = example.rows.reduce((sum, row) => sum + row[3], 0)
buttons('[data-version]', 'version', 'saved', version => {
  const saved = version === 'saved'
  showSource(byId('edited'), saved)
  const result = byId('code-result')
  result.classList.toggle('works', saved)
  result.querySelector('strong').textContent = saved
    ? 'Verified: all six boundary inputs pass across every C++20 order.'
    : 'Bug found: the original code fails on 224 128 128.'
  result.querySelector('p').textContent = saved
    ? 'Theseus explored all ' + paths + ' permitted execution paths across the six inputs. Every path returned the required answer and Lean checked the proof.'
    : 'Under right-to-left argument evaluation, accept(224, 128) returns 1 (Accept) instead of 0 (Reject).'
  const table = byId('verified-rows')
  table.replaceChildren()
  for (const [i, [a, b, required, leaves]] of example.rows.entries()) {
    if (!saved && i !== witness.index) continue
    const row = table.insertRow()
    row.insertCell().textContent = [a, b, 128].join(' ')
    row.insertCell().textContent = verdict(required)
    row.insertCell().append(make('b', saved ? verdict(required) : wrongAnswer, saved ? 'yes' : 'no'))
    row.insertCell().textContent = saved ? String(leaves) : '1 failing path'
  }
  byId('checked-caption').textContent = saved ? 'All 6 boundary inputs on the fixed C++' : 'First counterexample on the original C++'
  byId('run-scope').textContent = saved
    ? 'Each path count is the number of C++20 evaluation orders explored for that input (128 total across all six).'
    : 'Theseus stopped once it found a valid C++20 path producing the wrong answer.'
})

// Step 3: Code bug vs. weak proof rules
const cases = conflictRows()
let repaired = false

function showDiagnosis() {
  const possible = byId('possible')
  possible.className = repaired ? 'accept' : 'reject'
  possible.textContent = repaired ? '✓ Proof verified (cost 2)' : '× No proof possible'
  byId('conflict-title').textContent = repaired
    ? 'Exposing two 1-bit flags about the first byte unblocks the proof.'
    : 'With the first byte hidden, every rule fails on at least one of these two inputs.'
  byId('conflict-explanation').textContent = repaired
    ? 'Instead of leaking the entire first byte, the interface only answers “is lead == 224?” and “is lead == 237?”. Each column can now pick its own valid range.'
    : 'The table below tries all three rules when the proof cannot see the first byte. Every row has an ✕, so no single rule can cover both columns.'

  const table = byId('matrix')
  table.tHead.replaceChildren()
  table.tBodies[0].replaceChildren()
  function row(label, render, header = false) {
    const line = (header ? table.tHead : table.tBodies[0]).insertRow()
    const name = make('th', label)
    name.scope = 'row'
    line.append(name)
    for (const c of cases) {
      const cell = make(header ? 'th' : 'td')
      if (header) cell.scope = 'col'
      cell.append(render(c))
      line.append(cell)
    }
  }
  function answer(actual, required) {
    const ok = actual === required
    return make('span', (ok ? '✓ ' : '✕ ') + verdict(actual), ok ? 'yes' : 'no')
  }
  row('Input (first → second)', c => c.first + ' → ' + c.second, true)
  row('Required answer', c => make('strong', verdict(c.required) + ' ' + c.second))
  if (repaired) {
    row('First byte observed', c => String(c.first))
    row('Range chosen', c => c.selected.join('–'))
    row('Result', c => answer(c.answer, c.required))
  } else {
    ranges.forEach((range, i) => row('Allow ' + range.join('–'), c => answer(c.attempts[i], c.required)))
  }

  const notice = byId('decision')
  notice.classList.toggle('works', repaired)
  notice.querySelector('strong').textContent = repaired
    ? 'Proof verified for all six inputs — with zero C++ changes.'
    : 'No rule works for both inputs. Retrying proof search cannot succeed.'
  notice.querySelector('p').textContent = repaired
    ? 'Theseus generated the proof, and Lean verified both that it works and that no option costing less than 2 points works.'
    : 'Theseus proved the C++ is fine and pinpointed the cheapest fix to the proof interface: let it check whether the first byte is 224 or 237.'
  byId('apply').textContent = repaired ? 'Show the conflict again' : 'Apply Theseus’s 2-point fix'
  const termOut = byId('report-output')
  termOut.replaceChildren()
  const rawLines = example.terminal[+repaired].trimEnd().split('\n')
  rawLines.forEach((line, idx) => {
    let cls = ''
    if (line.includes('insufficient_abstraction') || line.includes('incompatible input') || line.includes('current  ∅')) {
      cls = 'term-warn'
    } else if (!repaired && (line.includes('[2] (237, 160)') || line.includes('[4] (224, 191)'))) {
      cls = 'term-warn'
    } else if (line.includes('gate   verified') || line.includes('current  E0, ED') || line.includes('minimum  E0, ED') || line.includes('leanchecker')) {
      cls = 'term-ok'
    } else if (line.trimStart().startsWith('[') || line.trimStart().startsWith('site ')) {
      cls = 'term-dim'
    }
    if (cls) termOut.append(make('span', line, cls))
    else termOut.append(line)
    if (idx < rawLines.length - 1) termOut.append('\n')
  })
  byId('report-explanation').textContent = repaired
    ? 'After exposing E0 (224) and ED (237), the exact same command reports verified on the exact same lock digest — proving the C++ never needed to change.'
    : 'Notice how one single CLI report separates all three questions: the C++ passes all 6 cases (128 leaves), the current interface (∅) fails on inputs [2] and [4], and the cheapest repair is E0 + ED (cost 2).'
  const breakdown = byId('report-breakdown')
  breakdown.replaceChildren()
  const items = repaired ? [
    ['gate verified · lock 2b1c17829ac9', 'Same C++ source and Spec lock as before — zero C++ edits were needed.'],
    ['[0]..[5] (128 leaves total)', 'Every boundary input passes across all permitted C++20 evaluation orders.'],
    ['current E0, ED cost 2', 'The interface now asks two 1-bit questions (lead == 0xE0, lead == 0xED), matching the proven minimum cost.'],
    ['leanchecker Imported Spec Rules Proof', 'Lean independently replayed the C++ proof, the working strategy, and the optimality proof.']
  ] : [
    ['gate insufficient_abstraction', 'The C++ code meets the spec — do not debug C++. The problem is that the proof interface is too blind.'],
    ['incompatible input indices [2, 4]', 'Pinpoints (237, 160) -> 0 and (224, 191) -> 1 as the minimal conflicting pair that rules out every available range.'],
    ['minimum E0, ED cost 2', 'Synthesizes the cheapest interface fix: expose lead == 224 (0xE0) and lead == 237 (0xED) instead of the full byte.'],
    ['leanchecker Imported Spec Rules Proof', 'All three claims — C++ passes, current rules cannot prove it, and cost 2 is optimal — are checked by Lean.']
  ]
  for (const [key, desc] of items) {
    const li = make('li')
    li.append(make('code', key), make('span', desc))
    breakdown.append(li)
  }

  const proof = example.proofs[repaired ? 2 : 1].split('\n\n')
  const names = repaired ? ['result', 'currentProof', 'optimal'] : ['result', 'missing', 'optimal']
  byId('certificate').textContent = names.map(name => proof.find(part => part.startsWith('theorem ' + name + ' '))).join('\n\n')
  byId('certificate-note').textContent = repaired
    ? 'result proves the C++ claim, currentProof gives the working rule strategy, and optimal proves no cheaper combination exists.'
    : 'result proves the C++ claim, missing proves no strategy works with the initial rules, and optimal certifies the cheapest repair.'
}

byId('apply').onclick = () => {
  repaired = !repaired
  showDiagnosis()
}
showDiagnosis()

// Step 4: Explore all 16 combinations
let base = 10
let mask = minimum
const num = n => n.toString(base).toUpperCase()
const interval = endpoints => endpoints.map(num).join('–')
const options = all('#options button')

function showClues() {
  const {cost, rows, works} = solve(mask)
  options[0].querySelector('span').textContent = 'Is first byte ' + num(224) + '?'
  options[1].querySelector('span').textContent = 'Is first byte ' + num(237) + '?'
  options.forEach((button, i) => button.setAttribute('aria-pressed', String(Boolean(mask & (1 << i)))))
  byId('cost').textContent = 'Total cost: ' + cost + (cost === 1 ? ' point' : ' points')
  byId('cheapest').disabled = mask === minimum
  byId('reset').disabled = mask === 0
  const notice = byId('answer')
  notice.classList.toggle('works', works)
  notice.querySelector('strong').textContent = !works
    ? 'No proof possible with these rules.'
    : mask === minimum ? 'Optimal: works at the lowest cost (2 points).' : 'Works, but costs more than necessary.'
  notice.querySelector('p').textContent = !works
    ? 'The highlighted rows look identical to the proof, so they must share one range — and no single range gives all of them the required answer.'
    : mask === minimum
      ? 'The two yes/no checks split the inputs into three clean groups, each matching one range rule.'
      : 'This combination succeeds, but Theseus already found a 2-point solution.'

  const table = byId('results')
  table.replaceChildren()
  for (const row of rows) {
    const tr = table.insertRow()
    if (!row.range) tr.className = 'blocked'
    const clues = row.group.clues.map(x => typeof x === 'number' ? num(x) : x ? 'Yes' : 'No')
    tr.insertCell().textContent = [row.first, row.middle].map(num).join(' ')
    tr.insertCell().textContent = verdict(row.expected)
    tr.insertCell().textContent = clues.join(', ') || 'None'
    tr.insertCell().textContent = row.range ? (mask & 8 ? 'Table · ' : '') + interval(row.range) : '—'
  }
}

options.forEach((button, i) => button.addEventListener('click', () => {
  mask ^= 1 << i
  showClues()
}))
byId('cheapest').onclick = () => { mask = minimum; showClues() }
byId('reset').onclick = () => { mask = 0; showClues() }
buttons('[data-base]', 'base', '10', value => { base = Number(value); showClues() })

// Step 5: 1,024-pair grid
const grid = byId('grid')
const firstByte = byId('first-byte')
const middleByte = byId('middle-byte')
for (let i = 224; i <= 239; i++) firstByte.add(new Option(i + ' (0x' + i.toString(16).toUpperCase() + ')', i))
for (let i = 128; i <= 191; i++) middleByte.add(new Option(i + ' (0x' + i.toString(16).toUpperCase() + ')', i))
for (const menu of [firstByte, middleByte]) {
  menu.addEventListener('change', () => selectPair(grid.children[firstByte.selectedIndex].children[middleByte.selectedIndex]))
}

let selectedCell
function selectPair(cell) {
  if (selectedCell) {
    selectedCell.tabIndex = -1
    selectedCell.setAttribute('aria-selected', 'false')
  }
  cell.tabIndex = 0
  cell.setAttribute('aria-selected', 'true')
  selectedCell = cell
  const a = Number(cell.parentElement.dataset.first)
  const b = Number(cell.dataset.middle)
  firstByte.value = String(a)
  middleByte.value = String(b)
  const [x, y, expected] = representative(a, b)
  const desc = a === x && b === y
    ? 'This pair is one of the six boundary cases directly checked on the C++ function.'
    : 'Maps to checked representative ' + [x, y, 128].join(' ') + ', which gets the same decision rule.'
  byId('selection').replaceChildren(
    make('strong', [a, b, 128].join(' ') + ' → ' + verdict(expected)),
    make('p', 'Allowed second-byte range for lead ' + a + ': ' + lookup(a).join('–') + '. ' + desc)
  )
}

for (let a = 224; a <= 239; a++) {
  const line = make('div')
  line.setAttribute('role', 'row')
  line.dataset.first = String(a)
  for (let b = 128; b <= 191; b++) {
    const [x, y, expected] = representative(a, b)
    const cell = make('button')
    cell.type = 'button'
    cell.dataset.middle = String(b)
    cell.setAttribute('role', 'gridcell')
    cell.tabIndex = -1
    const sample = x === a && y === b
    cell.setAttribute('aria-label', a + ', ' + b + ', ' + verdict(expected) + (sample ? ', checked C++ case' : ''))
    cell.classList.toggle('invalid', !expected)
    cell.classList.toggle('sample', sample)
    line.append(cell)
  }
  grid.append(line)
}
selectPair(grid.children[0].children[0])
grid.addEventListener('click', e => {
  if (e.target.matches('button')) selectPair(e.target)
})
grid.addEventListener('keydown', e => {
  const shift = {ArrowLeft: [0, -1], ArrowRight: [0, 1], ArrowUp: [-1, 0], ArrowDown: [1, 0]}[e.key]
  if (!shift) return
  e.preventDefault()
  const next = grid.children[firstByte.selectedIndex + shift[0]]
    ?.children[middleByte.selectedIndex + shift[1]]
  if (next) { selectPair(next); next.focus() }
})

// Step 6: Proof viewer
const conflict = example.hidden.conflict.map(i => example.rows[i].slice(0, 2).concat(128).join(' '))
const notes = [
  'App.violation replays the ' + example.violation.path.length +
    '-step execution path that accepts invalid UTF-8 224 128 128. The right-first branch occurs at step ' + fork.step + '.',
  'App.result proves the fixed C++ passes all 6 inputs. App.missing proves no single rule can satisfy both ' +
    conflict[0] + ' (Reject) and ' + conflict[1] + ' (Accept). App.optimal certifies the 2-point repair.',
  'App.currentProof verifies the 2-point strategy, App.frontier characterizes all 16 combinations, and App.intervalPolicy lifts the policy to all 1,024 byte pairs.'
]
buttons('[data-proof]', 'proof', '0', i => {
  byId('proof-note').textContent = notes[i]
  byId('lean').textContent = example.proofs[i]
  byId('lean').parentElement.scrollTop = 0
})
byId('audit').textContent = 'Recorded with Lean ' + example.lean + '. Replayed in an empty Lean kernel. C++ model digest prefix: ' + example.model.slice(0, 16) + '.'
