'use strict'

const byId = id => document.getElementById(id)
const all = sel => document.querySelectorAll(sel)
function el(tag, text, cls) {
  const n = document.createElement(tag)
  if (text !== undefined) n.textContent = text
  if (cls) n.className = cls
  return n
}

// =========================================================================
// Instrument 1: Try to patch check_bounds() — Signed UB & Impossibility
// =========================================================================
const patchModes = {
  signed: {
    cmd: 'theseus --all examples/frame/frame_ub.cpp',
    file: 'examples/frame/frame_ub.cpp',
    scope: 'Signed int · Clang 22.1.4 -O0 vs -O2 vs Theseus',
    code: `bool check_bounds(int total, int cap) {\n    return total >= 0 && total <= cap;   // Clang -O2 deletes total >= 0\n}\nbool accept_frame(int header, int payload, int cap) {\n    if (header < 0 || payload < 0 || cap < 0) return false;\n    return check_bounds(header + payload, cap);   // signed overflow UB!\n}`,
    flow: [
      ['Debug (-O0) · accept_frame(16, 2147483647, 1024)', '16 + 2147483647 wraps to -2147483633 → total >= 0 is false → test passes!', '⚠ FALSE PASS (0)', 'warn'],
      ['Release (Clang 22 -O2) · accept_frame(16, 2147483647, 1024)', 'LLVM emits `add nuw nsw i32`, assumes no signed overflow, deletes `total >= 0` → returns true!', '✕ EXPLOIT (2 GB)', 'bad'],
      ['Theseus · theseus --all examples/frame/frame_ub.cpp', 'ub examples/frame/frame_ub.cpp:9:25: signed integer overflow', '✕ UB CAUGHT', 'bad']
    ],
    ok: false,
    title: 'Signed UB hides in -O0 tests and becomes a 2 GB-into-1 KB bypass at -O2',
    note: 'Because C++20 forbids signed overflow, Clang 22 -O2 optimizes `total >= 0` away via `add nuw nsw`. Switching to `unsigned int` (next tab) removes the UB — and immediately hits a deeper impossibility.'
  },
  orig: {
    cmd: 'theseus repairability --editable check_bounds',
    file: 'examples/frame/frame_unsigned.cpp',
    scope: 'Editable: check_bounds only',
    code: `bool check_bounds(unsigned int total, unsigned int cap) {\n    return total <= cap;\n}\nbool accept_frame(unsigned int header, unsigned int payload, unsigned int cap) {\n    return check_bounds(header + payload, cap);   // fixed caller\n}`,
    flow: [
      ['Packet A · accept_frame(0u, 0u, 1024u)', 'calls check_bounds(0u, 1024u) → returns true (needed: true)', '✓ PASS', 'ok'],
      ['Packet B · accept_frame(16u, 4294967280u, 1024u)', '16u + 4294967280u wraps to 0u → calls check_bounds(0u, 1024u) → returns true!', '✕ EXPLOIT (4 GB)', 'bad']
    ],
    ok: false,
    title: 'IMPOSSIBLE inside check_bounds — both packets arrive as check_bounds(0u, 1024u)',
    note: 'Keeping total <= cap silently accepts a 4 GB frame into a 1 KB buffer. Try `total > 0 && total <= cap` above to see why no tweak inside check_bounds can escape the collision.'
  },
  nonzero: {
    cmd: 'theseus repairability --editable check_bounds',
    file: 'examples/frame/frame_unsigned.cpp',
    scope: 'Editable: check_bounds only',
    code: `bool check_bounds(unsigned int total, unsigned int cap) {\n    return total > 0 && total <= cap;   // attempt: reject wrapped 0!\n}\nbool accept_frame(unsigned int header, unsigned int payload, unsigned int cap) {\n    return check_bounds(header + payload, cap);   // fixed caller\n}`,
    flow: [
      ['Packet A · accept_frame(0u, 0u, 1024u)', 'calls check_bounds(0u, 1024u) → returns false (needed: true!)', '✕ BROKEN', 'bad'],
      ['Packet B · accept_frame(16u, 4294967280u, 1024u)', 'calls check_bounds(0u, 1024u) → returns false (needed: false)', '✓ REJECTED', 'ok']
    ],
    ok: false,
    title: 'STILL IMPOSSIBLE — every pure C++ body of check_bounds fails on A or B',
    note: 'Rejecting 0 stops the 4 GB attack but breaks the valid empty frame (0, 0, 1024). Because both packets reach check_bounds with identical arguments (0u, 1024u), Lean proves NO replacement body of any length can satisfy both.'
  },
  bit: {
    cmd: 'theseus requirements --editable check_bounds',
    file: '1-bit channel across the call boundary',
    scope: 'Minimum channel width: 1 bit',
    code: `// Callee now receives (total, cap) PLUS 1 overflow bit:\nbool check_bounds(unsigned int total, unsigned int cap, bool overflowed) {\n    return !overflowed && total <= cap;\n}`,
    flow: [
      ['Packet A · accept_frame(0u, 0u, 1024u)', 'calls check_bounds(0u, 1024u, overflowed = 0) → returns true', '✓ PASS', 'ok'],
      ['Packet B · accept_frame(16u, 4294967280u, 1024u)', 'calls check_bounds(0u, 1024u, overflowed = 1) → returns false', '✓ REJECTED', 'ok']
    ],
    ok: true,
    title: '1 extra bit separates the collision — and Lean proves 0 bits can never work',
    note: 'theseus requirements certifies both bounds: 0 extra bits fails for arbitrary functions, and 1 extra bit (whether the addition wrapped) is the exact mathematical minimum.'
  },
  caller: {
    cmd: 'theseus localize --editable accept_frame --editable check_bounds',
    file: 'examples/frame/frame_fixed.cpp',
    scope: 'Mandatory edit site: accept_frame',
    code: `bool accept_frame(int header, int payload, int cap) {\n    if (header < 0 || payload < 0 || cap < 0) return false;\n    return header <= cap && payload <= cap - header;\n}`,
    flow: [
      ['Packet A · accept_frame(0, 0, 1024)', '0 <= 1024 && 0 <= 1024 → returns true (zero UB)', '✓ ok 1', 'ok'],
      ['Packet B · accept_frame(16, 2147483647, 1024)', '16 <= 1024 && 2147483647 <= 1008 → returns false (zero UB)', '✓ ok 0', 'ok']
    ],
    ok: true,
    title: 'Moving the edit to accept_frame fixes both wraparound and -O2 signed UB',
    note: 'theseus localize proves accept_frame is mandatory in every working edit subset. Because 0 <= header <= cap, cap - header can never overflow or underflow — matching header + payload <= cap in unbounded integers ℤ.'
  }
}

function renderPatch(key) {
  const m = patchModes[key]
  all('[data-try]').forEach(b => b.setAttribute('aria-pressed', String(b.dataset.try === key)))
  byId('p-cmd').textContent = m.cmd
  byId('p-file').textContent = m.file
  byId('p-scope').textContent = m.scope
  byId('p-code').textContent = m.code

  const flow = byId('p-flow')
  flow.replaceChildren()
  for (const [call, mid, res, cls] of m.flow) {
    const r = el('div', undefined, 'flow-row ' + cls)
    r.append(el('span', call, 'f-call'), el('span', res, 'f-res'), el('span', mid, 'f-mid'))
    flow.append(r)
  }

  const box = byId('p-verdict')
  box.classList.toggle('ok', m.ok)
  byId('p-title').textContent = m.title
  byId('p-note').textContent = m.note
}
all('[data-try]').forEach(b => b.addEventListener('click', () => renderPatch(b.dataset.try)))
renderPatch('orig')

// =========================================================================
// Instrument 2: Live 6-cell read-cost adversary (min(i, n - i))
// =========================================================================
const arr = [7, 7, 7, 4, 4, 4]
const seen = new Set([0, 3])

function renderAdversary() {
  const row = byId('q-cells')
  row.replaceChildren()

  const missL = [0, 1, 2].find(i => !seen.has(i))
  const missR = [3, 4, 5].find(i => !seen.has(i))
  const fooled = missL !== undefined && missR !== undefined

  for (let i = 0; i < 6; i++) {
    if (i === 3) row.append(el('div', '|', 'cells-cut'))
    const isRead = seen.has(i)
    const isSwap = fooled && (i === missL || i === missR)
    const btn = el('button', undefined, 'cell' + (isSwap ? ' swapped' : ''))
    btn.type = 'button'
    btn.setAttribute('aria-pressed', String(isRead))
    btn.append(
      el('span', 'data[' + i + ']', 'ci'),
      el('span', isSwap ? (i < 3 ? '7→4' : '4→7') : String(arr[i]), 'cv'),
      el('span', isRead ? 'Read' : isSwap ? 'Swapped' : 'Unread', 'ct')
    )
    btn.addEventListener('click', () => {
      if (seen.has(i)) seen.delete(i)
      else seen.add(i)
      renderAdversary()
    })
    row.append(btn)
  }

  const box = byId('q-verdict')
  box.classList.toggle('ok', !fooled)
  if (fooled) {
    byId('q-title').textContent = 'Fooled (' + seen.size + ' reads) — adversary swaps data[' + missL + '] ↔ data[' + missR + ']'
    byId('q-note').textContent = 'Every cell you read keeps the same value and total stays 3, yet data[0..3) now has only 2 sevens instead of 3. Click cells until an entire half (3 cells) is inspected.'
  } else {
    const side = missL === undefined ? 'left half (prefix count)' : 'right half (total = count + suffix)'
    byId('q-title').textContent = seen.size === 3
      ? 'Unbreakable at 3 reads — matches Lean lower bound min(3, 3) = 3'
      : 'Unbreakable (' + seen.size + ' reads) — 3 reads already suffice'
    byId('q-note').textContent = 'You inspected the entire ' + side + '. No swap can hide a changed prefix count without changing a cell you read.'
  }
}

byId('q-left').addEventListener('click', () => { seen.clear(); [0, 1, 2].forEach(i => seen.add(i)); renderAdversary() })
byId('q-right').addEventListener('click', () => { seen.clear(); [3, 4, 5].forEach(i => seen.add(i)); renderAdversary() })
byId('q-clear').addEventListener('click', () => { seen.clear(); renderAdversary() })
renderAdversary()
