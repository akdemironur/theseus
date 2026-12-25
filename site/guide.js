'use strict'

// Static guide. The results below come from the two builds of examples/dart.
const samples = [
  // input, original, fixed, expected, explanation
  ['0', true, false, false, 'For an unsigned 32-bit input, 0 − 1 wraps to 4,294,967,295. A bitwise AND with zero gives zero, so the original comparison returns true.'],
  ['1', true, true, true, '1 is 2⁰. Subtracting one leaves zero, so the bit test succeeds.'],
  ['2', true, true, true, '2 is 2¹. In binary, 10 AND 01 gives 00.'],
  ['3', false, false, false, '3 is between two powers of two. In binary, 11 AND 10 gives 10, which is nonzero.'],
  ['4', true, true, true, '4 is 2². In binary, 100 AND 011 gives 000.'],
  ['2147483648', true, true, true, '2,147,483,648 is 2³¹, the largest power of two that fits in an unsigned 32-bit integer.'],
  ['4294967295', false, false, false, '4,294,967,295 has all 32 bits set. The bit test clears only the lowest bit, leaving 31 bits set.']
]
const versions = document.querySelectorAll('[data-version]')
const inputs = document.querySelectorAll('.inputs button')
const sourceLink = document.getElementById('source-link')
const original = sourceLink.href
const corrected = document.getElementById('fixed-line').href
const reason = document.getElementById('reason')
const predicate = document.getElementById('predicate')
const verdict = document.getElementById('verdict')
let selected = samples[0]
let fixed = false

function compare() {
  const [x, before, after, expected, explanation] = selected
  const actual = fixed ? after : before
  for (const button of inputs) {
    button.setAttribute('aria-pressed', String(button.textContent === x))
  }
  for (const button of versions) {
    button.setAttribute('aria-pressed', String((button.dataset.version === 'fixed') === fixed))
  }
  sourceLink.href = fixed ? corrected.replace('#L33', '#L31-L34') : original
  predicate.textContent = fixed ? '((x & (x - 1)) == 0) && (x != 0)' : '(x & (x - 1)) == 0'
  predicate.classList.toggle('changed', fixed)
  document.getElementById('actual').textContent = String(actual)
  document.getElementById('wanted').textContent = String(expected)
  verdict.classList.toggle('differs', actual !== expected)
  verdict.textContent = actual !== expected ? 'Mismatch' : 'Match'
  reason.textContent = x === '0' && fixed
    ? 'The bit test still succeeds, but the new condition x != 0 is false. The function now rejects zero.'
    : explanation
}

for (const button of versions) {
  button.addEventListener('click', () => {
    fixed = button.dataset.version === 'fixed'
    compare()
  })
}
for (const button of inputs) {
  button.addEventListener('click', () => {
    selected = samples.find(row => row[0] === button.textContent)
    compare()
  })
}

// Color Lean source without changing the text a reader selects.
for (const block of document.querySelectorAll('pre[data-dart="spec"] code, pre[data-dart="proof"] code')) {
  const tokens = block.textContent.split(/(--[^\n]*|\b(?:def|theorem|import|open|namespace|end|private|match|with|fun|by|then|else|if|let|Claim|expected|observed|result)\b)/)
  block.replaceChildren()
  tokens.forEach((token, index) => {
    if (index % 2 === 0) {
      block.append(token)
      return
    }
    const span = document.createElement('span')
    span.className = token.startsWith('--') ? 'comment'
      : ['Claim','expected','observed','result'].includes(token) ? 'fn' : 'kw'
    span.textContent = token
    block.append(span)
  })
}
