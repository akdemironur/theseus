'use strict'
const samples = [0, 100, 200]
const names = ['left', 'center', 'right']
function choose(attribute, render) {
  const buttons = [...document.querySelectorAll('[data-' + attribute + ']')]
  function select(active) {
    for (const button of buttons) button.setAttribute('aria-pressed', String(button === active))
    render(active.dataset[attribute])
  }
  for (const button of buttons) button.addEventListener('click', () => select(button))
  select(buttons.find(button => button.getAttribute('aria-pressed') === 'true'))
}

choose('order', order => {
  const args = []
  samples.forEach((pixel, i) => {
    const slot = Number(order[i])
    args[slot] = pixel
    document.getElementById('dest' + i).textContent = '→ ' + names[slot]
  })
  const result = (args[0] + args[1] * 2 + args[2]) / 4
  document.getElementById('call').textContent = 'blur(' + args.join(', ') + ')'
  const answer = document.getElementById('answer')
  answer.textContent = result === 100 ? '100 = 100' : result + ' ≠ 100'
  answer.className = result === 100 ? 'hit' : 'miss'
})

choose('value', value => {
  let passes = 0
  for (const cell of document.querySelectorAll('[data-need]')) {
    const ok = cell.dataset.need === value
    cell.textContent = ok ? 'Pass' : 'Fail'
    cell.className = ok ? 'hit' : 'miss'
    passes += Number(ok)
  }
  document.getElementById('score').textContent = passes + ' of 3 pass with this answer.'
})
