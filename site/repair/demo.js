'use strict';

const byId = id => document.getElementById(id);
const all = selector => document.querySelectorAll(selector);
const make = (tag, content, cls) => {
  const node = document.createElement(tag);
  if (content !== undefined) node.textContent = content;
  if (cls) node.className = cls;
  return node;
};
const answer = x => x ? 'Yes' : 'No';
const toggle = (node, pressed) => node.setAttribute('aria-pressed', String(pressed));

function shift() {
  const n = byId('shift').valueAsNumber;
  const value = 2 ** n;
  byId('count').textContent = n;
  byId('value').textContent = value.toLocaleString('en-US');
  byId('shift').setAttribute('aria-valuetext', n + ' places, giving ' + value);
  byId('binary').replaceChildren(...evidence.shifts.slice().reverse().map(i =>
    make('span', Number(i === n), i === n ? 'on' : '')));
}
byId('shift').addEventListener('input', shift);
byId('last').addEventListener('click', () => {
  byId('shift').value = 31;
  shift();
});
shift();

const reasoning = {
  keep: ['Keeping yes accepts 0 by mistake.', 'Both 0 and 8 reach decide(true). Keeping the answer preserves the original error.'],
  reject: ['Rejecting 0 also rejects 8.', 'You fixed the error at 0 but broke a correct result at 8. Dart already gives the correct answer for 3.'],
  extra: ['One more question separates 0 and 8.', 'On a yes from Dart, the caller can send one bit saying whether x is nonzero. On a no, the receiver can ignore that bit.']
};
function decision(rule) {
  const extra = rule === 'extra';
  all('[data-rule]').forEach(b => toggle(b, b.dataset.rule === rule));
  byId('visible').textContent = extra ? 'Answer + bit' : 'decide sees';
  let correct = 0;
  const rows = evidence.inputs.map(({x, original, tag, expected}) => {
    const actual = original && (extra ? tag : Number(rule === 'keep'));
    const good = actual === expected;
    correct += Number(good);
    const row = make('tr');
    const head = make('th', x);
    head.scope = 'row';
    row.append(head, make('td', answer(original)), make('td', extra ? answer(original) + ', ' + (original ? tag : '–') : answer(original)),
      make('td', (good ? '✓ ' : '✕ ') + answer(actual), good ? 'yes' : 'no'), make('td', answer(expected)));
    return row;
  });
  byId('decisions').replaceChildren(...rows);
  const score = byId('decision-score');
  score.className = 'verdict ' + (correct === rows.length ? 'yes' : 'no');
  score.textContent = correct + ' / ' + rows.length + ' correct';
  byId('reason').textContent = reasoning[rule][0];
  byId('explain').textContent = reasoning[rule][1];
}
all('[data-rule]').forEach(b => b.addEventListener('click', () => decision(b.dataset.rule)));
decision('keep');

const choices = {
  unchanged: ['The original helper accepts 0.', 'Both function bodies are fixed. The original answer already fails the first example.'],
  decision: ['Editing decide alone cannot work.', 'It receives yes for both 0 and 8. Enable IsPowerOfTwo to change the decision while x is available.'],
  helper: ['Changing the helper alone is enough.', 'It sees the original input. Theseus found the following body. Only the three examples are guaranteed.'],
  both: ['A working pair exists.', 'Theseus verified both replacement bodies together. Allowing just the first function to change is also enough.']
};
function sites() {
  const [producer, consumer] = ['producer', 'consumer'].map(id => {
    const node = byId(id);
    const selected = node.getAttribute('aria-pressed') === 'true';
    node.querySelector('small').textContent = selected ? 'Editable' : 'Fixed';
    return selected;
  });
  const name = producer ? (consumer ? 'both' : 'helper') : (consumer ? 'decision' : 'unchanged');
  const check = evidence.checks.find(item => item.name === name);
  const valid = check.status === 'verified_repair';
  byId('site-verdict').className = 'verdict ' + (valid ? 'yes' : 'no');
  byId('site-verdict').textContent = valid ? 'Verified on 3 inputs' : 'Impossible';
  byId('site-head').textContent = choices[name][0];
  byId('site-note').textContent = choices[name][1];
  byId('candidate').hidden = !valid;
  byId('body').textContent = valid ? check.preview.replace(/^\/\/ .*$/gm, '').trim()
    .replace('replacement_0', 'IsPowerOfTwo').replace('replacement_1', 'decide') : '';
}
all('.sites button').forEach(b => b.addEventListener('click', () => {
  toggle(b, b.getAttribute('aria-pressed') !== 'true');
  sites();
}));
sites();

const powers = new Set(Array.from({length: 32}, (_, i) => 2 ** i));
function compare() {
  const x = byId('sample').valueAsNumber;
  const valid = Number.isInteger(x) && x >= 0 && x < 2 ** 32;
  byId('input-error').hidden = valid;
  byId('comparison').hidden = !valid;
  all('[data-x]').forEach(b => toggle(b, Number(b.dataset.x) === x));
  if (!valid) return;
  const original = (x & (x - 1)) === 0;
  const results = [['Original Dart', original], ['Three-case patch', x === 8], ['Dart’s fix', original && x !== 0]];
  byId('comparison').replaceChildren(...results.map(([label, value]) => {
    const item = make('div');
    const good = powers.has(x) === value;
    item.append(make('span', label), make('b', answer(value) + (good ? ' · Correct' : ' · Wrong'), good ? 'yes' : 'no'));
    return item;
  }));
}
byId('sample').addEventListener('input', compare);
all('[data-x]').forEach(b => b.addEventListener('click', () => {
  byId('sample').value = b.dataset.x;
  compare();
}));
compare();

const titles = {
  shifts: 'No valid shift makes zero',
  bit: 'Exactly one extra bit suffices',
  unchanged: 'Unchanged code fails',
  decision: 'Editing decide alone fails',
  helper: 'A working body and proof that the helper must be editable',
  both: 'Both bodies editable',
  fixed: 'Upstream fix on all unsigned 32-bit inputs and all orders'
};
for (const check of evidence.checks) {
  const section = make('details');
  section.append(make('summary', titles[check.name]), make('p', check.name + '/Spec.lean · ' + check.status),
    make('pre', check.claim), make('p', 'Contract lock ' + check.lock, 'digest'));
  byId('records').append(section);
}
