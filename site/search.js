// Display the subscript logs in reads.json. No verification runs in the browser.
const keys = document.querySelector("#keys");
const table = document.querySelector(".probes table");
const samples = JSON.parse(table.dataset.samples);
const columns = [...table.querySelectorAll("col")].slice(1);
const explanations = {
  2: "The very first element qualifies. Only the full scan reads every value.",
  5: "The stride search checks index 3 twice before landing on the 5 at index 2.",
  7: "Index 3 holds the first 7. The stride search reads that same element three times.",
  8: "There is no 8. The first larger value is 9, just beyond the three 7s.",
  13: "Every element is smaller. Stride reads only the last value, then returns the length."
};

keys.addEventListener("click", event => {
  if (!event.target.matches("button")) return;
  const key = event.target.textContent;
  const sample = samples[key];
  for (const button of keys.querySelectorAll("button")) {
    button.setAttribute("aria-pressed", String(button === event.target));
  }
  columns.forEach((col, index) => col.classList.toggle("answer", index === sample.answer));
  for (const row of table.tBodies[0].rows) {
    const reads = sample[row.dataset.method];
    row.querySelector("small").textContent = reads.length === 1 ? "1 read" : reads.length + " reads";
    columns.forEach((_, index) => {
      const count = reads.filter(i => i === index).length;
      row.cells[index + 1].textContent = "●".repeat(count);
      row.cells[index + 1].setAttribute("aria-label", count === 1 ? "1 read" : count + " reads");
    });
  }
  document.querySelector("#answer").textContent = sample.answer;
  document.querySelector("#reading").textContent = explanations[key];
});
keys.hidden = false;
