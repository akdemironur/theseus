'use strict'

// Sticky table-of-contents highlight and mobile jump menu for scrolling guides.
const sections = Array.from(document.querySelectorAll('main section[id]'))
const menu = document.getElementById('chapter')
const links = Array.from(document.querySelectorAll('#chapters a'))

if (menu && links.length) {
  links.forEach((link, i) => menu.add(new Option((i + 1) + '. ' + link.textContent, link.hash)))
  if (document.getElementById('setup') && !links.some(l => l.hash === '#setup')) {
    menu.add(new Option('SDK setup', '#setup'))
  }
  menu.addEventListener('change', () => {
    const target = document.querySelector(menu.value)
    if (target) target.scrollIntoView({ behavior: 'smooth', block: 'start' })
    history.replaceState(null, '', menu.value)
  })
}

function markActive(id) {
  for (const link of links) {
    if (link.hash === '#' + id) link.setAttribute('aria-current', 'step')
    else link.removeAttribute('aria-current')
  }
  if (menu && Array.from(menu.options).some(o => o.value === '#' + id)) {
    menu.value = '#' + id
  }
}

if (sections.length) {
  const initial = location.hash.slice(1)
  markActive(sections.some(s => s.id === initial) ? initial : sections[0].id)

  if ('IntersectionObserver' in window) {
    const visible = new Set()
    const observer = new IntersectionObserver(entries => {
      for (const entry of entries) {
        if (entry.isIntersecting) visible.add(entry.target.id)
        else visible.delete(entry.target.id)
      }
      const first = sections.find(s => visible.has(s.id))
      if (first) markActive(first.id)
    }, { rootMargin: '-96px 0px -55% 0px', threshold: 0 })

    for (const section of sections) observer.observe(section)
  }
}
