#set page(
  paper: "a4",
  margin: (x: 59pt, top: 59pt, bottom: 56pt),
  header-ascent: 16pt,
  header: context if counter(page).get().first() > 1 {
    set text(size: 9pt)
    block(width: 100%, inset: (bottom: 4pt), stroke: (bottom: 0.4pt),
      grid(columns: (1fr, auto), [Alejandro Perez-Valseca], [_Erdős problem 838 · A mark-dependent cutoff_]))
  },
  footer: context align(center, text(size: 9.5pt, counter(page).display("1"))),
)
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en", hyphenate: true)
#set par(justify: true, leading: 0.52em, spacing: 0.50em, first-line-indent: 1.3em)
#show heading.where(level: 2): it => block(above: 13pt, below: 7pt, sticky: true,
  text(size: 12.5pt, weight: "bold", it.body))
#show link: set text(fill: rgb("#1f3f77"))
#show math.equation: set text(font: "New Computer Modern Math")
#show math.equation.where(block: false): it => box(it)
#show math.equation.where(block: true): set block(above: 0.7em, below: 0.7em, breakable: false)
#set raw(theme: none)
#show raw: set text(font: "DejaVu Sans Mono", size: 8.6pt)
#show raw.where(block: false): it => box(it)
#show raw.where(block: true): it => block(above: 6pt, below: 6pt, inset: (left: 12pt), it)
#show table: set text(size: 9.6pt)
#set table(stroke: none, inset: (x: 8pt, y: 2.85pt))
#show enum: set block(above: 7pt, below: 7pt)
#show figure: set block(above: 8pt, below: 8pt)
#let proof-end = [#h(1fr)#sym.wj#sym.space.nobreak#box($square$)]
#let entry(key, body) = [
  #block(width: 100%, above: 6pt, below: 6pt)[
    #set par(justify: false, first-line-indent: 0pt, leading: 0.4em)
    #set text(size: 9.2pt)
    #grid(columns: (26pt,1fr), [[#key]], body)
  ]#label("ref-"+key)
]
