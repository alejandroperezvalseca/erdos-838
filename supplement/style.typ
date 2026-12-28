// Page layout and environments of the article. Only fonts embedded in Typst are used.
#let link-color = rgb("#1f3f77")
#let running-title = [Erdős problem 838 · A stronger lower bound]
#let running-author = [Alejandro Perez-Valseca]

#let article(body) = {
  set page(
    paper: "a4",
    margin: (x: 76pt, top: 74pt, bottom: 70pt),
    header-ascent: 22pt,
    header: context if counter(page).get().first() > 1 {
      set text(size: 9pt)
      block(width: 100%, inset: (bottom: 4pt), stroke: (bottom: 0.4pt),
        grid(columns: (1fr, auto), running-author, emph(running-title)))
    },
    footer: context align(center, text(size: 9.5pt, counter(page).display("1"))),
  )
  set text(font: "New Computer Modern", size: 10.8pt, lang: "en", hyphenate: true)
  set par(justify: true, leading: 0.6em, spacing: 0.6em, first-line-indent: 1.3em, linebreaks: "optimized")
  set heading(numbering: none)
  show heading.where(level: 1): it => block(above: 30pt, below: 14pt, width: 100%, sticky: true, align(center, text(size: 14.5pt, weight: "bold", it.body)))
  show heading.where(level: 2): it => block(above: 22pt, below: 10pt, sticky: true, text(size: 13pt, weight: "bold", it.body))
  show heading.where(level: 3): it => block(above: 16pt, below: 8pt, sticky: true, text(size: 11.2pt, weight: "bold", it.body))
  show link: set text(fill: link-color)
  show math.equation: set text(font: "New Computer Modern Math")
  show math.equation.where(block: true): set block(above: 0.95em, below: 0.95em, breakable: false)
  set raw(theme: none)
  show raw: set text(font: "DejaVu Sans Mono", size: 8.6pt)
  show raw.where(block: true): it => block(width: 100%, above: 10pt, below: 10pt, inset: (x: 9pt, y: 8pt), stroke: 0.4pt + luma(170), breakable: false)[
    #set par(justify: false, leading: 4.6pt, first-line-indent: 0pt)
    #it
  ]
  show table: set block(above: 10pt, below: 10pt)
  show table: set par(justify: false)
  show table: set text(size: 9.4pt)
  set table(stroke: none, inset: (x: 4pt, y: 3.6pt))
  show figure: set block(above: 14pt, below: 14pt)
  show figure.caption: it => block(width: 92%)[
    #set align(left)
    #set text(size: 9.6pt)
    #set par(justify: true, first-line-indent: 0pt)
    *#it.supplement #context it.counter.display().* #it.body
  ]
  set enum(indent: 0pt, body-indent: 6pt, spacing: 6pt)
  body
}

// A displayed equation. The build script stops if one does not fit in the text width.
#let eqn(number, idx, body) = {
  set math.equation(numbering: if number == "" { none } else { _ => "(" + number + ")" })
  layout(size => {
    let room = size.width - if number == "" { 0pt } else { 2 * 26pt }
    let width = measure(body).width
    if width > room [#metadata(idx + " " + number + ": " + repr(width) + " in " + repr(room))<overflow>]
  })
  if number == "" { body } else [#body#label("eq-" + number.replace("+", "plus"))]
}

#let statement(name, id, note: "", body) = [
  #block(above: 11pt, below: 11pt, width: 100%)[
    #set par(first-line-indent: 0pt)
    *#name#if note != "" [ (#note)].* #text(style: "italic", body)
  ]#label(id)
]

#let proof-end = [#h(1fr)#sym.wj#sym.space.nobreak#box($square$)]

#let reference(number, body) = [
  #block(above: 6pt, below: 6pt, width: 100%)[
    #set text(size: 9.6pt)
    #set par(first-line-indent: 0pt, justify: false, leading: 0.5em)
    #grid(columns: (20pt, 1fr), [[#number]], body)
  ]#label("ref-" + number)
]
