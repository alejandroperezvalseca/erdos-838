// Figure 1. Two blocks for r = 2. Heights are computed from the expansions.
#let long-first = "110110010100"
#let short-first = "101001101100"
#let teal = rgb("#00686b")
#let brown = rgb("#a4441f")
#let dx = 25pt
#let dy = 15pt
#let ox = 24pt
#let oy = 8pt
#let rows = 6
#let columns-count = 12
#let at(t, h) = (ox + t * dx, oy + (rows - h) * dy)
#let heights(word) = {
  let h = 0
  let out = (0,)
  for bit in word.clusters() {
    if bit == "1" { h += 1 }
    out.push(h)
  }
  out
}
#let seg(a, b, stroke) = place(line(start: a, end: b, stroke: stroke))
#let dot(p, r, fill) = place(dx: p.at(0) - r, dy: p.at(1) - r, circle(radius: r, fill: fill))
#let note(p, body, dw: 0%, dh: 0%) = context {
  let m = measure(body)
  place(dx: p.at(0) + dw * m.width, dy: p.at(1) + dh * m.height, body)
}
#let path(word, color, dash) = {
  let hs = heights(word)
  let stroke = (paint: color, thickness: 1.5pt, dash: dash, cap: "round", join: "round")
  place(curve(stroke: stroke, curve.move(at(0, 0)), ..range(1, hs.len()).map(t => curve.line(at(t, hs.at(t))))))
  dot(at(5, hs.at(5)), 2.8pt, color)
}
#box(width: ox + columns-count * dx + 8pt, height: oy + rows * dy + 52pt)[
  #set text(size: 8.6pt)
  #set par(first-line-indent: 0pt)
  #for h in range(rows + 1) {
    seg(at(0, h), at(columns-count, h), 0.35pt + luma(215))
    if calc.even(h) { note((ox - 6pt, at(0, h).at(1)), [#h], dw: -100%, dh: -50%) }
  }
  #for t in range(columns-count + 1) {
    seg(at(t, 0), at(t, rows), 0.35pt + luma(if t == 5 { 120 } else { 225 }))
    note((at(t, 0).at(0), at(t, 0).at(1) + 5pt), if t == 5 { strong[#t] } else [#t], dw: -50%)
  }
  #path(long-first, teal, "solid")
  #path(short-first, brown, (4pt, 4pt))
  #for (i, item) in (
    (teal, "solid", $(2, 1)$, "1101100 10100", [4 ones at position 5]),
    (brown, (4pt, 4pt), $(1, 2)$, "10100 1101100", [2 ones at position 5]),
  ).enumerate() {
    let (color, dash, name, word, text-body) = item
    let y = at(0, 0).at(1) + 28pt + i * 16pt
    seg((ox, y), (ox + 22pt, y), (paint: color, thickness: 1.5pt, dash: dash))
    note((ox + 30pt, y), name, dh: -50%)
    note((ox + 66pt, y), text(font: "DejaVu Sans Mono", size: 8.2pt, word), dh: -50%)
    note((ox + columns-count * dx, y), text-body, dw: -100%, dh: -50%)
  }
]
