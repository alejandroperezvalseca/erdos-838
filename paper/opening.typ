#set document(
  title: "Bounds for the Erdős–Hammer coefficient of convex subsets",
  author: "Alejandro Perez-Valseca",
  keywords: ("Erdős problem 838", "convex position", "convex subsets", "planar point sets", "Lean 4"),
)
#show: article
#align(center)[
  #set par(justify: false, first-line-indent: 0pt)
  #v(4pt)
  #text(size: 17pt, weight: "bold", hyphenate: false)[Bounds for the Erdős–Hammer coefficient\ of convex subsets]
  #v(11pt)
  #text(size: 11.5pt)[Alejandro Perez-Valseca]
  #v(3pt)
  #text(size: 10.5pt)[PUBLICATION-DATE]
  #v(9pt)
]
#pad(x: 26pt)[
  #set text(size: 9.9pt)
  #set par(first-line-indent: 0pt)
  *Abstract.* Let $f(n)$ be the least number of subsets in convex position among all sets of $n$ points in general position in the plane. It is known that $log_2 f(n) \/ (log_2 n)^2$ has a limit $c$. We prove that #box[$0.390625 < c <= 0.4438584028$]. A hierarchy of binary decisions on monotone paths gives the upper bound. For the lower bound we start from the construction of Howe, Huffman, Kohlmeyer and Kruer, separate families of paths by line tests, and estimate the change in their counts under both grid coarsening and boundary expansion. The lower bound relies on a construction in an unrefereed manuscript of Howe, Huffman, Kohlmeyer and Kruer. The numerical parts of both proofs are checked by exact arithmetic. We also give two asymptotic equivalents of $ln f(n)$ with explicit errors. Lean 4 verifies the equivalents and the wider interval $[3\/8, 2349\/5000]$. The exact value of $c$ remains open.
]
#v(4pt)
