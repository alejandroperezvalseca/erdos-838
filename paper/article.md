## 1. Introduction

A set is in convex position if no point belongs to the convex hull of the others. We include the empty set, singletons and pairs. Unchosen points are unrestricted. General position excludes collinear triples. Logs are binary unless written as \(\ln\).

Let \(f(n)\) be the minimum number of convex subsets of a general-position set of \(n\) points in the plane. We give bounds for the limit
\[
   c=\lim_{n\to\infty}\frac{\log f(n)}{(\log n)^2},
\]
which exists by [4]. Its exact value remains open.

### 1.1. Results

<!-- statement: Theorem 1 -->
With \(L=\log n\),
\[
 \frac{3}{8}
 \le \liminf_n\frac{\log f(n)}{L^2}
 \le \limsup_n\frac{\log f(n)}{L^2}
 \le\frac{382400}{813967}<0.4698 .                         \tag{1}
\]
<!-- end -->

Theorem 1 does not improve the earlier bounds in [6, 7], as explained in Section 1.2. We include its proof because Sections 7 and 8 build on it. The upper bound is self-contained. The lower bound uses the comparison of chain and convex-set counts in [3, 4], and the band lemma and restriction argument inside the proof of [4].

<!-- statement: Theorem 2 -->
We have
\[
  \limsup_n\frac{\log f(n)}{L^2}
   \le\frac{4438584028}{10^{10}}<\frac49 .
\]
<!-- end -->

<!-- statement: Theorem 3 -->
We have \(25/64<\liminf_n L^{-2}\log f(n)\). Thus the limit \(c\) in [4] satisfies
\[
   0.390625<c\le0.4438584028 .
\]
<!-- end -->

The upper bounds in Theorems 1 and 2 are bounds for the upper limit and do not use [4]. Theorem 3 uses the same input from the unrefereed manuscript [4] as Theorem 1, described in Section 6.2: the comparison of counts, the band lemma and the realized tree. The consequences used here are the band budgets and the bound \(H_0\) of Section 6.2, the estimates (4) and Lemma 4 for every \(h>0\). They do not involve the grid spacing \(\Delta\) and are proved in the Lean development behind the bound \(3/8\). The arguments of Section 8 are not formalized, including the use of Sections 6.3 and 6.4 with \(\Delta=L/m\).

Theorem 2 is proved in Section 7 by a finite schedule and a passage to the limit, and Theorem 3 is proved in Section 8. Both proofs are written, and their numerical parts are checked by exact arithmetic. Lean 4 verifies the wider interval \([3/8,0.4698]\).

Theorem 4 in Section 9 gives two asymptotic equivalents for \(\ln f(n)\) with explicit finite errors, by deletion and vertical duplication. Lean 4 verifies its finite bounds and both equivalents.

### 1.2. Earlier work

Erdős recorded the problem in 1978 after a conversation with J. Hammer, asking to determine or estimate \(f(n)\) [1, p. 52]. He proved \(n^{c_1\log n}<f(n)<n^{c_2\log n}\) for positive constants \(c_1,c_2\) and wrote that \(\log f(n)/(\log n)^2\) probably has a limit [1, p. 53]. Howe, Huffman, Kohlmeyer and Kruer prove that the limit exists and is positive [4]. Qin Zhao formalized the existence of the limit in Lean 4, with bounds that read \(1/8\le c\le1\) for binary logarithms [5].

Savova proves \(c\le1/2\), stated for the upper limit, and shows that \(1/2\) is the exact coefficient for recursively separated point sets [2]. Davis and OpenAI Codex prove \(c\ge1056250/4215849>0.25054\), stated for the lower limit, and refer to \(1/2\) as the conjectural coefficient [3]. The value \(1/2\) had been ruled out before this work. In notes deposited on 21 December 2026, Ibáñez Sánchez gives the upper bounds \(0.47540745\) and \(0.466\), the second one strict, and the lower bound \(3267/13000>0.2513\) [6]. A Lean 4 development by wispiANt, published on 22 December 2026, proves
\[
  \frac38\le c\le0.45373338733412
\]
and that a single program approximates \(c\) to any prescribed precision [7]. Thus the lower bound in Theorem 1 already appears in [7], and the upper bound in Theorem 1 is weaker than those in [6] and [7]. Apart from [1], we know of no refereed publication or independent human review of these works. We have read the notes [6] and the written account in [7], but have not checked their proofs in detail.

Several methods used below were already published in these works. The two notes of [6] on the upper bound realize words by points with a lexicographic order and an independent order of slopes, as in Lemma 1. They place coarse data early in the word and finer strings later, interleave their slopes, and bound a weighted number of cup or cap edges by a telescoping sum, as in Lemma 2. The note with the bound \(0.466\) distributes the two parts of each block over a schedule completed by independent binary blocks, a special case of the scheme in Section 7.1. The written account in [7] charges separations at fixed times to the prefix counts of ones and zeros along cups and caps, as in Section 7.1. It obtains \(3/8\) by counting the paths between two boundaries on all translates of a square grid. The monotonicity in the spacing, the disjointness forced by a separating square and the cutoff at three quarters of the scale correspond to Sections 6.1 and 6.4. The passage from points to the grid is different, since [7] uses homogeneous signs of triples and Section 6.3 uses line tests. We claim no priority for these common methods.

The new bounds are those of Theorems 2 and 3. As far as we know on 28 December 2026, no better bound on either side has been published.

### 1.3. Idea of the construction

An edge whose first differing bit occurs early has many possible destinations. As in [6], we encode coarse data early, here the symbol lengths, and fill in the contents later. An early difference forces a jump of several units in the running number of ones or zeros. Slopes make those jumps accumulate along a cup or a cap.

## 2. Words and point sets

<!-- statement: Lemma 1 -->
Any finite set of distinct binary words of a common length has a planar realization in general position, ordered lexicographically by abscissa. For each increasing triple the slopes of its two successive edges compare in any prescribed global order of the first differing positions.
<!-- end -->

*Proof.* Give position \(i\) of a word of length \(m\) a distinct real slope \(s_i\). Send a word \(u\) to
\[
                  p(u)=\sum_{i=1}^{m} u_i\epsilon^i(1,s_i).
\]
For a first difference at \(i\), the slope of the chord tends to \(s_i\) as \(\epsilon\downarrow0\). For any finite family of words, choose \(\epsilon>0\) small enough to preserve the lexicographic order in the horizontal coordinate and all comparisons between distinct limiting slopes. In any monotone triple of words the two consecutive first differences are distinct, since the middle word would otherwise need both bit values at the same position. Hence the points are in general position. \(\square\)

A cup is an increasing sequence in horizontal order with strictly increasing slopes. A cap has strictly decreasing slopes. Traverse cups forwards and caps backwards. In either traversal the first differences strictly increase in slope order, by applying the triple observation at consecutive edges. The changing bit goes from 0 to 1 on a cup and from 1 to 0 on a reversed cap.

Write \(C,U\) for the numbers of nonempty caps and cups, counting singletons in both. The upper and lower boundaries of a convex subset give a cap and a cup whose union determines the subset. This also works for one and two points. Thus there are at most \(1+CU\) convex subsets.

## 3. A weighted block

Choose \(r\in\{2,4,8,16\}\) and put \(q=r/2\). A symbol \(j\ge0\) has length \(rj+q+r\). Its mask consists of ones followed by a single zero. Its expansion has exactly \(q\) zeros at arbitrary positions in the first \(rj+q\) bits, followed by \(r\) more zeros. It has \(\binom{rj+q}q\) possible expansions, each with \(rj\) ones.

A block has a fixed multiset of symbols. First read the concatenated masks of an ordering of that multiset. Later read a concatenation of expansions of the same list. Both strings have the same fixed length \(N\). The expansion has fixed numbers \(P,Q\) of ones and zeros. Other blocks may intervene in reading order. Give this block its own interval in slope order, with increasing slopes in the order
\[
        \text{expansion}~1,\ \text{mask}~1,\ \ldots,\
        \text{expansion}~N,\ \text{mask}~N .
\]

<!-- statement: Lemma 2 -->
Give an edge weight \(r\) if its first difference is in the mask of this block, weight 1 if it is in the expansion, and weight 0 otherwise. In any cup and any cap taken together the total weight is at most \(N\).
<!-- end -->

*Proof.* At a first difference of two masks, the first unequal symbols have indices \(j<k\), up to exchange. The discrepancy occurs at the end of the shorter symbol. The shorter mask has a zero there. At that position the shorter expansion has accumulated \(rj\) ones within the symbol. The longer expansion has accumulated at least \(rj+r\) ones, since \(rj+q+r\le rk+q\) and its initial part has only \(q\) zeros. The completed symbols contribute equally to both counts. The numbers of zeros differ in the opposite direction by the same amount. At this position the longer symbol has mask bit 1 and the larger count of ones. Thus a change from 0 to 1 raises the count of ones by at least \(r\), and a change from 1 to 0 raises the count of zeros by at least \(r\).

Sweep the positions of this block in slope order. Its edges are consecutive along the traversal. At a position supporting an edge, move to the next vertex. For a cup, count the ones in the already swept expansion prefix of the current vertex. Sweeping an expansion position can only increase the count. If an edge uses it, the two previous expansion prefixes agree and the new bit is 1, so the count increases by one. Sweeping a mask position leaves the prefix length unchanged, and an edge there increases the count by at least \(r\), as just shown. The count goes from 0 to \(P\). For a reversed cap use zeros and the bound \(Q\). Adding proves the lemma. \(\square\)

Figure 1 shows two lists for \(r=2\).

FIGURE1

## 4. Capacities and reading order

One unit consists of four blocks, one for each \(r\). The vector below is indexed from 0.
\[
      m=(326,284,174,99,54,28,15,7,4,2,1,1).
\]
Use \(t_r m_j\) copies of the symbol \(j\) in block \(r\). Set
\[
 M=\sum_jm_j=995,\quad D=\sum_j(j+3/2)m_j=5975/2,\quad
 A=2387,\quad T=2^{18},\quad K=AT .
\]

| \(r\) | \(q\) | \(t_r\) | \(b_r\) |
|---:|---:|---:|---:|
| 2 | 1 | 206389 | 1516 |
| 4 | 2 | 43673 | 3582 |
| 8 | 4 | 9794 | 7987 |
| 16 | 8 | 2288 | 17099 |

The expansion length is \(N_r=rDt_r\). The parameters satisfy
\[
 \begin{aligned}
 &\sum_r t_r=T,\qquad rb_rt_r\ge K,\\
 &\left(\frac{M^M}{\prod_j m_j^{m_j}}\right)^2\ge 2^{4775},
 \qquad \prod_j\binom{rj+r/2}{r/2}^{m_j}\ge 2^{b_r}.
 \end{aligned}           \tag{2}
\]
These are integer inequalities, checked in Section 10.

For \(t=t_r\), the number of ordered lists is at least
\[
  \binom{Mt}{m_0t,\ldots,m_{11}t}
     \ge (Mt+1)^{-12}\left(\frac{M^M}{\prod_jm_j^{m_j}}\right)^t
     \ge 2^{At}.
\]
Indeed, in the multinomial law with \(Mt\) trials and probabilities \(m_j/M\), the integral mean vector is a mode. Moving one unit from \(i\) above its mean to \(j\) below its mean multiplies the probability by \(n_i m_j/((n_j+1)m_i)>1\), where \(n_i,n_j\) are the current counts. There are at most \((Mt+1)^{12}\) count vectors. Finally \(Mt+1\le 2^{28}\) and \(t/2\ge12\cdot28\).

Each list has at least \(2^{b_r t_r}\ge2^{K/r}\) expansions. Encode \(At_r\) arbitrary message bits by distinct lists in block \(r\), then \(K/r\) further bits by distinct expansions for the chosen list. The four masks together encode \(K\) bits. Their zeros specify each list uniquely. Given all earlier decisions, each next message is free to take every bit pattern of the specified length. The resulting physical word recovers all messages.

## 5. Counting the chains

At a decision with \(h\) message bits still free, including the decision itself, a fixed current word has at most \(2^h\) possible next words whose first difference occurs at this decision. Call \(h\) the cost of the edge. The direction of traversal does not affect the bound.

A stage with \(2KR\) message bits remaining uses \(R\) units, labelled \(0,\ldots,R-1\). First read the masks of all the units in order. Next, for each \(r=2,4,8,16\) in this order, read the expansions for \(r\) in unit order. At unit \(i\) the costs for mask and expansion edges are respectively
\[
                  H_i=(2R-i)K,\qquad W_{r,i}=H_i/r .
\]
This follows because the round of weight \(r\) starts with \(2KR/r\) free bits and spends \(K/r\) per unit. The stage leaves \(KR/16\) bits, one thirty-second of its starting amount.

By Lemma 2, the combined cost of a cup and a cap in unit \(i\) is at most \(\sum_r W_{r,i}N_r=H_iDT\). Summing over units gives the stage bound
\[
          DTK\frac{3R^2+R}{2}=
          \frac{3D}{8A}(2KR)^2+\frac{DTK}{2}R.                \tag{3}
\]
Fix a positive integer \(s\) and take \(L=2K\,32^s u\), with \(u\) a positive integer. Use \(s\) successive stages with \(R=32^{s-j}u\) at stage \(j=0,\ldots,s-1\). Write the remaining \(L/32^s\) bits directly, one physical bit per message bit. The slope intervals of all blocks and individual remaining bits are disjoint, in any fixed order. This gives \(2^L\) points.

There are \(O(L)\) physical positions. Specify each chain by its first point, the subset of first-difference positions used and the choices of successive points. The subset fixes the order of the edges. The starting points and subsets for both chains take \(O(L)\) bits. For each realized pair of patterns, the number of choices of successive vertices is at most the product of the bounds \(2^h\) for the corresponding edges. The final direct bits cost at most \(2(L/32^s)^2\) in total, since each is used at most once in each chain. Consequently
\[
 \log f(2^L)\le\frac{3D}{8A}L^2\sum_{j=0}^{s-1}1024^{-j}
                        +2L^2\,1024^{-s}+O(L).
\]
For arbitrary \(n\), round \(\log n\) up to a multiple of \(2K\,32^s\) and restrict the construction to \(n\) points. This cannot increase its count of convex subsets. For fixed \(s\) the ratio of the rounded to the original logarithm tends to 1. Sending \(n\) to infinity and then \(s\) to infinity gives
\[
  \limsup_n\frac{\log f(n)}{(\log n)^2}
     \le\frac{3D}{8A}\cdot\frac{1024}{1023}
      =\frac{382400}{813967}.
\]
This proves the upper bound in Theorem 1.

## 6. The lower bound of three eighths

We first count all monotone paths between two barriers on a rectangle of cells. We will associate several such rectangles with each set of points. The key is to separate the entire families of paths between the barriers, even when the barriers come from very few paths.

### 6.1. Counting projected corridors

On the cells \(1\le i\le A,\ 1\le j\le B\), use the order \(i\) increasing and \(j\) decreasing. An ideal is a lower set. A *corridor* \(\mathcal R=[I,J]\) consists of all ideals between \(I\) and \(J\). In column \(i\) the free cells of \(J\setminus I\) form an interval \(l_i<j\le u_i\) with both endpoints nondecreasing. For a residue pair \(\theta\) modulo positive integers \(s,t\), let \(N_{\mathcal R}(s,t;\theta)\) count the distinct restrictions of the ideals in the corridor to cells in that pair of residue classes. Put
\[
  W_{\mathcal R}(s,t)=\sum_{\theta}\log N_{\mathcal R}(s,t;\theta),
       \qquad W_{\mathcal R}(s)=W_{\mathcal R}(s,s).
\]

<!-- statement: Lemma 3 -->
\(W_{\mathcal R}(s,t)\) is concave and nondecreasing in each argument separately, and \(W_{\mathcal R}(s)\le s(A+B)\).
<!-- end -->

*Proof.* After selecting rows and renumbering them, the new endpoints count selected rows up to each old endpoint and remain nondecreasing. A restriction to selected columns is given by nondecreasing heights \(l_i\le z_i\le u_i\) there. Every choice extends, by downward closure and adjoining \(I\). It encodes a word with one horizontal letter per selected column and one vertical letter per selected row, the heights counting vertical letters before each horizontal one. Thus with \(a,b\) selected columns and rows there are at most \(2^{a+b}\) possibilities. Summing \(a+b\) over all phases gives \(s(A+B)\).

Consider two lists of the same length, each with a lower and upper limit on its heights in each position. Replacing the two lower limits by their minimum and maximum, and likewise for the upper limits, cannot decrease the product of the counts. To see this, fix the unordered pair of heights \(a_i\le b_i\) in each position. Both sequences must be nondecreasing. Where \(a_i<b_i\) there is a choice of which list gets the smaller entry. The choices must agree across adjacent positions if \(b_i>a_{i+1}\). These are the only order constraints. In each resulting component, if a choice was possible before, giving all smaller entries to the list of smaller limits works afterwards. If both choices were possible, both entries were admitted by both intervals throughout the component and the two choices remain possible. Equal entries still work. Multiply over components and sum over unordered pairs.

It follows that interlacing two column lists, distributing their sorted union with multiplicities alternately, cannot decrease the product. Write \(d(x)\) for the difference of the counts of indices up to \(x\) in the two lists. Pad the lists on the right to equal lengths with dummy columns fixed at full height. Sorting the column indices in corresponding positions applies the preceding operation to the height limits, so we may replace \(d(x)\) by \(\left|d(x)\right|\). Instead prepend one dummy column fixed at height zero to the second list before padding, give the larger indices to the first list, and remove all dummy columns. This replaces \(d(x)\) by \(1-\left|d(x)-1\right|\). Starting with absolute value, alternating these operations takes all differences into \(\{0,1\}\), as desired.

For several lists the cyclic distribution maximizes the product. Interlace any pair out of order, giving priority to the earlier list. With \(n_i(x)\) the prefix counts, the pair \((\sum_{i,x} n_i(x)^2,\sum_{i,x} i n_i(x))\) decreases lexicographically at each effective change. At termination all prefixes are balanced, with any excess going to earlier lists. Now take the \(s-1\) column classes of step \(s-1\) and the \(s+1\) classes of step \(s+1\), for \(s\ge2\). Each column occurs twice. Cyclic distribution gives two copies of each class of step \(s\). Taking logarithms and summing over row classes proves concavity. Exchanging the axes gives the other assertion. Eventual constancy implies monotonicity. \(\square\)

### 6.2. A splitting property of the selected points

We specify the input from [4]. Consider all sets of \(n\) points in general position with distinct abscissae, a condition any set satisfies after a rotation. Write \(D_0\) for the minimum over these sets of the log product of cap and cup counts, each including singleton chains. We have \(D_0=\log f(n)+o(L^2)\) by [4, Section 2]. The comparison of the minimum number of convex sets with the minimum product of chain counts is due to Davis and OpenAI Codex [3, Theorem 1] and to Howe, Huffman, Kohlmeyer and Kruer [4, Section 2]. Both adapt an argument of Hu, Shao and Shen [8]. It suffices to treat \(D_0\le4L^2\).

Fix a sufficiently small \(\delta>0\). By the band lemma and the verification of the restriction hypotheses in [4, Sections 3 and 6], for a sufficiently large fixed band parameter we have a subset \(S_0\) of a configuration attaining \(D_0\) with \((1-2\delta)L\le\log\left|S_0\right|\le L\). Each pair has a band \(r\) and a cost \(d_{ij}=d_{ji}\ge\delta L\). For each band the sum of costs of the successive edges of that band in any cap is at most \(a_r\), and in any cup at most \(c_r\). We have \(a_r+c_r\le b_0 L\) for a fixed \(b_0\), \(D=\sum_r(a_r+c_r)\le D_0+\delta L^2+4L(\delta L+4)\), and a set with all its pairs in one band has size at most a fixed \(H_0\).

Choose \(M\) sufficiently large and then \(L\) sufficiently large. Use the realized tree of [4, (6.11)–(6.14)], before their final counting argument, with selection probability \(M/L\) and error \(\delta\). The good leaves \(P\) have distinct labels in \(S_0\), and their pairs belong to the selected bands \(\mathcal S\). We have
\[
     \begin{aligned}
     &D'=\sum_{r\in\mathcal S}(a_r+c_r)\le (M/L)D+\delta ML,\\
     &(1-6\delta)M-1\le\log\left|P\right|\le(1+4\delta)M.
     \end{aligned}           \tag{4}
\]

<!-- statement: Lemma 4 -->
For \(h>0\), any \(S\subseteq P\) with \(\log\left|S\right|>(M/L)h+18\delta M\) admits a split into two nonempty parts with all cross pairs in one band and of cost at least \(h\).
<!-- end -->

*Proof.* At a branching node, the children come from different cells in a chain of one band. Every pair of labels from distinct children reverses in that band. Let \(\nu\) denote the tree law before conditioning on good leaves. At the root, (6.11) of [4] gives \(\left|-\log\nu(i)-(M/L)\log\left|S_0\right|\right|\le4\delta M\) for all good leaves. Their total mass is at least \(1/2\), giving the size bounds in (4). The budget bound is (6.12) of [4].

Take the first node \(v\) where \(S\) splits. If some cross pair \(i<j\) had cost below \(h\), the exclusion of bad pairs in (6.13) of [4] would give remaining reference information \(F_i\le h+6\delta L\). By (6.11) the remaining charges sum to \(\log(\nu(v)/\nu(i))\le(M/L)h+10\delta M\). By the root bound any two good leaves differ in log mass by at most \(8\delta M\). Thus every leaf of \(S\) has conditional mass at least \(2^{-(M/L)h-18\delta M}\) in \(v\), a contradiction. Separate one occupied child from the others. \(\square\)

### 6.3. Simultaneous tests

Fix an integer \(m\ge1\) before choosing \(M\), and put \(\Delta=3L/(4m)\). Use one board per selected band, with dimensions \(A_r=\lfloor a_r/\Delta\rfloor,\ B_r=\lfloor c_r/\Delta\rfloor\), both bounded independently of \(M,L\). Reflect the vertical coordinate so ideals are now decreasing in both coordinates. Reflection just permutes the vertical residue classes.

Fix a band \(r\). For \(p\in P\), let \(x_p(t)\) be the largest total cost of edges in this band over caps in \(S_0\) ending at \(p\) with last slope at least \(t\), divided by \(\Delta\) and rounded down. Use \(y_p(t)\) for the analogous maximum over cups with last slope at most \(t\). Singletons are allowed with cost zero. Then \(x_p\) is nonincreasing and \(y_p\) nondecreasing. These functions play the role of the monotone paths in [4, Sections 2 and 3]. The ideal \(I_p^r\) contains \((i,j)\) exactly when \(i\le x_p(t),\ j\le y_p(t)\) at some \(t\). At every \(t\) all cells with \(i>x_p(t),\ j>y_p(t)\) are excluded. At the slope \(t\) of a pair \(p<q\) in this band with \(d_{pq}\ge s\Delta\), extending both optimal chains shows
\[
                 x_q(t)\ge x_p(t)+s,\qquad y_q(t)\ge y_p(t)+s.    \tag{5}
\]
The absence of collinear triples ensures strict slope comparisons.

The side of the vertical through \(p\) and the two integers at the slope from \(p\) to any other point are determined by a bounded list of strict half-plane tests. For each integer threshold of either monotone function we need only a line through \(p\), using both strict sides to handle equality. Call these the tests of \(p\).

Consider disjoint nonempty groups \(E,F\) with cross pairs as in (5), such that each point's tests are constant on the opposite group. By the vertical tests we may assume all of \(E\) precedes all of \(F\). Let \(a,b\) be the separate maxima over \(E\) of the two contact integers, which are fixed at each point. Every ideal from \(E\) excludes \((a+1,b+1)\). Applying (5) to the two maximizers shows that every ideal from \(F\) contains \((a+s,b+s)\), since the two integers are also fixed at each point of \(F\). Thus there is a separating square of \(s\) by \(s\) cells.

<!-- statement: Lemma 5 -->
At a split \(U,V\) from Lemma 4 with \(h=s\Delta\), there is a list of \(O(M)\) strict half-plane tests with the following property. Any nonempty subsets of \(U,V\) that are each constant in their answers to the list have a separating square. Their answer vectors may be different.
<!-- end -->

*Proof.* Bound the number of possible ideals in this band by a constant \(K\). On each side form all \(K\)-tuples, allowing repetitions. The label of a tuple is its ordered list of ideals. Fix a pair of labels. If there are two tuples with those labels whose points have constant tests on the opposite tuple, the resulting square works for all tuples with these labels.

Otherwise each pair of tuples with the specified labels has at least one direction in which a point of one tuple distinguishes two points of the opposite tuple. Say that the former cuts the latter. While both families remain nonempty, double counting gives a tuple on one side cutting at least half the remaining opposite family. Add the tests of its entries to the list and remove the cut tuples. The product of the two family sizes halves at each step, so at most \(2K\log\left|P\right|+1\) steps suffice. Every removed tuple is nonconstant on the final tests.

Combine the lists for the bounded number of label pairs. By (4) the total length is \(O(M)\). In each proposed subset choose a tuple representing all the ideals present, padding by repetitions. Both survive, so their labels have mutually constant representatives. The square for those representatives works for the subsets. \(\square\)

### 6.4. Summing over scales

For a nonempty \(S\subseteq P\) and each selected band take the corridor between the intersection and union of the ideals for \(S\). Write \(W_s(S)\) for the sum over bands of its \(W_{\mathcal R}(s)\), with \(W_0(S)=0\). Equivalently, for a common phase take the log size of the Cartesian product of the sets of possible restrictions in all bands, then sum over phases. By Lemma 3, \(W_s(S)\) is nondecreasing in \(s\) and \(W_m(P)\le mD'/\Delta\).

At scale \(s\) split \(S\) recursively by Lemma 4 as long as its log size exceeds \(h_s=18\delta M+(M/L)s\Delta\). Accumulate the lists of Lemma 5 along each route. Every band used for splitting has \(A_r\ge s\) by (5), so there are at most \(D'/\Delta=O(M)\) such bands. If a band occurs \(t\) times on one route, take one point from each of the \(t\) unused siblings and one from the last node. All their pairs are in this band, so \(t+1\le H_0\). The number of tests on any route is therefore \(O(M^2)\).

In each terminal \(T\) keep a largest class \(T'\) of points with identical answers on the route. On a finite point set \(k\) strict half-plane tests give at most \((k+1)^2\) patterns, by perturbing the lines off the points and counting regions. Thus \(\log\left|T\right|-e\le\log\left|T'\right|\le h_s\) with \(e=O(\log(2+M))\) uniform over scales. Two distinct terminals first separated at a split covered by Lemma 5. Their retained classes have a separating square in that band. Every phase hits the square, so the products of restrictions for the retained corridors are disjoint in each phase and lie in the product for \(S\).

Take \(p_T=\left|T\right|/\left|S\right|\) before keeping the classes. If the retained product sizes in one phase are \(N_T\), concavity gives \(\log\sum N_T\ge\sum p_T\log(N_T/p_T)\). Summing over the \(s^2\) phases and using monotonicity gives
\[
 \begin{aligned}
 W_s(S)-s^2\log\left|S\right|
   &\ge\sum_Tp_T\left(W_s(T')-s^2\log\left|T\right|\right)\\
   &\ge\sum_Tp_T\left(W_{s-1}(T')-(s-1)^2\log\left|T'\right|\right)\\
   &\qquad -(2s-1)h_s-s^2 e .
 \end{aligned}
\]
Induction starting at \(s=0\) now gives
\[
        mD'/\Delta\ge m^2\log\left|P\right|-
              \sum_{s=1}^m(2s-1)h_s-e\sum_{s=1}^m s^2 .          \tag{6}
\]
Since \(\sum_{s=1}^m (2s-1)s=2m^3/3+m^2/2-m/6\), equations (4) and (6) imply
\[
 \frac{D_0}{L^2}+10\delta\ge \frac{D'}{ML}\ge
 \frac34(1-24\delta-1/M)
 -\frac9{16}\left(\frac23+\frac1{2m}-\frac1{6m^2}\right)-O_m(e/M).
\]
First let \(L\) tend to infinity, then \(M\), then \(m\), and finally let \(\delta\) decrease to zero. This yields \(3/4-(9/16)(2/3)=3/8\), proving the lower bound in (1). \(\square\)

## 7. An upper bound below four ninths

We now replace counting ones and zeros by measuring displacement on a monotone path. The path has several successive descriptions, each specifying finer details of its shape. We read coarse descriptions of many paths before returning to refine any of them.

### 7.1. A rule for scheduling decisions

A block consists of a finite family of functions \(X:[0,D]\to[0,P]\) with \(X(0)=0\), \(X(D)=P\) and both \(X(t)\) and \(t-X(t)\) nondecreasing. Each function is selected by a sequence of binary decisions. A node has margin \(w>0\) if at some time \(t\), fixed for that node, every function in branch 1 exceeds every function in branch 0 by at least \(w\). A read groups consecutive decisions of one margin. Between reads we may process other blocks.

Give each node one physical bit, set to zero when unvisited. Arrange the bits according to the order of reads, placing ancestors before descendants. The first difference of two words then occurs at a node visited by both. As in Section 2, the slopes are ordered independently of the physical bits. Give each block a separate slope interval, ordering its nodes by increasing \(t\) and breaking ties arbitrarily. In a cup, sweep this interval and follow \(X(t)\) on the current vertex, switching vertices at each edge. At the switches this quantity increases by at least the corresponding margins. In a reversed cap use \(t-X(t)\). Their two total increases are \(P\) and \(D-P\), so the sum of margins for both chains is at most \(D\).

Say a block has achievable rates \(H_j\) with margins \(m_0=r\ge m_1\ge\cdots>0\) and duration \(D\) if finite blocks with duration \(KD'\) and \(KH'_j\) message bits in read \(j\) can be taken with \(D'\to D\), \(H'_j\to H_j\) from below for the rates. The scale \(K\) does not change the margins. Each history of completed reads admits exactly \(2^{KH'_j}\) options for the next one.

A schedule is a finite list of entries, each giving such a block, an interval \(I=[l,u)\subset[0,1]\) and a density \(\rho\). Write \(d_j=r/m_j\) within each entry. Define
\[
  \Lambda(x)=\sum_{\text{entries}}\rho\sum_j H_jd_j\mathbf{1}_{I/d_j}(x),
       \qquad F(x)=\int_0^x\Lambda(t)\,dt .
\]
Suppose \(F(x)\le x\) for \(0\le x\le1\). List all the interval endpoints in this formula and 0, 1 as \(x_0<\cdots<x_q\). Define \(b(x)=\min_{y\in[x,1]}(y-F(y))\). This nondecreasing function is piecewise linear, the minimum on \([x_i,x_{i+1}]\) of \(x-F(x)\) and \(b(x_{i+1})\). Include any additional breakpoints in the partition. Then \(F+b\le x\), with equality at 0 and 1. We claim
\[
 \limsup_n\frac{\log f(n)}{(\log n)^2}
 \le B_{\text{cost}}=\sum_{\text{entries}}\rho\frac Dr \int_I x\,dx
                       +\int_0^1 x b'(x)\,dx .                    \tag{7}
\]

Fix the approximations and take a large integer \(N\). Place block copies at points \(x\) of an arithmetic progression in \(I\) with density \(N\rho/K\) and schedule read \(j\) at \(x/d_j\). Process all reads in decreasing order of these parameters, respecting the within-block order at ties. The message density divided by \(N\) is \(\Lambda'\), the formula for \(\Lambda\) with the approximating rates. On each constant piece fill in the missing density \(b'+\Lambda-\Lambda'\) by independent blocks with a single read of margin 1. Take even-length words of length \(m\) and weight \(m/2\), using prefix counts of ones for \(X\) with linear interpolation. They give \(\lfloor\log\binom m{m/2}\rfloor\) bits at a duration per bit tending to 1.

Each progression has bounded discrepancy in every interval. Thus \(N+O(1)\) bits are encoded and at most \(N(F(t)+b(t))+O(1)\le Nt+O(1)\) are free at a read with parameter \(t\), including all ties. For a copy at \(x\), every edge costs at most \(Nx/r+O(1)\) per unit margin, by the counting argument of Section 5. Multiplying by \(KD'\) bounds the combined cost for both chains. There are \(O(N)\) physical positions for fixed approximations. The normalized costs are Riemann sums. As before we take \(N=\lceil\log n\rceil+O(1)\) large enough to have at least \(n\) points. First let \(n\to\infty\), then \(m\to\infty\) and finally take the approximations to their limits. The extra filler from \(\Lambda-\Lambda'\) vanishes. This proves (7).

### 7.2. A strip with integral states

Fix integers \(B,S\ge1\) and a rational \(r>1\) with \(rS\) integral. Use \(N\) steps of duration \(D\) and \(m\ge2\) possible increments \(0\le v_0<\cdots<v_{m-1}\le D\) in the reference path, where \(SD,Sv_a\) are integers and \(v_{a+1}-v_a\ge B+r\). The reference path starts at zero and rises by \(v_{A_i}\) on step \(i\). At the boundaries let \(X\) exceed the reference by \(Z_i\in\{0,\ldots,B\}\), including \(Z_0\) at the start. Require \(0\le j_i:=S(v_{A_i}+Z_i-Z_{i-1})\le SD\).

First read the symbols \(A_1,\ldots,A_N\). At the end of the first differing step the two reference heights differ by at least \(B+r\), so the heights differ by at least \(r\). For identical symbols, compare the state values in order. At the first differing boundary they have gap at least 1. Binary threshold tests suffice for both reads. Always label the higher branch 1.

Complete each step by an independent monotone walk in a rectangle of sides \(j_i,SD-j_i\) in units \(1/S\). Time is the sum of the coordinates. Interchanging axes reverses answer order. Prepend and append segments of duration \(B\) raising the height by \(Z_0\) and \(B-Z_N\) respectively, with slopes 1 and then 0. The total duration is \(ND+2B\) and final height \(\sum_i v_{A_i}+B\). The type construction below fixes this sum over entire messages.

Write \(E(a,b,h)\) for the vector of expected conditional entropies of the decisions in a rectangle, grouped by margins \(k/S\) with \(S\ge k\ge1\). Denote the unit vectors by \(e_k\). Sort \(a\le b\), replace the permitted maximum \(h\) by \(\min(h,a)\), and return zero if \(a=0\). Otherwise choose \(1\le k\le h\). One possible rule is to interleave \(\lfloor a/k\rfloor\) steps along one axis and \(\lfloor b/k\rfloor\) along the other uniformly, using steps of length \(k\) and completing the remainders in a fixed order. The first differing step gives margin \(k/S\). Its read contributes \(\log\binom{\alpha+\beta}\alpha\,e_k\) for these step counts \(\alpha,\beta\).

A second rule chooses between \((u,v)\) and \((u+k,v-k)\) at a common time, with rational probabilities \(p,1-p\), where \(0\le u\le a-k,\ k\le v\le b\). Each branch independently fills in the walks before and after the chosen point. The two smaller rectangles have permitted maximum \(k\). With \(h_2\) binary entropy this gives
\[
 \begin{aligned}
 E(a,b,h)={}&h_2(p)e_k +p[E(u,v,k)+E(a-u,b-v,k)]\\
              &+(1-p)[E(u+k,v-k,k)+E(a-u-k,b-v+k,k)] .
 \end{aligned}                                                    \tag{8}
\]
We also use a binary tree of comparisons at one fixed time \(t/S\), \(0<t<a+b\). Each leaf fixes a point \((u,t-u)\) in the rectangle in grid units. At any node of margin \(k/S\) the least \(u\) on the right must exceed the greatest \(u\) on the left by at least \(k\). The caps cannot increase down the tree. Each leaf splits the walk into independent walks before and after the chosen point, with caps respecting those of the ancestors. The leaf contributes the sum of their vectors. Each internal node has a rational branch probability \(p\) and contributes the probability-weighted average of the two child vectors plus \(h_2(p)e_k\). This extends (8).

Every decision keeps the required separation for all later completions. We may therefore process all decisions by decreasing margin, ancestors first at ties. Use \(h=S\) initially.

### 7.3. Rates and the finite certificate

Take a stationary Markov chain whose state \(U_i\) is the last symbol and \(Z_i\). From \(U_{i-1}\) choose \((A_i,Z_i)\) by a rational probability row \(p_{U_{i-1}}\) supported on the allowed steps. Let \(\pi\) be a rational stationary law and fix an integer \(\ell\ge1\). Put
\[
\begin{aligned}
 J&=\sum_u\pi(u)H(p_u), \qquad
 \mu_j=\Pr(j_1=j),\\
 a_-&=H(A_{\ell+1}\mid A_1,\ldots,A_\ell,U_0),\\
 a_+&=H(A_{\ell+1}\mid A_1,\ldots,A_\ell).
\end{aligned}
\]
The following rates, first at margin \(r\) and then at margins \(k/S\) for \(k=S,\ldots,1\), are achievable from below for duration \(D\).
\[
        a_-,\qquad (J-a_+)e_S+
                     \sum_{j=0}^{SD}\mu_j E(j,SD-j,S).           \tag{9}
\]
For \(i>\ell\), the conditional entropy of \(A_i\) given all earlier symbols is at most \(a_+\) by retaining only the last \(\ell\). It is at least \(a_-\) by additionally giving \(U_{i-\ell-1}\) along with the entire past of symbols. That state separates the older past from the next \(\ell+1\) steps. Thus the symbol entropy is between \((N-\ell)a_-\) and \(Na_++\ell\log m\). The joint entropy of symbols and states is at least \(NJ\) by conditioning on the initial state. The conditional entropy left for \(Z_0,\ldots,Z_N\) is at least \(N(J-a_+)-\ell\log m\). The remaining terms of (9) follow by independence conditional on symbols and states, stationarity and the chain rule in (8).

For fixed \(N\), concatenate \(T\) records in the exact proportions of the joint distribution of the reads. This is possible for arbitrarily large multiples of a common denominator. Every prefix of complete reads has the same number of available choices for the next read, namely \(\prod_v n_v!/\prod_{v,b} n_{v,b}!\) where \(v\) ranges over histories and \(b\) over their next outcomes. Each choice can be completed using the finer counts in turn. Log counts per record tend to the respective conditional entropies by Stirling's formula. Retain powers of two of the options, reducing rates as desired. Within a read, go through the records in order and through the decisions of each record with ancestors first, omitting every node with a single surviving branch. The separation inequalities pass to any subfamily, so the remaining nodes keep their times and margins. The type fixes the total number of occurrences of each symbol. At any test in a later record its starting height is fixed by earlier symbols, and the time is fixed by the record index. Taking \(T\) and then \(N\) to infinity gives (9) at scale \(TN\).

The data file `certificates/upper_bound.json` specifies 433 schedule entries on intervals \([i/240,(i+1)/240)\), with \(1\le B\le 8,\ 2\le m\le 6\). Each entry gives \(r,S\), the reference increments, which may be omitted by a stated convention, states and probability rows, a list of rectangle rules, declared rates and a density. All numbers are specified by integers, in the format described in `certificates/README.md`. There are 109 distinct blocks with 14186 rectangle rules in all, or 54956 counted once per entry. The rules use (8), its tree extension or the uniform rule. The two checkers verify (9) for the declared rates, check \(F(x)\le x\) at all 2775 interval endpoints including 0 and 1, and give
\[
                    B_{\text{cost}}\le 4438584028/10^{10}.          \tag{10}
\]
The first checker solves the stationary equations by elimination, evaluates suffix probabilities backwards and bounds logs by repeated squaring. It integrates (7) by parts using \(x-F-b\). The second uses integer minors, forward propagation of masses, and logarithms bounded by a positive series. It independently verifies stationarity and evaluates (7) directly. These checks require no optimization software.


## 8. Changing the grid gives a strict lower bound of 0.390625

An increase in the size of the separating square lets us increase the grid spacing or move each upper boundary outwards. We will randomize between these two operations. Write \(C=\liminf_n L^{-2}\log f(n)\).

### 8.1. Expansion on the full board

Reflect the second coordinate of Section 6.1 to give the product order. A word with \(A\) ones and \(B\) zeros describes an ideal on \([A]\times[B]\). Cell \((i,j)\) is included when the \(i\)-th one precedes the \((B+1-j)\)-th zero, equivalently when the prefix of length \(i+B-j\) contains at least \(i\) ones. Inclusion is the order on paths of prefix sums. Restriction retains the letters of the specified ranks. The restrictions of a corridor form the corridor between the restricted endpoints by the extension property in Section 6.1.

Concatenate the lower boundaries of all boards in a fixed order and do the same for the upper boundaries. They coincide at each junction, so the resulting corridor is exactly the product. Each partial board is translated inside the full board. Translation just permutes residues and \(W_s\) for the concatenation is the sum of the \(W_s\)'s of the parts.

We use a sorting observation. Take two path-counting problems with increments zero or one and allowed height intervals at each time, including the endpoints. Replace the lower bounds by their pointwise minimum and maximum, and do the same for the upper bounds. The product of counts cannot decrease. In fact, fix the unordered pair of heights at each time. If realizable, the smaller heights and larger heights form two admissible paths for the sorted problems. On every maximal interval of unequal heights the identity of the higher path must be constant, since paths cannot cross without meeting. Choices on different intervals are independent. If both assignments were allowed, both heights belonged to both intervals at every time there, so both assignments remain allowed. Sum over the unordered pairs.

Let \(X\) denote ones and \(Y\) zeros. Moving the ceiling \(U\) out by \(b=(b_X,b_Y)\ge0\) includes all cells with \(i\le b_X\) or \(j\le b_Y\), and all cells with \((i-b_X,j-b_Y)\in U\). Moving the floor out by \(b\) keeps cells whose translate by \(b\) is in the old floor ideal. In the two axes \(a=X,Y\) write \(D_a^+,D_a^-\) for the gain in log count from expanding the ceiling or floor, respectively, by one unit in axis \(a\). Put \(D_a=(D_a^+ + D_a^-)/2\) and \(D=D_X+D_Y\). At interior times the new ceilings are, by the cell criterion,
\[
            U_X(t)=\min(A,U(t-1)+1),\qquad U_Y(t)=\min(t,U(t+1)).
\]
Write \(L(t)\) for the floor, in this subsection only. The new floors are \(L_X(t)=\max(0,L(t+1)-1)\) and \(L_Y(t)=\max(L(t-1),t-B)\). Complementation interchanges the axes and signs. Reversal interchanges the signs. Both preserve \(D\).

Use grid spacings \(s_X,s_Y\). Average over phases \(\theta\) by using angle brackets, and write \(H_\theta\) for the log count on the restricted corridor \(\mathcal R_\theta\). Increasing the ceiling by one in axis \(a\) before restriction gives, for \(N=A+B\),
\[
 \langle H_\theta^{\mathrm{new}}\rangle-\langle H_\theta\rangle
   \ge\frac1{s_a}\langle D_a(\mathcal R_\theta)\rangle
                     -O_{s_X,s_Y}(\log(N+2)).                 \tag{11}
\]
Indeed, let \(Q(i,j)\) be the average after expanding the floor by \(i\) and the ceiling by \(j\) in that axis. Sorting in each phase gives
\[
           Q(i+1,j+1)+Q(i,j)\le Q(i+1,j)+Q(i,j+1).
\]
Also \(Q(i+1,j)=Q(i,j+1)+O(\log(N+2))\). In the first problem remove the last column in the given axis, in the second the first column. The bounds agree after translation, up to permuting phases. Each removed letter of fixed rank costs at most \(\log(N+1)\) per phase. This comparison uses only the ends of the full board. An empty axis gives (11) trivially.

Thus successive increments in \(j\) are nonincreasing up to the same order of error. The first dominates the mean of the first \(s_a\) increments up to the error in (11). The sum of those increments is the mean of \(D_a^+\), since translation by \(s_a\) becomes translation by one after restriction. Expansion at the floor gives the mean of \(D_a^-\), the same up to the translation error. This proves (11). Successive expansions add their vectors, by the cell criterion. Thus (11) and, below, (14) apply to corridors that have already been expanded.

### 8.2. Expansion from a window

Take a uniform word in a corridor \(\mathcal R\). For any window of \(h\) letters, condition on the exterior. We obtain a uniform word in a corridor \(V\) with fixed endpoints, normalized to start at zero. Let \(N_{i,a}^+\) denote the count after replacing the first \(i\) interior upper bounds by those of \(U_a\), with \(0\le i<h\). Define \(N_{i,a}^-\) by expanding at the floor. For each \(1\le i<h\),
\[
  D(\mathcal R)\ge\sum_{\text{windows}}\mathbb E g_i(V),
  \qquad g_i(V)=\frac12\sum_{a=X,Y}\sum_\pm
                          \log\frac{N_{i,a}^\pm}{N_{i-1,a}^\pm}. \tag{12}
\]
The factor is one half since the two axes are added.

To prove the upper expansion inequality, raise the upper bounds one at a time from left to right. The log count is supermodular in the set of raised positions, since sorting two problems gives the problems for the intersection and union. Thus at position \(i\) of each window the gain is bounded below by the gain when the only previously raised positions are those earlier in that window. Distinct windows use distinct global positions for fixed \(i\).

Let \(\Pi\) denote the latter global problem before the chosen position is raised and \(\Pi'\) the one after. Write \(p(e),t(e)\) for the local counts at the two absolute endpoint heights \(e\). The ratio \(t(e)/p(e)\) is increasing in the product order where defined. For \(e\le e'\), sorting the problems \(\Pi'\) at \(e\) and \(\Pi\) at \(e'\) gives \(\Pi\) at \(e\) and \(\Pi'\) at \(e'\). The exterior counts agree for fixed endpoints. Writing \(N(\cdot)\) for global counts gives
\[
 \log\frac{N(\Pi')}{N(\Pi)}\ge\log\mathbb E_\Pi\frac{t(e)}{p(e)}
 \ge\mathbb E_\Pi\log\frac{t(e)}{p(e)}
 \ge\mathbb E_{\mathcal R}\log\frac{t(e)}{p(e)} .
\]
The first comparison allows new endpoints. For the last, couple the original and partially raised uniform paths step by step. At distinct heights they cannot cross. At a common height \(y\) the conditional chance of stepping up in \(\Pi\) is at least the original one. Indeed, sort the continuation problems from \(y\) in \(\Pi\) and from \(y+1\) in the original problem at the next time. The resulting product inequality gives precisely the probability comparison. If either initial continuation count vanishes, the comparison holds directly. Thus shared uniform random numbers preserve the order.

Given original endpoints, the effective ceiling at local time \(j\) is the minimum of the original ceiling, \(e_0+j\) and \(e_h\). The floor is the maximum of the original floor, \(e_0\) and \(e_h-h+j\). These are feasible paths. To obtain \(U_X\) locally, use the clipped ceiling at \(j-1\), add one and impose the endpoint restrictions again. This gives exactly the global change clipped at \(j\). Using the ceiling at \(j+1\) and clipping at \(j\) works for \(U_Y\). Thus the last expectation is the mean of the corresponding log ratio on \(V\). Sum over windows and both axes, and apply the same proof to complemented words to obtain (12).

### 8.3. Deleting separated ranks

A letter is identified by its value and its rank among equal letters. For a uniform word let \(d_i\) be the size of its fiber upon deleting letter \(i\). For letters of one value \(a\), keep the list of the numbers of opposite letters preceding them. The constraints on that list are monotonicity and fixed intervals in each position. Thus the legal reinsertion sites form an interval.

For \(F(t)=t\log t\), \(F(0)=0\), let \(c_j=F(j+1)+F(j-1)-2F(j)\), positive and nonincreasing by convexity and the decrease of \(F''\). For \(w\) in a window corridor \(V\) of length \(h\ge4\), let \(r(w)\) be the number of places its first letter can move to the right across opposite letters while staying in \(V\). Put
\[
  \pi_a(V)=\mathbb E_V\left[
      \mathbf 1_{w_1=a}\sum_{j=1}^{r(w)} c_j+
             c_h\mathbf 1_{w_1=\cdots=w_h\ne a}\right].
\]
The sum of \(\mathbb E\log d_i\) over letters of value \(a\) is at most the sum of \(\mathbb E\pi_a(V)\) over windows, plus \(O_h(1)\). Indeed, in a fiber of size \(d\), exactly \((d-j)_+\) words allow the letter to move \(j\) places right and \(d\log d=\sum_{1\le j<d}(d-j)c_j\) by telescoping. For \(j<h\) the move can be tested in the window starting at the letter, losing only bounded terms at the end of the word. For \(j\ge h\), a run of \(l\) opposite letters just after the letter permits at most \((l-h+1)_+\) such moves. Charge these to the constant windows within the run at cost \(c_h\) each.

Let \(V_a\) comprise words starting with \(a\) and containing at least four copies of \(a\). On this class let \(d(w)\) be the fiber size for deleting the third such copy. Define
\[
     \sigma_a(V)=\frac{\left|V_a\right|}{\left|V\right|}
          \left(\mathbb E_{V_a}\log d+\log\mathbb E_{V_a}(1/d)\right),
\]
taking zero for an empty class. Let \(T_a\) be the sum over windows of the expected \(\pi_a(V)-\sigma_a(V)\), averaged over the two reading directions. Put \(T=T_X+T_Y\), \(\pi=\pi_X+\pi_Y\), \(\sigma=\sigma_X+\sigma_Y\).

For an integer \(p>h+3\), let \(I_l\) be the letters of value \(a\) with ranks \(l\bmod p\). Write \(N_0\) for the word count and \(N_{-I_l}\) for the count after deleting those letters simultaneously. Then
\[
        \sum_{l=0}^{p-1}\log(N_0/N_{-I_l})\le T_a+O_h(1).          \tag{13}
\]
To see this, fix the image of the deletion. Each missing list entry has both its neighbors retained when they exist. All choices within those neighbor bounds and the prescribed intervals are independent. Thus
\[
          N_{-I_l}/N_0=\mathbb E\prod_{i\in I_l} d_i^{-1}.
\]
For each selected rank \(i\ge3\), mark the window of length \(h\) starting at rank \(i-2\) if it fits. The windows are disjoint. Condition on the locations of all these starting ranks, the exterior of the windows and their letter totals. The remaining law is a product of uniform laws on window corridors with first letter fixed to \(a\). Indeed, these data fix the window endpoints and the rank of each starting letter, with all other starting ranks exterior.

Call a marked window valid if it contains at least four copies of \(a\). In it the neighbors of rank \(i\) are present, so \(d_i\) is given by the local fiber. Varying the window interior does not affect the fiber size of any other selected letter, since that letter and its neighbors are exterior and the totals are fixed. Condition also on the interiors of the invalid windows. By convexity of \(-\log\), the deletion cost is at most the mean conditional cost, which now splits over selected ranks. The bound by \(\mathbb E\log d_i\) saves, on every valid window, the parenthesis in \(\sigma_a\). The conditional class there is exactly \(V_a\), and fixing the first letter leaves every reinsertion between the second and fourth copies available subject to the corridor constraints.

On summing over \(l\), every letter of value \(a\) is deleted once. Each window starting in \(a\) with at least four such letters is marked as valid exactly when its third copy is selected. Thus the total saving is the sum of the expected \(\sigma_a(V)\). The preceding estimate by \(\pi_a\) applies. Reversal permutes the residue classes, so averaging proves (13).

Now increase \(s_a\) alone by one, with \(s_a+1>h+3\). Then
\[
 \langle H_\theta^{\mathrm{new}}\rangle_{\mathrm{new}}
       -\langle H_\theta\rangle
   \ge -\frac{\langle T_a(\mathcal R_\theta)\rangle+O_h(1)}{s_a+1}. \tag{14}
\]
At fixed phase in the other axis, take \(s_a+1\) copies of each residue list in axis \(a\), deleting from each copy a different rank class modulo \(s_a+1\). Each board index now occurs \(s_a\) times among \(s_a(s_a+1)\) lists. Cyclic distribution as in Section 6.1 yields \(s_a\) copies of each list of spacing \(s_a+1\) without decreasing the product of counts. Take logs, apply (13), divide by \(s_a(s_a+1)\) and average in the other axis.

### 8.4. Ten families of local inequalities

Suppose \(Z\), conditional on a label \(S\), is uniform on a corridor \(\mathcal R_S\), with word length \(N\) fixed. We use \(\rho\in[0,1]\), \(\tau\ge\rho\), \(\beta,q\ge0\), with no sign constraint on \(\tau-\beta\). The inequalities are
\[
 \begin{split}
   &\rho(H(Z)-\mathbb E T(\mathcal R_S))+(1-\rho)\mathbb E D(\mathcal R_S)\\
   &\qquad\ge \tau H(Z)-\beta H(Z\mid S)-qN-O(1).             \tag{15}
 \end{split}
\]
The \(O(1)\) depends only on the row of data and is uniform in \(N\) and in the law of \(S\).

Here is a finite sufficient condition. For \(w\) uniform on a corridor \(V\) of length \(h=11\), let \(e(V)=(H(w_1)+H(w_h))/2\). Write \(V_L(w), V_R(w)\) for the corridors obtained by fixing and dropping the first or the last letter respectively. Given the first nine consecutive binary differences \(\eta\) in \(w\), assign probability \(p_\eta\) to \(w_h\ne w_{h-1}\). Let \(\ell(w)\) be the negative log probability of the observed last letter.

Choose nonnegative \(b_i\) summing to one and a real function \(f_0\) on ten-letter corridors. For \(V^*\) the corridor of reversed words, require for every corridor \(V\) of length \(h\)
\[
 \begin{split}
 E(V)+E(V^*)&\ge0,\\
 E(V)&=q+(1-\rho)\sum_i b_i g_i(V)+\rho(\sigma(V)-\pi(V))+\beta e(V)\\
     &\quad+\mathbb E_V[f_0(V_L(w))-f_0(V_R(w))-(\tau-\rho)\ell(w)] .
 \end{split}                                                     \tag{16}
\]
Sum over windows, conditioning on \(S\) and on the exterior. The gain terms are bounded by (12). The sum of expected \(e(V)\)'s is at most \(H(Z\mid S)\) by the chain rule in both directions, since for the first letter we have conditioned on the past and part of the future, and conversely for the last. The prediction costs sum in expectation to at least \(H(Z)-(h-1)\) by the entropy bound for sequential prediction. The terms in \(f_0\) telescope up to two endpoints, since neighboring windows give the same conditional corridor on their overlap after fixing the exterior. Reversal preserves \(D\) and both entropies. Averaging the two directions gives the term in \(T\). Add \(\rho H(Z)\) to both sides to obtain (15).

The data in `certificates/lower_bound.json` give \(\tau,\beta,q,\rho,(b_i),(p_\eta),(f_0(V))\) in units of \(10^{-9}\) for each row. The file `certificates/README.md` describes the full format. Probabilities are in lexicographic order of \(\eta\). The function \(f_0\) is invariant under complementation. Index it by the lexicographically smaller endpoint pair among \((a,b)\) and \((\bar b,\bar a)\), in sorted order. Here \(a\) and \(b\) are the words of the lower and upper boundaries, read as binary numbers with \(X\) as 1 and the first letter most significant. The differences \(\eta\) are ordered in the same way. To verify (16), enumerate all ordered lower and upper paths of length eleven with the same final height. Count paths under changed bounds by adding the two incoming counts at each allowed height, starting at height zero. Compute the local costs by listing the original words, testing rightward slides and all reinsertions between the second and fourth copies. Round the gains and entropies down, \(\pi\) up, \(\sigma\) down and the prediction costs up, using the logarithm procedure of Section 7. The 52,234 classes up to reversal and complementation pass all ten tests.

A second checker enumerates all 208,012 corridors. It records for each word the last constraint requiring relaxation in each axis, counts the distinct images in each deletion class to compute the sum of \(1/d\), and bounds logarithms with a positive series. The search used linear programming. Both checks are rational.

### 8.5. Varying the grid spacing and the boundary

Repeat Sections 6.3 and 6.4 with \(\Delta=L/m\) and levels \(m,m-1,\ldots,1\). The boards, (5) and Lemma 5 are defined with this \(\Delta\), and now \(h_s=18\delta M+sM/m\). A group at entry to level \(j<m\) is a class \(T'\) retained after the splits at level \(j+1\). Hence two such groups have a separating square of side at least \(j+1\), and each has log size at most \(h_{j+1}\). Take \(d=614/1000\) and \(m\) a multiple of 1000. Let \(Y_j\) be the label at entry to level \(j\), with probabilities given by the transition weights \(p_T\). Set \(a_j=H(Y_j)/M\), \(C'=D'/(ML)\le C+10\delta+o(1)\) along a subsequence realizing the lower limit. For \(j<m\),
\[
                  a_j\ge1-(j+1)/m-24\delta-o(1).
\]
Indeed, log inverse probabilities telescope up to the loss \(me\) from keeping the uniform classes, and each entering log size is at most \(h_{j+1}\). All \(o(1)\) terms here vanish for fixed \(\delta,m\) and selection parameters by sending \(L\) and then \(M\) to infinity.

Use \(s_a+b_a\le j\) for the spacing and ceiling expansion in each axis. In each phase, groups entering \(j\) have disjoint projected corridors even after increasing each sum by one. Indeed their separating square has side at least \(j+1\) and a rectangle of at least the two new spacings remains at the corner of larger indices. Moreover inclusion in the parent holds under a common expansion and restriction.

In each phase choose \(Y_j\) with its prescribed law and then a uniform restricted word \(Z\) in that group's expanded corridor. Write
\[
 \bar H=\langle H(Z)\rangle,\qquad
 \xi=(s_X+s_Y)/(2m),\qquad \mathcal P_j=\xi\bar H/M .
\]
The word identifies the group, so \(\langle H(Z\mid Y_j)\rangle=\bar H-Ma_j\). As long as \(s_a\ge dm/2\) and \(\left|s_X-s_Y\right|=O(\sqrt m)\), the average length \(A/s_X+B/s_Y\) is at most \(M(C'/\xi+O(m^{-1/2}))\) since \(A+B\le C'Mm\). Hence \(\mathcal P_j\le C'+O(m^{-1/2})\). Every individual length is at most the average plus two.

Let \(j_0=dm\), \(w=\lfloor\sqrt m\rfloor\). At \(j_0\) start with
\[
            s_a=j_0-w-r_a,\qquad b_a=w-t_a ,
\]
where the four offsets \(r_a,t_a\) are independent and uniform on \(\{0,\ldots,w\}\). Then
\[
            \mathcal P_{j_0}\ge d-2d^2/3-O(\delta+m^{-1/2})-o(1).
\]
Indeed, start at \(j'=j_0-2w\) with that common spacing and no expansion. Apply the last induction in Section 6.4 from level \(j'\) downwards within each entering group, using its own log size in place of \(\log\left|P\right|\). Average, add the label entropy and use \(H(Y_{j'})+\mathbb E\log\left|S\right|\ge\log\left|P\right|-me\). This gives \(d'-2(d')^2/3-O(\delta+1/m)-o(1)\) with \(d'=j'/m\). At these parameters merging into successive parents up to \(j_0\) cannot lower the entropy, by disjointness and uniformity in the parent. Now increase the two spacings and expand the ceilings. The *sum* of log counts over phases cannot decrease by Section 6.1. The factor changing the sum to a mean and the factor \(\xi\) have relative changes \(O(m^{-1/2})\).

At each step \(j\to j+1\), increase both spacings by one with probability \(\rho\), otherwise increase both expansions by one. The ten rows, with successive values of \(4\rho\) equal to \(3,2,2,2,1,1,0,0,0,0\), are used in order at left endpoints \(u=j/m\) starting at \(d\) with successive right endpoints in thousandths
\[
 \begin{split}
  &630,672,694,706,730,\\
  &746,792,824,864,946.
 \end{split}
\]
Choices are independent of one another and of the offsets. In either operation do axis \(X\) first, then axis \(Y\), then merge the children into parents. The last operation cannot lower entropy by disjointness.

There is a reason for the random offsets. Conditional on the previous choices, the four parameters are uniform on a box of side \(w+1\). After changing the first axis the box is translated by one in a single coordinate. The two distributions have total variation distance at most \(1/(w+1)\). Therefore in estimating the second axis the mean gains may be evaluated at the *original* parameters up to error \(O(m^{-1/2})\) after division by \(M\). Indeed, \(D_a,T_a\) are \(O_h(N+1)\) for word length \(N\), so their normalized means are bounded on both boxes. The separation still holds throughout the step.

Write \(\bar T,\bar D\) for the phase and group averages before the step, and \(\mathbf E_0\) for averaging the offsets at fixed choice history. By (14), when increasing the spacings we have
\[
 m\mathbf E_0(\mathcal P_{j+1}-\mathcal P_j)
    \ge\mathbf E_0[(\bar H-\bar T)/M]-O(m^{-1/2})-o(1).
\]
The term \(\bar H/M\) comes from increasing \(\xi\) by \(1/m\). The multiplier on each loss divided by \(M\) is \((m\xi+1)/(s_a+1)=1+O(m^{-1/2})\). When expanding, (11) gives the same inequality with \(\bar D\) in place of \(\bar H-\bar T\). Here the multiplier is \(m\xi/s_a=1+O(m^{-1/2})\), and the end error is \(O_m(\log(M+2)/M)=o(1)\) since the full board has length at most \(C'Mm\).

Average over the current choice. By (15) the resulting lower bound, up to the same errors, is
\[
         \mathbf E_0\left[\frac{(\tau-\beta)\mathcal P_j-q C'}{\xi}
                            +\beta a_j\right].
\]
Let \(x(d)=d\), \(x'=\rho\) on each interval. Over all choices and offsets, \(\mathbf E\left|\xi-x(j/m)\right|=O(m^{-1/2})\), since the mean differs by that order and the variance is \(O(1/m)\) by independence. The normalized quantities are bounded and \(\xi\) stays away from zero. We may thus replace \(\xi\) by \(x(j/m)\) inside the average at the same order of error, without assuming independence from \(\mathcal P_j\).

Suppose \(C\le C_0=25/64\). For \(p_j=\mathbf E\mathcal P_j\) and \(u=j/m\) we obtain
\[
 m(p_{j+1}-p_j)\ge
       \frac{(\tau-\beta)p_j-q C_0}{x(u)}+\beta(1-u)
                      -O(\delta+m^{-1/2})-o(1).
\]
It follows that the solution of
\[
   P(d)=d-2d^2/3,\qquad
   xP'=(\tau-\beta)P-q C_0+\beta(1-u)x                         \tag{17}
\]
satisfies \(P\le C\) throughout. Indeed, after taking the limits in \(L,M\), the recurrence dominates an Euler step up to \(O(\delta/m+m^{-3/2})\). For large \(m\) that step is increasing in the initial value even for \(\tau<\beta\), with Lipschitz constant at most \(1+K/m\) for fixed \(K\). The local truncation error is \(O(m^{-2})\) within each interval. The total amplification is at most \((1+K/m)^m\). Use the initial estimate and \(p_j\le C'+O(m^{-1/2})\), then let \(m\) grow and \(\delta\) decrease to zero.

### 8.6. Rational comparison

Set \(a=\tau-\beta\). Starting a step at \(u\) with \(z\le P(u)\), it suffices to construct \(y(t)\) on \(0\le t\le h_0\) with \(y(0)=z\) and
\[
          (x+\rho t)y'(t)\le a y(t)-q C_0+\beta(1-u-t)(x+\rho t),
                      \qquad x=x(u).
\]
Then \(P(u+t)-y(t)\) stays nonnegative by an integrating factor. For a line of slope \(k\) the residual on the right after subtraction is concave, so it suffices to check both endpoints. With \(x_1=x+\rho h_0\) this means
\[
      k\le\min\left\{\frac{az-q C_0+\beta(1-u)x}{x},
            \frac{az-q C_0+\beta(1-u-h_0)x_1}{x_1-ah_0}\right\}.
\]
The denominators are positive. Take \(h_0=10^{-5}\), rounding the increment down to multiples of \(10^{-15}\). This yields
\[
                   P(0.946)\ge390705349819173/10^{15}>C_0.
\]
Independently, take \(h_0=10^{-3}\) and \(y=z+kt+lt^2\), using the first quotient for \(k\). Write \(F=(a-\rho)k+\beta((1-u)\rho-x)\). Taking
\[
                l=\min\left\{\frac{F}{2x},
                     \frac{F-\beta\rho h_0}{2x-(a-2\rho)h_0}\right\}
\]
makes the residual divided by \(t\) affine with nonnegative endpoint values. Again the denominators are positive. Rounding down after each step in units of \(10^{-18}\) gives \(P(0.946)\ge390706843719003188/10^{18}>C_0\). Either comparison contradicts (17) together with \(P\le C\), proving Theorem 3. \(\square\)

## 9. Two asymptotic equivalents with finite errors

Write \(F_k(P)\) for the number of convex \(k\)-subsets of \(P\). For \(u,t\ge0\), set
\[
  Z_P(u)=\sum_{k\ge0}F_k(P)u^k,\qquad
  A(t,N)=\min_{\left|P\right|=N} Z_P(t/N),\qquad \Phi(t)=\sup_{N\ge1} A(t,N).
\]
In each minimum the sets are in general position. The vector of counts has finite range, so all minima are attained.

<!-- statement: Theorem 4 -->
For every \(N\ge1\),
\[
   A(t,N)\le \Phi(t)\le e^{t/N} A(t,N).
\]
In particular, \(0\le \ln\Phi(n)-\ln f(n)\le1\) for every positive integer \(n\). Also, for \(N\ge n\ge1\) and an integer \(K\ge0\) with \(2^K\ge f(n)\),
\[
   \frac{f(n)}{K+1}\le
     M(n,N,K):=\min_{\left|P\right|=N}\ \max_{0\le k\le K}(n/N)^k F_k(P)
   \le e f(n).
\]
Taking \(K(n)=(1+\lfloor\log n\rfloor)^2\) gives, as \(n\to\infty\),
\[
 \ln f(n)\sim\ln\Phi(n),\qquad
 \ln f(n)=\ln M(n,n^2,K(n))+O(\ln\ln n).
\]
<!-- end -->

These estimates do not require the existence of the limit in [4]. The second formula uses only a finite optimization for each \(n\). Its computational cost may be large.

*Proof.* Delete a uniformly chosen point from a set of size \(m>1\). Each \(k\)-subset survives with probability \(1-k/m\). By Bernoulli's inequality,
\[
           (1-k/m)(t/(m-1))^k \le (t/m)^k.
\]
Thus some deletion does not increase the normalized sum. This holds for any fixed selection of sizes. In particular \(A(t,N)\) is nondecreasing in \(N\).

In the other direction, a shear first makes the abscissae of \(P\) distinct. Duplicate each point vertically, using the same positive displacement so small that all orientations on distinct centers are preserved. No third point has the abscissa of a repeated center, so the resulting set \(Q\) is in general position. Any convex subset projects to a convex set of centers. Indeed, pick one representative per center and use preservation of orientations on triples, which preserves point-in-triangle tests.

Only the leftmost and rightmost centers used can occur twice. Otherwise take a representative on either side of a repeated center. The two copies lie on the same side of the chord between those representatives. The nearer copy lies on the vertical segment joining the chord to the farther copy, contradicting extremality. Each used center contributes \(2u\) for its singletons, and at most two can contribute an additional \(u^2\) each. Hence
\[
             Z_Q(u)\le(1+u/2)^2 Z_P(2u).
\]
Iterating \(d\) times at normalized weights, with a new shear before each duplication, multiplies \(Z_P(t/N)\) by at most
\(\prod_{j=1}^d(1+t/(2^{j+1}N))^2\le\exp(t/N)\).
Double a minimizer enough times to exceed any target size and delete down to that size. Taking the supremum proves the first assertion.

Any \(n\)-point set has at least \(f(n)\) convex subsets of size at most \(K\). If it has a convex \(K\)-set, the \(2^K\) subsets of that set suffice. Otherwise the truncation misses nothing. Apply deletion with \(t=n\) to this truncated sum, going from \(N\) points to \(n\). The original sum is at most \(K+1\) times its largest term. This gives the lower bound for \(M\), while \(M\le A(n,N)\le\Phi(n)\) gives the upper bound. Theorem 1 ensures \(2^{K(n)}\ge f(n)\) eventually. Finally \(f(n)\ge n+1\). \(\square\)

There is a continuous formulation of \(\Phi(t)\). For an absolutely continuous planar law \(\mu\), let \(p_k(\mu)\) be the probability that \(k\) independent samples are in convex position. Then
\[
                 \Phi(t)=\inf_\mu\sum_{k\ge0}\frac{t^k}{k!}\,p_k(\mu).
\]
The series is the expected number of convex subsets of a Poisson sample of mean size \(t\). Sampling exactly \(N\) points and taking the expected normalized polynomial bounds \(A(t,N)\) by this series. Conversely, use the equal mixture of sufficiently small uniform disks centered on a minimizer for \(A(t,N)\). Samples using distinct centers preserve all triple orientations. Their contribution is exactly \(A(t,N)\). The remaining probability at each size is at most \(\binom k2/N\), so their total contribution is at most \(t^2e^t/(2N)\). Let \(N\) tend to infinity.

There is also an exact Poisson formula for \(A(t,N)\) itself. Partition by abscissa quantiles of \(\mu\) into \(N\) successive strips of equal probability. If \(\mu\) leaves a gap in the abscissae, the choice of the quantile inside it does not matter. In the Poisson sample count convex subsets with the extra requirement that their first two points by abscissa lie in distinct strips, and so do their last two. This requirement applies to sizes at least two. The infimum of the expectation over absolutely continuous \(\mu\) is \(A(t,N)\). Indeed, subsets using each strip at most once contribute \(\mathbb E Z_P(t/N)\), where \(P\) has an independent representative from each strip, by independence of the strip counts of mean \(t/N\). These representatives are in general position almost surely.

For the reverse inequality take an optimal configuration with distinct abscissae and add noise \((\epsilon^2 U,\epsilon V)\) to a uniformly chosen center, using independent uniform \(U,V\) on \([-1,1]\). For small \(\epsilon\) the strips separate the centers. Couple all samples by the same Poisson count \(J\), centers and noises. Almost surely all vertical noises are distinct. Eventually all orientations on distinct centers are preserved. A repeated center in a qualifying subset would have to be interior. Pick one representative on each side and two from that center. The latter pair lies on the same side of the chord joining the former. Their line tends to a vertical line crossing the interior of the chord and hence intersects the chord for small \(\epsilon\). One member of the pair lies inside the triangle of the other three. This rules out every repetition simultaneously since the sample is finite. Dominated convergence using \(\mathbb E2^J=e^t\) now gives the claimed infimum.

## 10. Verification

The following code checks (2) and the rational upper bound in (1). It is also available as `certificates/verify_theorem1.py`.

```python
from fractions import Fraction as F
from math import comb, prod

m = [326,284,174,99,54,28,15,7,4,2,1,1]
rows = [(2,206389,1516),(4,43673,3582),(8,9794,7987),(16,2288,17099)]
A, T, M = 2387, 2**18, sum(m)
D = F(sum((2*j+3)*v for j,v in enumerate(m)),2)
assert (M,D,A*T) == (995,F(5975,2),625737728)
assert sum(t for r,t,b in rows) == T
assert M**(2*M) >= (2**(2*A+1))*prod(v**(2*v) for v in m)
for r,t,b in rows:
    assert r*b*t >= A*T and M*t+1 <= 2**28 and t >= 24*28
    assert prod(comb(r*j+r//2,r//2)**v for j,v in enumerate(m)) >= 2**b
assert 3*D/(8*A)*F(1024,1023) == F(382400,813967) < F(2349,5000)
```

A separate Lean 4 proof establishes that \(\log f(n)/(\log n)^2\le2349/5000\) for all sufficiently large \(n\). It uses four stages and omits the remaining message bits while charging them to the budget. The main declaration is `LowerHalf.Four.upper`. It is checked against Mathlib v4.34.1. The sharper fraction in (1) uses the written limit argument in Section 5.

A second Lean development uses the restriction and comparison results of [4] as formalized by Qin Zhao [5]. Three modules are modified versions of files from [5], as recorded in the README of `formal-inferior`. The development proves the common-band splitting lemma, the simultaneous selection of tests and the corridor bound. The declaration `Mesh838.Corridor.bounds` proves that the limit exists and lies in \([3/8,2349/5000]\), using the point-set definition of the [Formal Conjectures project](https://github.com/google-deepmind/formal-conjectures/blob/017f9f77ee753c7a00de0171c9f73a19832b4e89/FormalConjectures/ErdosProblems/838.lean). An earlier Lean proof gives a narrower interval [7]. The Lean proof of monotonicity uses a separate counting argument by ratios of partial sums.

Theorems 2 and 3 use written proofs and exact arithmetic outside Lean. The programs `verify_upper.py` and `confirm_upper.py`, in the directory `certificates`, check the declared rates in (9), the condition \(F(x)\le x\) and the bound (10). The rest of the proof of Theorem 2 is written. The programs `verify_lower.py` and `confirm_lower.py` check the inequalities (16) and the rational comparison of Section 8.6, by two arithmetic methods. The rest of the proof of Theorem 3 is written. The program `confirm_lower.py` uses direct word enumeration and a positive series for the logarithms. The directory `certificates/independent` contains a third check of the same inequalities. Another AI agent wrote it from the text of this article and the data files, without reading the other programs.

A third Lean development verifies Theorem 4 with Mathlib and the self-contained upper bound. In the namespace `LowerHalf.Weighted`, the declarations `Phi_error`, `Phi_log` and `M_bounds` give the finite bounds, and `Phi_equivalent` and `log_f_equivalent` give the two asymptotic equivalents. The error term \(O(\ln\ln n)\) follows from `finite_error`, `log_cutoff` and `cutoff_large` and is not stated there as a separate theorem. Both Poisson formulations following Theorem 4 are proved on paper.

### 10.1. Reproducing the checks

The source of this article, the certificates and the formal proofs are available at [github.com/alejandroperezvalseca/erdos-838](https://github.com/alejandroperezvalseca/erdos-838). From the root directory of the repository, use Python 3.10 or later with assertions enabled. All four checks need only the standard library. For the upper bound, `verify_upper.py` uses the savings relative to \(1/2\) and `confirm_upper.py` reconstructs the schedule cost directly. Both report upper bounds rounded towards positive infinity.

```sh
python3 certificates/verify_upper.py
python3 certificates/confirm_upper.py
python3 certificates/verify_lower.py
python3 certificates/confirm_lower.py
```

With Elan installed, the formal proofs can be rebuilt separately. The final command also needs the pinned source of [5]. Its inputs are checked against the hashes in the repository.

```sh
cd formal
lake exe cache get
lake env bash verify.sh
lake env python3 ../formal-inferior/verify_scale.py
lake env python3 ../formal-inferior/verify.py
```

The two Python drivers each create a fresh build directory. They compile 16 and 74 modules, check 21 and 24 lists of axioms, respectively, and invoke `leanchecker` to replay the declarations. The logs include the hashes of the checked sources. These checks cover precisely the formal statements discussed above.

## Status of this work

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, the text, the programs and the Lean proofs. Claude (Opus 5.6) carried out checks and internal review. No human expert has reviewed the work. The lower bound uses the construction of Howe, Huffman, Kohlmeyer and Kruer [4], which is an unrefereed manuscript.

## References

1. P. Erdős. [*Some more problems on elementary geometry*](https://users.renyi.hu/~p_erdos/1978-44.pdf). Austral. Math. Soc. Gaz. 5 (1978), 52–54.
2. N. Savova. [*Point sets with few convex subsets: iterated blow-ups and exact small values*](https://doi.org/10.5281/zenodo.22943888), September 2026. Version 1.0.0, DOI [10.5281/zenodo.22943888](https://doi.org/10.5281/zenodo.22943888), [commit 5215922](https://github.com/NikolSavova/erdos-838-convex-subsets/tree/52159227983814f01cddb6478234eba2b8d3af15).
3. C. Davis and OpenAI Codex. [*Counting chains improves the lower bound in the Erdős–Hammer problem*](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md), 11 December 2026. GitHub, commit 2ced98d.
4. W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026. GitHub, commit 8021eda.
5. Q. Zhao. [*Erdős Problem #838 (JSP-000694): Asymptotics of Convex Subsets of Planar Point Sets in Lean 4*](https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/870ccebc0fa106ed2d49ead86ed6f9e4213ce63d), 2026. GitHub, commit 870cceb.
6. C. Ibáñez Sánchez. *An upper bound below one half for the Erdős–Hammer coefficient*, *An upper bound of 0.466 for the Erdős–Hammer coefficient* and *A longer covering certificate for the Erdős–Hammer problem*, 21 December 2026. DOI [10.5281/zenodo.25490913](https://doi.org/10.5281/zenodo.25490913).
7. wispiANt. [*A computable leading coefficient for the minimum number of convex subsets*](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838), 22 December 2026. GitHub, commit 9c0e9db.
8. Y. Hu, G. Shao and G. Shen. [*A new upper bound for the Erdős–Szekeres conjecture*](https://arxiv.org/abs/2611.29344v4), 2026. arXiv:2611.29344v4.
