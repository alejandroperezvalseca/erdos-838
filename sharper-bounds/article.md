# Sharper bounds for the convex subset constant in Erdős problem 838 — 0.393634 < c ≤ 0.44326

## 1. Results

Let \(f(n)\) be the least number of subsets in convex position of an \(n\)-point set in the plane with no three collinear. No point of a counted subset may lie in the convex hull of its other points. Points outside the subset are unrestricted. We count the empty set, singletons and pairs. Write \(\log=\log_2\) and use \(\ln\) for the natural logarithm.

**Theorem 1.** The constant of Howe, Huffman, Kohlmeyer and Kruer [1] satisfies
\[
           c=\lim_{n\to\infty}\frac{\log f(n)}{(\log n)^2}
                         >0.393634 .
\]

**Theorem 2.** We have
\[
       \limsup_{n\to\infty}\frac{\log f(n)}{(\log n)^2}
                 \le \frac{44326}{100000} = 0.44326 .
\]

Thus \(0.393634<c\le0.44326\). The program of Section 16 gives the slightly smaller upper bound \(0.443256058731\). Each theorem uses a finite computation with integers. The exact value of \(c\) remains open.

The two proofs are independent of each other. Part I proves Theorem 1 and Part II proves Theorem 2.

Theorem 1 depends on the unrefereed manuscript [1], and on intermediate steps of its proofs, not only on its stated theorems. Section 2 lists the steps that we use. An error in one of them would affect the proof of Theorem 1 even if the theorems stated in [1] were true.

Theorem 2 does not depend on [1]. We prove it directly for the upper limit, including the passage from the finite data to arbitrarily large sets. We use [1] only to call the limit \(c\).

No part of either proof is formalized in Lean, and no human expert has reviewed them. The section on the status of this work says how they were obtained.

**Changes in version 2.1.0.** Version 2.0.0 of this article proved \(c>0.391426\) using the four rows of Lemma 6. The first, \((2,0)\), is proved analytically in Section 7. The other three require a finite check. Version 2.1.0 replaces Section 10 and adds its certificate. The arguments of Sections 2 to 9 and of Part II have not changed.

### 1.1. Earlier work and common methods

Savova proves \(c\le1/2\), stated for the upper limit [9]. Davis and OpenAI Codex prove \(c\ge1056250/4215849>0.25054\) [5]. Ibáñez Sánchez gives \(c<0.466\) and \(c\ge3267/13000>0.2513\) [6]. A Lean 4 development by wispiANt proves \(3/8\le c\le0.45373338733412\) [3]. The first article in this repository proves \(25/64<c\le0.4438584028\) [2]. Its results are not used in the proofs below.

**Lower bound.** Section 2 is built on [1]. The bands of pairs, the costs of the pairs, the budgets for caps and cups in a band, the random tree on the selected bands and the estimates for that tree come from [1, Sections 3, 5 and 6]. The comparison of the minimum number of convex subsets with the minimum product of the cap and cup counts, which Lemma 1 uses through [1, Proposition 2], was also proved by Davis and OpenAI Codex [5, Theorem 1]. The integer marks in (3) play the role of the edge ranks at the end of the proof of [1, Lemma 3], with costs in place of numbers of edges. Monotone paths attached to the points by counting caps and cups also appear in [1, Sections 2 and 3] and in [5]. Both works adapt an argument of Hu, Shao and Shen [7]. The first article [2] starts from the same tree, and its Lemma 4 is obtained from the same estimates as (4).

The general plan of Sections 2, 3 and 10 was already published in the written account in [3, Sections 1 and 2]. That account extracts from the point sets finite families with marks that record which labels are distinguished at each level. A marked family yields weighted paths across a rectangle, and two sibling blocks separated at stage \(j\) differ on a common square of side \(j\). An entropy potential, monotone in the scale, pays for the separations at each level, and its increments telescope. The sum over the extracted columns and a partial summation then bound \(c\) from below. In our normalization the counting inequality of [3] has the form (6) with \(W(u)=\min(u,3/4)^2/(3/4)\). The integral of this weight is the value \(3/8\) obtained there.

Some steps are carried out differently. In [3] the common square follows from the homogeneity of the signs of triples. In Section 3 it follows from integer marks that are constant except on a set of choices of small probability. The potential in [3] counts paths between two boundaries on all translates of a square grid, and [2] also uses such counts. Here the potential is defined by the mass \(C\) of Section 4.

The idea of dividing the side of a separator between grid spacing and boundary expansion already occurs in [2, Section 8.5]. Section 10 applies this idea to the mass \(C\). The gates of a corridor are opened while the scale changes, using the part of the side of a separator that the change of scale leaves free. The energy inequality (36e) bounds the gain from this opening from below, up to a term for the sides of the box. Lemma 7A writes the future fields at a point as averages of profiles with one cutoff. This reduces the inequality (G+) for two more rows to a finite computation with integers. We do not claim that these methods are new in general.

We did not find the following in the written account in [3]: the mass \(C\) defined with gamma durations, the changes of variables in Section 5, the fields of Sections 6 and 7, and the inequality (32) with its certificate. The mass \(C\) extends a classical count, that of the linear extensions of an order, as explained at the end of Section 4. We made this comparison with the written account, not with the Lean files of [3].

**Upper bound.** Ibáñez Sánchez [6] uses different orders for the letters of a word and their slopes, interleaves coarse and fine descriptions and pays for the edges of a chain by telescoping. The second note of [6] includes a schedule with additional binary blocks. The construction described by wispiANt [3, Section 3] uses tests on paths, counts of prefix ones and remaining zeros, entropy at several scales, repeated components and a finite check of cumulative bounds at the stages where they change. We use these methods. Lemma 8 realizes binary trees as in [3, Section 3], with offsets \((1,\sigma)\) of rapidly decreasing size and slopes ordered by test time. The rescaling in Lemma 9 corresponds to the dilation of components there.

The first article [2, Section 7] gives a construction with stationary strips, fixed durations and prescribed crossing points. Lemmas 8, 9 and 12 adapt that section. For full rectangles, rules 1 and 3 of Lemma 10 are already there. A square separating two families of paths appears in the lower bound argument of [3, Section 2] and in [2, Section 6]. Here we use such squares to construct paths. The square rule for the upper bound, the partial domains in (39) and the finite graph with variable durations are what this article adds to [2].

We have read the notes [6] and the written account in [3], but have not checked their proofs in detail. We claim no priority for the common methods.

# Part I. The lower bound

The proof of Theorem 1 has three steps. First we extract, one band at a time, trees of choices among monotone paths. Any two choices are separated by a square, and large squares occur early. Second we put a mass \(C\) on families of paths and prove a packing inequality (V) and a bound (G) on its derivative under dilations. Third we open the gates of the corridors while the scale changes, prove a growth inequality (G+) for the two changes together, and assign a weight to each side length. The integral of the weight gives the result. The finite certificates enter only in (G), in (G+) and in the final evaluation.

We use [1] throughout in the version of commit `8021edaff518f9d24e28f163fb4a5e6ed8c9c44e`. We use its Theorem 1, Proposition 2, Lemma 3 and the construction in the proof of Theorem 5 (Restriction), through (6.14), together with the verification in §6.10. Section 2 specifies the intermediate conclusions we use. We need intermediate data in addition to the asymptotic conclusion (6.3).

## 2. A tree of actual points

Rotate to make the abscissae distinct. Order points by increasing abscissa. A cap, respectively cup, is a subsequence with strictly decreasing, respectively increasing, successive slopes. Include singletons and pairs in both counts. For a pair \(i<j\) put \(t_{ij}\) equal to the negative slope and set \(t_{ji}=t_{ij}\). Incident times are distinct, and for \(i<j<k\), \(t_{ik}\) is strictly between \(t_{ij}\) and \(t_{jk}\), by the formula for a weighted average.

**Lemma 1 (extraction).** Fix a sufficiently large integer \(m\) and put \(\delta=1/m\). For arbitrarily large \(M\) there is a finite ordered binary tree with the following properties.

* The leaves are distinct points of a planar set as above, in horizontal order. Their number \(P\) satisfies \(\log P\ge(1-6\delta)M-1\).
* Each internal node \(v\) has a band \(r\), an integer, and a stage
\[
 j(v)=\min\left(m,\max\left(1,
          \left\lfloor\frac{\log |S_v|/M-18\delta}{\delta}\right\rfloor
                              \right)\right),                         \tag{1}
\]
where \(S_v\) denotes its descendant leaves. A pair has the band of its branching node. At each point, incident pairs in distinct bands occur in the order of the bands as time increases.
* A path visits each band at most \(H\) times. Each band has two nonnegative integer budgets \(A_r,B_r\), with
\[
      A_r+B_r\le H',\qquad \delta\sum_r(A_r+B_r)\le(c+3\delta)M.
                                                                    \tag{2}
\]
Here \(H,H'\) depend only on \(\delta\). Only bands used at a split are counted. There are at most \((c+3\delta)M/\delta\) of them.
* For each leaf \(i\) and band \(r\), there are integer marks \(X_i(t)\) in \([0,A_r]\) and \(Y_i(t)\) in \([0,B_r]\), nondecreasing and nonincreasing respectively. We suppress \(r\) on the marks. At \(t=t_{ij}\) for a pair \(i<j\) branching at \(v\) in \(r\),
\[
             X_j(t)\ge X_i(t)+j(v),\qquad
             Y_j(t)\ge Y_i(t)+j(v).                                 \tag{3}
\]

*Proof.* Write \(g(n)\) for the minimum of the product of the two chain counts. By [1, Theorem 1 and Proposition 2, (2.2)], \(\log g(n)/(\log n)^2\to c\). Start with minimizing configurations of size \(2^L\), \(L\to\infty\), and write \(D_0=\log g(2^L)\).

Here are the data supplied by [1, Lemma 3, its proof and §6.10]. Fix \(b=b(\delta)\) sufficiently large. The constants in [1] also depend on a fixed bound \(M_0\) for \(D_0/L^2\). Here we can take \(M_0=3\) for large \(L\), by the inequality \(g(2j)\le(j+2)^2g(j)\) in [1, §2]. All these constants therefore depend only on \(\delta\). One has a subset of size \(n_0\) with \((1-2\delta)L\le\log n_0\le L\), and \(q=O(L/b+1)\) successive transitions of total orders, starting in horizontal order and ending in reverse order. Every pair reverses in exactly one transition, called its band. Every set whose pairs are all in one band has size at most a fixed \(H\). There are costs \(d_{ij}\ge\delta L\), the smaller of the two endpoint log gaps of [1, §3]. For any fixed \(j\) there are at most a fixed polynomial in \(L\) times \(2^h\) earlier \(i\) with \(d_{ij}<h\). The sum of the costs of a cap in a single band \(r\) is at most \(a_r\), and the corresponding cup budget is \(b_r\) (called \(c_r\) in [1]). We have
\[
   a_r+b_r\le bL+\delta L+4,\qquad
   D=\sum_r(a_r+b_r)\le D_0+O(q\delta L)\le(c+2\delta)L^2 .
\]
The last inequality and the size bound follow by first taking \(b\) large in (3.1), (3.2) of [1] and then \(L\) large.

We record why these bands give precisely the local time property we need. In the proof of [1, Lemma 3] the cuts at any one label are nondecreasing times avoiding its incident events. The cuts at the endpoints of a pair agree on which side the event lies. Thus at a fixed point all events of an earlier band precede all events of a later band. This also makes the band indices monotone along a cap or cup, so the single-band bounds apply to the contribution of a band to an entire chain. Separability of the order prefixes on every subset is proved in [1, §6.10]. These are the four hypotheses of [1, Theorem 5] with \(\gamma=1-2\delta\) and fixed constants for the budget, height and counting bounds.

Use the construction of that theorem with \(\epsilon=\delta\), \(p=M/L\), first taking \(M\) large and then \(L\) sufficiently large. We use the realization chosen in [1, §6.8, immediately before (6.14)]. It has a tree with probability law \(\nu\) on its leaves and a retained set of good leaves with the following properties.

1. Their labels are distinct actual points, and (6.14) gives the claimed lower bound on \(\log P\).
2. The selected bands cost at most \(pD+\delta ML\) by (6.12).
3. At a branching node \(v\) the children are cells in one strict chain of the selected band, by [1, §§5.1, 6.2, 6.4]. All pairs across children reverse there. The cells lie in disjoint, strictly ordered bins in the opening order of that band. Each such pair still has its original order immediately before the reversal. Consequently the children can be placed in horizontal order, with every label of one child earlier than every label of the next. This applies at every split.
4. For a good leaf \(i\) below \(v\), put \(F_i=-\log\Pr(X=i\mid\text{reference prefix})\) just before the test at \(v\), as in [1, §6.7]. By (6.11),
\[
 \log\frac{\nu(v)}{\nu(i)}\le p F_i+4\delta M,\qquad
 \left|\log\frac1{\nu(i)}-p\log n_0\right|\le 4\delta M.
\]
The second inequality uses the root. If \(i<j\) are good leaves branching there, exclusion of (6.13) gives \(F_i\le d_{ij}+6\delta L\) for the earlier label.

Keep just the good leaves. For this last pair each good leaf below \(v\) has original mass at least \(2^{-8\delta M}\nu(i)\). Hence
\[
      \log |S_v|\le 8\delta M+\log\frac{\nu(v)}{\nu(i)}
                         \le p d_{ij}+18\delta M .                  \tag{4}
\]
Suppress unary nodes and resolve every ordered split into binary splits of consecutive blocks of its children, keeping its band. Each new pair comparison comes from an original split and the new subtree size is at most the old one. Thus (4) persists. By (1), (4) and \(d_{ij}\ge\delta L\), we have \(d_{ij}\ge j(v)\delta L\). On a path, choose one leaf from the opposite branch at each split in a fixed band and include the terminal leaf. Every pair chosen this way has that band, proving the bound on visits.

Take \(A_r=\lfloor a_r/(\delta L)\rfloor\) and \(B_r=\lfloor b_r/(\delta L)\rfloor\). The selected budget gives (2), and each used band has a pair of cost at least \(\delta L\). For \(X_i(t)\) take the largest cost sum of a cap ending at \(i\) with all edges in \(r\) and last time at most \(t\), divided by \(\delta L\) and rounded down. Allow the singleton of cost zero. For \(Y_i(t)\) use cups and last time at least \(t\). This gives the stated ranges and monotonicities. At an event \(ij\) the two chains at \(i\) can each append \(j\), since distinct incident times preclude equality with a previous edge. The new edge adds at least \(j(v)\delta L\) in both cases. This proves (3). \(\square\)

## 3. Weighted trees of visits

Use two axes \(X,Y\) of lengths \(A,B\), drawing \(X\) to the right and \(Y\) downwards. A path from \((0,0)\) to \((A,B)\) increases in both coordinates, allowing equality. It can be taken to be a finite staircase. The rule \(Y(t)\to X(s+)\) means that the path must have reached \(Y=t\) before going strictly beyond \(X=s\). We call such a rule a gate. For a square \([a,a+u]\times[b,b+u]\), the two opposite rules are
\[
           Y(b+u)\to X(a+),\qquad X(a+u)\to Y(b+).                  \tag{5}
\]

A **tree of visits** in the box is a finite rooted tree with a path at each leaf. Each internal node \(v\) offers finitely many ordered options and has a side \(u_v\in(0,1]\), nonincreasing down the tree. For each pair of options \(i<j\) there must be a square of side \(u_v\) in the box such that all leaves under \(i\) obey the first rule of (5) and all leaves under \(j\) obey the second. The square can depend on the pair. For a probability law on leaves, write \(\pi(v)\) for the mass below a node and \(h(v)\) for the binary-logarithm entropy of its conditional choice. Discard zero-mass options.

**Lemma 2 (visits).** Suppose \(W\) is continuous and nondecreasing on \([0,1]\), \(W(0)=0\), and every such tree, in every box and with every leaf law, satisfies
\[
                   \sum_v\pi(v)h(v)W(u_v)\le A+B .                 \tag{6}
\]
Then \(c\ge\int_0^1 W(u)\,du\).

*Proof.* Use Lemma 1 with the uniform distribution on the \(P\) leaves. Thus the information of a step from \(v\) to \(w\) is \(\log |S_v|-\log |S_w|\). We will bound the sum in (6) on this binary tree with weights \(W(j(v)\delta)\), combining separate tests for its \(N\) bands.

**Keeping one band.** Fix \(r\). At every node of another band independently choose one child with the original conditional probabilities. Write \(\omega\) for these choices. Leave both choices at nodes of \(r\) with their original conditional law. The resulting tree has at most \(J=2^H\) leaves. For every original node \(v\) of \(r\), its random mass \(\pi_\omega(v)\), taken as zero if absent, has expectation \(\pi(v)\). Indeed the probabilities of the required choices at all other bands multiply along the path. Conditional entropies at retained \(r\)-nodes are unchanged.

Fix an integer \(\kappa\ge2\). Along either branch of an \(r\)-node, add up the information of the intervening fixed choices until the next \(r\)-node or leaf. Join successive \(r\)-nodes in one group whenever the intervening sum is less than \(\kappa\). The connected groups will be visits. Their options are the exits, in horizontal order. Each exit leads to a unique leaf or accumulates at least \(\kappa\) bits of fixed choices before or upon reaching the next \(r\)-node.

**Common marks.** Except on a set of choices of probability at most \(2J^2H'2^{-\kappa}\), for every exit and each retained leaf \(p\) outside that exit, the two marks of \(p\) towards all retained leaves under the exit are constant. Here the marks towards \(q\) mean their values at \(t_{pq}\).

To prove the assertion, index possible children of \(r\)-nodes by their binary words of choices in \(r\), of length \(1,\ldots,H\). There are fewer than \(2J\) addresses. For one address condition on the actual child reached and all choices outside its subtree. The alternatives for the actual child are disjoint, and reaching it uses only exterior choices. In particular we have not conditioned on its being an exit. There are at most \(J\) exterior leaves \(p\), fixed by this conditioning. Each separates from the child at a node of \(r\).

Starting at the child, stop at the first accumulated \(\kappa\) bits of fixed choices, or earlier at a leaf or an \(r\)-node. In the original subtree the possible first crossings of \(\kappa\), including crossings on arrival at an \(r\)-node, give disjoint descendant sets, each reached with conditional probability at most \(2^{-\kappa}\). A leaf reached early needs no test and an \(r\)-node reached early joins the group. For two different crossing sets, every pair \(q,q'\) across them separates at the same node of a band \(r'\ne r\). Both \(pq\) and \(pq'\) have band \(r\). Thus \(t_{pq}\) and \(t_{pq'}\) are on the same prescribed side of \(t_{qq'}\), by the incident orders at \(q,q'\). The horizontal order places \(p\) outside the two sets, with the sets in fixed order. The strict betweenness of the outer chord time therefore orders \(t_{pq},t_{pq'}\) strictly in a way independent of the representatives. The intervals spanned by the times seen from \(p\) for distinct crossing sets are disjoint. At most \(H'\) of them see a change in either mark, by integer monotonicity. Summing the probability bound over these sets, the exterior leaves and the addresses proves the assertion.

**Pruning and forming the squares.** After fixing the groups, delete each branch at an \(r\)-node of original conditional probability less than \(2^{-\kappa}\), renormalizing at that node. Retain the old groups, remove dead exits and suppress trivial choices. Do not join groups again. At each surviving bifurcation the two probabilities are unchanged and its mass has only increased. Assign to a nontrivial group the minimum stage \(j_*\) among the surviving bifurcations of the group and of its ancestor groups. These minima are taken after deletion.

On the good event of the preceding paragraph, take two surviving exits \(i<j\) of a group. For each leaf below \(i\) its marks towards \(j\) are independent of the leaf chosen below \(j\). Let \(a_0,b_0\) be the separate maxima of these two marks over the leaves below \(i\). By (3) and constancy also in the other direction, every leaf below \(j\) has marks towards \(i\) at least \(a_0+j_*,b_0+j_*\). Each leaf's successive mark pairs, drawn as \(\delta(X,B_r-Y)\), are coordinatewise ordered. Complete these finitely many points to a staircase in the box of sides \(\delta A_r,\delta B_r\). The lower option passes through a point with coordinates at most \(\delta a_0\) in \(X\) and at least \(\delta(B_r-b_0)\) in \(Y\). The upper option has the reverse inequalities with a margin of \(j_*\delta\). They obey (5) with
\[
        a=\delta a_0,\quad b=\delta(B_r-b_0-j_*),\quad u=j_*\delta .
\]
This square lies in the box by the bounds on the marks. All comparisons use the same path for each leaf. We have obtained a tree of visits, to which (6) applies. By the chain rule, the entropy of an exit choice is the sum of the binary entropies in the group weighted by their conditional probabilities of being reached.

**Cost of the changes.** Put \(w=W(1)\). Per band, the discarded bad event costs at most \(2J^2H'2^{-\kappa}Hw\) in expectation. With \(h_2\) the binary entropy function, pruning costs at most
\[
                       w\big[Hh_2(2^{-\kappa})+H^2 2^{-\kappa}\big].
\]
Indeed the entropy paid at nodes losing one child is bounded by the first term. The probability of entering a deleted child is at most \(H2^{-\kappa}\), and at most \(H\) bits remain. On surviving bifurcations, first charge the loss from decreasing stages at the masses \(\pi_\omega\) before renormalization. The sum at decreased stages with those masses is bounded by the corresponding sum with the new masses, hence by (6).

To bound this stage loss, the drop in \(\log |S_v|\) from the root of a group to any surviving bifurcation in it is at most \(2H\kappa\). Each retained binary branch costs at most \(\kappa\) bits and each intervening stretch costs less than \(\kappa\). If a node loses stage, some group on its ancestry, possibly its own, has a surviving bifurcation at a lower stage. The root of that group lies above both nodes. Thus the log size of the affected node lies between a threshold of (1) and \(2H\kappa\) bits above that threshold. There are at most \(m\) such windows.

For any one window the expected sum of the original masses times entropies in it, summed over all bands, is at most \(2H\kappa+\log(2NH)+O(1)\). Indeed, in the original tree it is the expected sum of the information increments starting in the window. On a path they sum to at most the width plus the largest single increment. There are at most \(NH\) steps and the probability that any increment exceeds \(t\) is at most \(2NH\,2^{-t}\), by the two conditional choices at a step. Integration gives the bound. The same estimate applies after averaging the pre-renormalization masses band by band, by the expectation identity above. Thus for fixed \(\delta,\kappa\) the aggregate weighted loss from stages is \(o(M)\).

By (2), after summing and taking expectations,
\[
 \sum_v \pi(v)h(v)W(j(v)\delta)
       \le (c+3\delta)M + O_{\delta,W}\big(M[h_2(2^{-\kappa})+2^{-\kappa}]\big)
                    +o_{\delta,\kappa,W}(M).                              \tag{7}
\]
For \(0\le l<m\) the total entropy at stages above \(l\) is at least
\((1-l\delta-25\delta)M-1\). On each path sum the information up to the first node with stage at most \(l\), or up to the leaf. The log size at stopping is at most \((l+19)\delta M\) by (1), and the starting log size is at least \((1-6\delta)M-1\). Taking expectations gives the assertion. Multiply these nonnegative entropy sums by \(W((l+1)\delta)-W(l\delta)\) and add. This recovers the left side of (7). After division by \(M\), let \(M\) tend to infinity, then \(\kappa\), then \(m\). The lower sum with factors \(1-l\delta\) is the right-endpoint Riemann sum for \(W\) by telescoping, and subtracting \(25\delta\) costs at most \(25\delta w\). This proves the lemma. \(\square\)

## 4. A mass on corridors

A **corridor** \(P\) is the family of paths in a fixed box satisfying a finite list of gates of the two kinds in (5), with arbitrary source and target coordinates. We require the family to be nonempty. First discard the vacuous gates, which are those satisfied by every path in the box. The coordinates of the remaining gates lie in the box, since the family is nonempty. Split both axes at every gate coordinate. Regard each positive-length segment as a task. The segments of each axis form a chain, and \(Y(t)\to X(s+)\) requires completion through \(t\) before starting the segment immediately after \(s\). The convention on the other axis is the same. The resulting order has no cycle since a path realizes it. Conversely any linear extension traces an admissible staircase. Further subdivisions of segments are allowed. A subcorridor may be specified by adding gates.

Give each segment \(i\) of physical length \(\ell_i\) an independent duration \(w_i\) with density \(e^{-z}k_{\ell_i}(z)\) on \(z>0\), where
\[
                            k_l(z)=z^{l-1}/\Gamma(l).
\]
Start each task as soon as all its predecessors finish. Write \(L_P(w)\) for the time at which all tasks finish, equivalently the largest sum of durations along any chain. The arrival time at a coordinate is the completion time up to that coordinate, before any wait there, and is zero at the origin of either axis. Set
\[
 \begin{aligned}
   G_P(w)&=\sum_i w_i-L_P(w),\qquad d\mu(w)=\prod_i k_{\ell_i}(w_i)\,dw_i,\\
   C(P)&=\mathbb E\exp G_P(w)=\int\exp(-L_P(w))\,d\mu(w).
 \end{aligned}                                                       \tag{8}
\]
The two chains run together for total time \(G_P(w)\). At least one task runs until completion, since the order is acyclic. The sum of independent gamma variables of common rate one has shape equal to the sum of their shapes, so extra subdivisions do not change \(C\). In fact on any block of total physical length \(l\), \(\mu\) factors as \(k_l(z)\,dz\) on the sum \(z\) times a probability on the proportions. Substituting \(w_i=z\alpha_i\) gives the latter density proportional to \(\prod\alpha_i^{\ell_i-1}\) on the simplex, with normalizing integral \(\prod\Gamma(\ell_i)/\Gamma(l)\) by integration against \(e^{-z}\).

Adding gates can only decrease \(C\), by coupling the durations on a common subdivision. More generally, if the family of paths of one corridor is contained in that of another corridor in the same box, its mass is at most that of the other. Indeed an order is the intersection of its linear extensions, so on a common subdivision the order of the smaller family extends that of the larger one. In particular \(C\) depends only on the family of paths, not on the list of gates. For \(T=A+B\),
\[
                         1\le C(P)\le 2^T,                          \tag{9}
\]
because \(0\le G_P\le\frac12\sum w_i\). When one coordinate is zero the mass is one.

When all segments have length one, \(k_1=1\) and \(C(P)\) is the number of linear extensions of the order. Indeed \(L_P\) is homogeneous of degree one, so \(C(P)=n!\operatorname{vol}\{w\ge0:L_P(w)\le1\}\) for \(n\) segments. This set is the chain polytope, whose volume was computed by Stanley [8]. For other lengths \(C\) is a weighted version of this volume.

## 5. Packing at a visit

**Lemma 3 (V).** Let \(R_1,\ldots,R_n\) be nonempty subcorridors of \(P\). For each pair suppose there is a square of side at least one, contained in the box of \(P\), whose opposite gates (5) are required in the two subcorridors. Then
\[
                            \sum_i C(R_i)\le C(P).                   \tag{V}
\]

*Proof.* Take a unit subsquare of each separator. Retain in each subcorridor only the gates of \(P\) and its required unit-square gates, enlarging it if necessary. By Section 4 this does not decrease its mass. Work on a common subdivision, including all square corners on the axes. We construct a separate change of variables for each enlarged subcorridor \(R\).

Call the gates of \(P\) old and the added ones new. For a new gate
\[
                       Y(t_i)\to X(s_i+),\quad h_i=s_i+1,
\]
call \((s_i,h_i]\) its interval on \(X\). The two blocks \((s_i,h_i]\) on \(X\) and \((t_i-1,t_i]\) on \(Y\) are mutually incomparable in \(P\). Indeed there is a feasible subcorridor ordering the blocks each way. In particular
\[
    Y(y)\to X(r+)\text{ old},\quad r<h_i
                         \quad\Longrightarrow\quad y\le t_i-1.      \tag{10}
\]
If \(y>t_i-1\), this old gate would preclude the opposite choice \(X(h_i)\to Y((t_i-1)+)\). Use the symmetric conventions for intervals on \(Y\). Among new gates of one direction drop duplicates and any gate dominated by another with \(s_j\le s_i,\ t_j\ge t_i\). The remaining starts on an axis are distinct. A strict comparison of arrival times at \(h_j,t_j\) in the required direction will imply the one at \(h_i,t_i\).

Write \(w,\tau\) for the durations and arrival times in \(R\). We will construct positive durations \(v\) with arrival times \(p\) in \(P\), such that
\[
          p\le\tau,\qquad p_X(h_i)>\tau_Y(t_i)
                 \quad\text{for each new gate into }X,              \tag{11}
\]
and likewise on \(Y\). Comparisons of vectors refer to all subdivision points. Thus \(p_X(h_i)>p_Y(t_i)\). The opposite option on the same square has \(p_Y(t_i)>p_X(h_i)\). This will separate the images in the common space of durations of \(P\). We also need the map to be injective and to preserve or increase \(\mu\).

### 5.1. The two maps

Form components on each axis by joining intervals of new gates whose interiors overlap, and taking the transitive closure. Intervals that merely touch need not be joined. In a component \((a,b]\) on \(X\), sort the gates by increasing \(s_i\), hence also increasing \(h_i\). The first start is \(a\), the last end is \(b\). For a vector of durations such as \(w\), write \(w(r,z)\) for their sum on the current axis over \((r,z]\).

**First map, from \(w\) to provisional durations \(\hat w\).** At entry to the component use the actual parent arrival \(p_X(a)\). The order for computing these entries is given below. Run an auxiliary schedule \(o\) from this time with durations \(w\) and just the new requirements to wait at \(s_i\) until
\[
                   D_i=\tau_Y(t_i),\qquad \Omega_i=(D_i-o(s_i))_+ .
\]
Here \(o(s_i)\) is arrival before the wait and \(o(s_i+)=o(s_i)+\Omega_i\). At other points \(o(r+)=o(r)\). Compute and fix all these waits in forward order. If \(p_X(a)\le\tau_X(a)\), then \(o\le\tau_X\), since the latter schedule starts no earlier and has also the old requirements with the child arrival times.

Starting with \(w\) in this component, go in **decreasing** order of \(s_i\). For each \(i\), change the current total \(z\) in \((s_i,h_i]\) to \(z+\Omega_i\), keeping the current proportions within that interval. The output is \(\hat w\). Outside components take \(\hat w=w\). The time projected without further waits from the entry is
\[
                         E(z)=p_X(a)+\hat w(a,z).
\]
We have \(E(z)\le o(z)\) because a wait is distributed only after its start. Moreover
\[
                 E(h_i)\ge D_i+w(s_i,h_i)>D_i.                     \tag{12}
\]
By \(h_i\) all waits through \(s_i\) have been included in full, and \(o(s_i+)\ge D_i\).

**Second map, from \(\hat w\) to \(v\).** This uses only \(\hat w\) and the old gates. Process the segments in a fixed topological order of \(R\), which is also one of \(P\). Immediately before executing the segment after \(r\) on \(X\), the arrival \(p_X(r)\) and the latest required old time \(B_0\) are known. The latter is the maximum of \(p_Y(y)\) over old gates \(Y(y)\to X(r+)\), or zero if none. Execute the wait
\[
                          \Lambda=(B_0-p_X(r))_+ .
\]
Outside components keep the duration \(\hat w\). Inside a component let
\[
                 h=\min\{h_i:s_i\le r<h_i\}.
\]
This is the first interval end strictly after \(r\) in the component, since the intervals cover it and the starts and ends have the same order. Decrease the current total \(Z\) of durations on \((r,h]\) to \(Z-\Lambda\), preserving proportions. We prove positivity below. Execute the first segment with its resulting duration. Later operations never change an executed segment. Use both maps also with the axes exchanged.

The two maps can be evaluated together without circularity. First compute all of \(\tau\) from \(w\). During the topological traversal, generate all provisional durations of a component at the first segment of that component. At this point its entry time in the parent is known. Each reduction uses only unexecuted segments in that same component and arrivals already computed. In particular, if all \(\hat w\) are supplied, the second map alone determines \(p\) and \(v\). The entry time of a component depends only on exterior \(\hat w\) and on the \(\hat w\) of components whose first segments precede its own.

### 5.2. Positivity and arrivals

Induct in this traversal. Outside components the comparison \(p\le\tau\) follows immediately from the previous arrivals and the unchanged durations. Inside \((a,b]\) suppose \(p_X(a)\le\tau_X(a)\). From the current arrival, project future times on that axis using the current durations and no further waits. At every interval end still to be reached, this projection stays equal to \(E\). This holds at entry. The wait and reduction at \(r\) cancel at and beyond \(h\), with no end strictly between \(r\) and \(h\).

If \(h=h_j\), then \(B_0\le D_j<E(h)\) by the induction hypothesis, (10) and (12), also when there is no old gate. Thus \(Z=E(h)-p_X(r)>\Lambda\) when the wait is positive. For zero wait use positivity of the existing durations. This proves positivity and gives \(p_X(h_i)=E(h_i)\) at each end.

For interior arrivals we maintain the additional invariant that every projected future time in the component is at most \(o\) there. Initially \(E\le o\). Only a positive wait at \(r\) can raise the projection, and only before \(h\). Let \(\hat w^+\) denote the result of performing on \(w\) just the first-map additions with \(s_i>r\). Before the reduction at \(r\) the current durations throughout \((r,h]\) are proportional to \(\hat w^+\) there. Indeed the remaining first-map additions, with \(s_i\le r\), either end by \(r\) or cover the entire interval \((r,h]\). They were performed after all the additions defining \(\hat w^+\). Each previous reduction still affecting points beyond \(r\) ends exactly at \(h\), since its end was the first one after its own starting point and has not yet been reached.

We have
\[
 \begin{aligned}
 E(h)&\le o(r+)+\hat w^+(r,h),\\
 o(z)&\ge o(r+)+\hat w^+(r,z),\qquad r<z\le h .
 \end{aligned}                                                       \tag{13}
\]
For the first inequality, the additions with starts through \(r\) contribute at most their full waits to the total through \(h\), and \(\hat w^+\) equals \(w\) through \(r\). For the second, additions starting after \(r\) contribute by \(z\) at most the waits with starts strictly between \(r\) and \(z\). Also \(B_0\le D_j\le o(r+)\), since \(s_j\le r\). By proportionality the projection after a positive wait at \(r\) is
\[
             (1-\alpha)B_0+\alpha E(h),\qquad
                   \alpha=\frac{\hat w^+(r,z)}{\hat w^+(r,h)} .
\]
By (13) this is at most \(o(r+)+\hat w^+(r,z)\le o(z)\). This proves the invariant, hence \(p\le\tau\), and completes the induction proving (11).

### 5.3. Inversion and the weighted Jacobian

First consider the second map alone. At a reduction the wait \(\Lambda\) is determined by the already executed durations, which have their final values. Holding all coordinates outside the affected block fixed, it is independent of the current durations in that block. Thus the step is injective on its domain \(Z>\Lambda\), with inverse addition of \(\Lambda\) at fixed proportions. Its physical length \(l=h-r\) is at most one. Since \(k_l(Z-\Lambda)\ge k_l(Z)\), the factorization following (8) shows that the image has at least the original \(\mu\)-measure. This holds for the composition.

For the first map the new waits depend on the input. We describe its inverse with auxiliary parameters, then account for this dependence. Given \(\hat w\) in the image, first run the second map to obtain all entry times \(p_X(a),p_Y(a)\). Temporarily regard the child arrival vector \(\tau\) as an external parameter \(\xi\). Inside each component undo the additions in **increasing** order of starts. At the turn of \(s_i\), all original durations up to \(s_i\) in the component have been recovered, since no pending addition affects them. Compute \(\Omega_i\) from these durations, the entry time and the prescribed source times through \(i\). Subtract \(\Omega_i\) from the current total over \((s_i,h_i]\) with proportions fixed. Denote the resulting map by \(F(\hat w;\xi)\). On the actual inputs
\[
                            w=F(\hat w;\tau(w)).                         \tag{14}
\]

For fixed \(\xi\) the derivative \(F_{\hat w}\) is block triangular. The exterior variables are returned unchanged. Order the components by the positions of their first segments in the traversal. Their entry times depend only on earlier blocks and exterior variables. On a diagonal block, the entry time is therefore fixed. At each inverse addition the wait depends only on already recovered variables through its start and the external parameters. The length of this translation block is exactly one, so \(k_1=1\) and the translation preserves the product measure. Consequently, writing \(\rho\) for the density of \(\mu\),
\[
                         |\det F_{\hat w}|\,\rho(w)=\rho(\hat w).                \tag{15}
\]

For fixed \(\hat w\), the right side of (14) depends on \(w\) strictly triangularly in the segment order of \(R\). To recover any segment, only source times of new gates with starts strictly before its end in its component can be used, including those used recursively in recovered prefixes. Each source segment precedes the segment being recovered in \(R\), by the new gate and the order along the axis. The arrival at that source uses only itself and its predecessors. The entry times used by \(F\) are fixed by \(\hat w\). Thus (14) determines \(w\) uniquely by forward substitution. If \(J_0\) is the derivative in \(w\) of \(F(\hat w;\tau(w))\) holding \(\hat w\) fixed, then \(\det(I-J_0)=1\). Differentiating (14) gives
\[
                        (I-J_0)\,dw=F_{\hat w}\,d\hat w .
\]
Together with (15) this proves exact preservation of \(\mu\) by the first map.

For clarity, these Jacobian arguments apply on finitely many open pieces up to a null set. All formulas use maxima and rational operations with positive denominators on their domains. Split successively by the signs of the comparison polynomials, discarding zero sets of nonzero polynomials. On an identity choose either valid branch consistently. For (14) make the branch choices in the composition on the piece in \(w\) and differentiate those formulas. Both triangularity statements hold for the chosen formulas even at a persistent tie. The ordinary change of variables on the pieces applies since the Jacobians are nonsingular there and the maps are injective. The discarded sets are null for the input measure.

By (11), \(L_P(v)\le L_R(w)\). Thus the integral of \(e^{-L_P}\) on the image is at least \(C(R)\). The strict comparisons in (11) separate the images for every pair, including the comparisons implied by dropped gates. Summing proves (V). \(\square\)

## 6. The density for a change of scale

For \(z>0\), \(zP\) multiplies the box and all gate coordinates by \(z\), retaining the same order. Put
\[
             F=\ln C(P),\qquad
             D_{\rm tot}(P)=\left.\frac{d}{d\lambda}
                                \ln C(e^\lambda P)\right|_{\lambda=0}.
\]
We will bound \(D_{\rm tot}\) by a multiple of \(F\) plus a charge per unit of \(T\). The next two sections construct the fields for this bound. We use natural logarithms for the fields and return to bits in Section 10.

### 6.1. The future at a point

Let \(\mathcal R\) be the closed region of points \((x,y)\) through which an admissible path can pass. Equivalently, the segments through \(x,y\), subdividing there, form an order ideal, a subset containing all predecessors of its members. An extension of the ideal followed by one of its complement gives the required path. In particular a gate \(Y(t)\to X(s+)\) excludes exactly the condition \(x>s,\ y<t\) in the test for this gate. Each vertical section is an interval \([l(x),b(x)]\) and each horizontal section an interval \([a(y),r(y)]\). The four functions are nondecreasing staircases, by the gate tests. Sections can have zero length. Subdivide by the lines through all gate coordinates and the sides of the box. In each open rectangle of \(\mathcal R\), both first remaining tasks are available, and both last past tasks are maximal in the past.

Use \(C_-\) for the mass of the past ideal and \(C_+\) for that of the remaining order, the future. Both depend on \((x,y)\). Write \(Z=C(P)\). A tilted law on any of these orders means the probability with density \(e^G/C\) relative to its independent gamma durations, or equivalently \(e^{-L}d\mu/C\). Future and past laws refer to the induced orders alone.

For \(0<p,q<1\), let \(C_X(p)\) be the future expectation of \(e^G\) when the first \(X\)-task is extended at its start by an extra independent exponential duration of mean \(p\). Define \(C_Y(q)\) similarly. The duration is included both in the total and in the completion time in (8). In an open rectangle put
\[
 \begin{gathered}
  A(p)=C_X(p)/C_+,\quad B(q)=C_Y(q)/C_+,\qquad
  k(p)=\frac{A(p)-1}{p},\quad \ell(q)=\frac{B(q)-1}{q},\\
  u(p)=k(p)/A(p),\quad v(q)=\ell(q)/B(q),\qquad
  A(p)=(1-pu)^{-1},\quad B(q)=(1-qv)^{-1},\\
  g=\int_0^1 k(p)\,dp,\qquad j=\int_0^1\ell(q)\,dq,\qquad
  d=p+q-pq .
 \end{gathered}                                                     \tag{16}
\]
The arguments \(p,q\) distinguish the ratios \(A(p),B(q)\) from box lengths. In formulas involving both parameters we often omit the arguments.

Let \(S_+\) here denote the positive part of the longest future chain length starting on \(Y\) minus the longest starting on \(X\), in durations. Extending \(X\) by a fixed \(z\) increases \(G\) by \(\min(z,S_+)\), by taking the larger of the two chain lengths. Averaging the exponential of this increase gives
\[
     A(p)-1=\mathbb E_{\rm future}\int_0^{S_+}
                                   e^{-(1/p-1)t}\,dt,              \tag{17}
\]
with tilted expectation. The analogous identity holds for \(B(q)\). Thus \(0\le u,v\le1\), since \(A-1\le p/(1-p)\) and similarly for \(B\). The fields \(k,\ell,A,B\) are bounded uniformly for this box. For \(p\le1/2\) use \(k\le2\), and otherwise bound \(k\) by twice the tilted first moment of the sum of durations, finite uniformly by (9) and the gamma exponential moment. Write \(u_0,v_0\) for the limits at zero. By (17) these are the probabilities that \(Y\), respectively \(X\), starts the strictly longer chain under the same tilted law. There is no tie in an open rectangle. The finitely many candidate chains starting on opposite axes have distinct linear forms in variables with a joint density. Hence
\[
          u_0+v_0=1,\qquad (u(p)-u_0)_+\le2p,\quad
                               (v(q)-v_0)_+\le2q.                   \tag{18}
\]
For the bound with \(p\le1/2\), (17) gives \(A-1\le u_0p/(1-p)\), so \(u\le k\le u_0/(1-p)\le u_0+2p\). For \(p\ge1/2\) it is trivial, since \(u\le1\le2p\). The same argument applies to \(v\).

### 6.2. Differential equations

For a gamma increment of shape \(t\downarrow0\) and rate one, the right derivative of the expected value of a function \(\psi\) of the increment is
\[
 \lim_{t\downarrow0}\frac{\mathbb E \psi(\mathrm{Gamma}(t,1))-\psi(0)}t
   =\int_0^\infty \frac{\psi(z)-\psi(0)}{z}e^{-z}\,dz
   =\int_0^1\frac{\mathbb E \psi(E_p)-\psi(0)}p\,dp,                      \tag{19}
\]
where \(E_p\) is exponential of mean \(p\). The first equality follows from \(t\Gamma(t)\to1\), and the second from
\(\int_0^1 e^{-z/p}\,dp/p^2=e^{-z}/z\). In the applications \(\psi(z)\) is an expectation of \(e^G\) with extra duration \(z\), possibly with an independent exponential on the opposite axis. Changing \(z\) from zero increases \(G\) by at most \(z\), so the difference is \(O(z)\) at zero. At infinity \(\psi(z)=O(e^{z/2})\) by (9), including the other exponential of mean at most one. These bounds justify the integrations and limits. Within a rectangle the derivatives also exist from both sides by differentiating positive gamma shapes.

Extend the remaining \(X\)-segment backwards and apply (19). We get \(-\partial_x C_+=C_+g\) and similarly \(-\partial_y C_+=C_+j\). To differentiate \(C_X(p)\) in \(y\), put an exponential at the start of each axis. They run together until the first finishes. If \(X\) finishes first, the residual on \(Y\) has mean \(q\) and is exponential by memorylessness. The weight for this case including the factor \(e^{\text{shared time}}\) is
\[
                      \int_0^\infty e^t e^{-t/p-t/q}\,\frac{dt}p
                              =\frac qd .
\]
The other weight is \(p/d\). Thus (19), subtracting the value with only the \(X\)-extension, gives
\[
          -\partial_y C_X(p)
            =\int_0^1\frac{C_Y(q)-(1-p)C_X(p)}{d}\,dq .
\]
Dividing by \(C_+\), differentiating the ratio and using (16), we obtain
\[
 \begin{aligned}
       -k_y(p)&=\int_0^1\mathcal D(p,q)\,dq,\qquad
       -\ell_x(q)=\int_0^1\mathcal D(p,q)\,dp,\\
       \mathcal D&=\frac{(1-u-v)A(p)B(q)}{d}
             =\frac{1-(1-p)k-(1-q)\ell}{d}-k\ell .
 \end{aligned}                                                       \tag{20}
\]

Here and below the equations for \(y\) hold along almost every fixed \(x\) on the whole vertical section, in the integrated sense, and conversely. We give the boundary details. Fix \(x\) strictly inside one original segment. At an interior horizontal subdivision line a disappearing initial \(Y\)-piece has gamma duration tending to zero. Any requirement it releases on \(X\) is at a coordinate strictly greater than \(x\), since \(x\) is not a gate coordinate and both adjacent points are feasible. Any old predecessor needed to start the next \(Y\)-piece at the line is already in the past. Thus setting the disappearing piece to zero gives the same future completion time on both sides, also with the extra duration on the first \(X\)-piece. This follows directly by taking maxima over chains. Expectations converge by coupling by gamma addition and using an exponential moment of order strictly between \(1/2\) and 1 for the sums of durations. This proves continuity of \(C_+,k\) across the line. The field \(\ell\) may jump there, and \(k\) may jump across a vertical line. This does not affect (20), where on such a section these fields enter only as integrands. At \(y=b(x)\) either \(Y\) is exhausted or its next task must wait for \(X\) to advance a positive distance. Then the first \(X\)-task is compulsory and its extension adds nothing to \(G\). Hence \(k(p)=0\) there. Likewise \(\ell(q)=0\) at \(x=r(y)\). The right sides of (20) are bounded in absolute value by the integrals of a constant times \(1/d\), which is integrable on the unit square since \(d\ge\max(p,q)\). These facts give absolute continuity along the indicated sections for fixed positive parameters. The formulas extend to the needed one-sided traces. At a zero-width section the corresponding compulsory first task gives zero.

**Lemma 4 (nonnegative density).** In the open rectangles \(u(p)+v(q)\le1\). With all parameter integrals from 0 to 1,
\[
                     F=\int_{\mathcal R}\iint\mathcal D
                                             \,dp\,dq\,dx\,dy .     \tag{21}
\]

*Proof.* By (20),
\[
   -u_y(p)=\int_0^1 \chi_p(q)B(q)(1-u(p)-v(q))\,dq,\qquad
                \chi_p(q)=\frac{1-pu(p)}{p+q-pq}.
\]
For \(0<s<p\) on the set where \(u(p)>u(s)\) we have \(\chi_p\le\chi_s\). Subtract the equations and use (18) to obtain almost everywhere
\[
  -\partial_y(u(p)-u(s))_+
      \le\int_0^1 B(q)\chi_s(q)
                    \big[2s+(v(q)-v_0)_+\big]\,dq .
\]
The inequality on the complementary set follows from the derivative of the positive part. Integrate down from \(b(x)\), where the positive part is zero. Let \(s\downarrow0\). The term from \(2s\) is \(O(s\ln(1/s))\), since \(\int dq/(s+q-sq)=\ln(1/s)/(1-s)\). The other term is bounded using \(\chi_s\le1/q\) and (18). This bounds \((u(p)-u_0)_+\) by a constant times the integral along the section of \(\int (v(q)-v_0)_+\,dq/q\). The same argument applies with axes exchanged.

Let \(E(t)\) be the supremum of both positive parts in open rectangles with remaining total physical length at most \(t\), over all parameters, with empty supremum zero. It is nondecreasing and bounded by one. Along either integration direction the remaining length increases at unit rate. Since \(\int_0^1\min(2q,z)\,dq/q=z(1+\ln(2/z))\) for \(0<z\le1\), we have
\[
             E(t)\le C_0\int_0^t E(s)(1+\ln(2/E(s)))\,ds
\]
with integrand zero at zero. The reciprocal of \(z(1+\ln(2/z))\) has divergent integral at zero. Indeed add \(\epsilon>0\) to the right side, call the result \(R(t)\), and integrate \(R'/[R(1+\ln(2/R))]\le C_0\) until \(R=1\). No fixed positive level below one can be reached in bounded time as \(\epsilon\downarrow0\). Thus \(E=0\). This proves the sign in (20).

Finally follow the boundary \(y=l(x)\), taking the vertical steps needed at jumps and at the ends. On each vertical step the next \(X\)-task is blocked or exhausted, so advancing \(Y\) alone leaves \(C_+\) unchanged. On the horizontal steps the derivative of \(-\ln C_+\) is \(g\) by (19), with value zero where \(X\) is compulsory. At vertices the limiting future mass is the mass at the vertex, since a remaining piece on the entering step shrinks to zero with its predecessors already satisfied. Thus
\[
             F=\int_0^A g(x,l(x))\,dx .
\]
Integrating (20) from \(l(x)\) to \(b(x)\) gives (21). \(\square\)

## 7. The adjoint field

For the past at \((x,y)\), let \(S\) now denote the arrival time through \(x\) on \(X\) minus that through \(y\) on \(Y\) in the earliest schedule. These arrivals are also the arrivals in the full order since the past is an ideal. Define
\[
 \begin{aligned}
      P_0&=\Pr_{\rm full}(S>0),\\
      Y_p&=C_-\,\mathbb E_{\rm past}\big[{\bf1}_{S<0}e^{-(1/p-1)|S|}\big],\\
      X_q&=C_-\,\mathbb E_{\rm past}\big[{\bf1}_{S>0}e^{-(1/q-1)|S|}\big],\\
      f(p)&=P_0+C_+Y_p/Z,\qquad h(q)=1-P_0+C_+X_q/Z,\qquad
      \Delta=f(p)+h(q)-1 .
 \end{aligned}                                                       \tag{22}
\]
The two expectations and the probability use the tilted laws of Section 6. The symbol \(f(p)\) here and in the certificate denotes a field, distinct from the original counting function. The full law is unchanged on further subdivision when new durations are added back together, by (8).

**Lemma 5 (adjoint identity).** The fields \(f,h,\Delta\) take values in \([0,1]\). Put
\[
                    b_p=(1-p)/d+\ell(q),\qquad
                    b_q=(1-q)/d+k(p).
\]
Then
\[
 \begin{aligned}
       -f_y(p)&=\int_0^1 b_p\Delta\,dq,\qquad
       -h_x(q)=\int_0^1 b_q\Delta\,dp,\\
       f(p)|_{y=l(x)}&=1,\qquad h(q)|_{x=a(y)}=1 .
 \end{aligned}                                                       \tag{23}
\]
\[
       D_{\rm tot}-F=\int_{\mathcal R}\iint
                            \mathcal D\Delta\,dp\,dq\,dx\,dy .      \tag{24}
\]

*Proof.* Requiring the entire past to finish before the future starts gives a longer or equal completion time pointwise, without changing \(S\). Its unnormalized measure \(e^{-L}d\mu\) factors into those of past and future. On \(S<0\), this bounds \(C_+Y_p/Z\) by \(1-P_0\), and on \(S>0\) it bounds \(C_+X_q/Z\) by \(P_0\). This proves the ranges and \(\Delta=C_+(Y_p+X_q)/Z\ge0\).

### 7.1. Moving the past boundary

Work first in an open rectangle. Increase \(y\) by a small physical length \(t\) inside the current \(Y\)-segment. Its duration \(z\) adds to the past \(Y\)-arrival, without any gate at that cut. The past \(X\)-arrival is unchanged. For \(S<0\), the old contribution to \(Y_p\) is multiplied by
\(\int_0^\infty k_t(z)e^{-z/p}\,dz=p^t\). For \(S=s>0\), a new contribution occurs when \(z=s+w,\ w>0\). The past completion time increases by \(w\) and its new lag factor is \(e^{-(1/p-1)w}\). Since \(k_t(s+w)/t\to1/(s+w)\), the new contribution per unit \(t\), relative to the old past measure, is
\[
 \int_0^\infty\frac{e^{-w/p}}{s+w}\,dw
        =\int_0^1\frac{p}{qd}e^{-(1/q-1)s}\,dq .
\]
This follows by writing \(1/(s+w)=\int_0^1 e^{-(1/q-1)(s+w)}\,dq/q^2\). Hence
\[
             (Y_p)_y=-\ln(1/p)Y_p+\int_0^1\frac{pX_q}{qd}\,dq .    \tag{25}
\]

For \(P_0\) use the full tilted law, coupling the old and new cuts by subdivision. Its lost event is exactly the same crossing \(S=s>0,\ z=s+w\). At the old past completion time \(X\) has just arrived and \(Y\) has \(w\) still to run in the added piece. No other future task has yet run, since neither axis has reached the end of its respective enlarged prefix earlier. From that instant the remaining schedule is the new future with an initial \(Y\)-extension of duration \(w\). Relative to the old past measure, integrating \(e^{-L}d\mu\) over that future gives \(e^{-w}\) times its expectation of \(e^G\) including the extension. In the derivative the future tends to the one at the original cut. The identity
\[
       \frac{e^{-w}}{s+w}
          =\int_0^1 e^{-(1/q-1)s} e^{-w/q}\,\frac{dq}{q^2}
\]
therefore gives
\[
                  (P_0)_y=-\frac{C_+}Z\int_0^1 X_q B(q)\,\frac{dq}q.  \tag{26}
\]
In fact the integral over \(w\) at fixed \(q\) gives \(qC_Y(q)\).

Here are details on the singularity at \(s=0\). For \(0<t\le1/2\), \(k_t(s+w)/t\) is bounded by a constant times \(1+1/(s+w)\). The remaining factors in the crossing integrals are bounded by a constant times \(e^{-w/2}\), by the moment bound in (9). Integration gives at most a constant times \(1+|\ln s|\) for \(0<s\le1\) and a constant for \(s>1\). This is integrable against the tilted past measure locally uniformly inside each rectangle. Indeed condition on all raw durations except the final \(X\)-piece in the past. It is maximal in the past, so \(S\) is this duration plus a fixed shift. After the bound \(e^G\le e^{\sum w_i/2}\) the one-variable densities are bounded in some \(L^{1+\alpha}\), \(\alpha>0\), for shapes in a compact subinterval of \((0,\infty)\), by the gamma density formula. The logarithm restricted to distance at most one from any shift has uniformly bounded conjugate norm. This also excludes ties. The future expectation for each \(w\) converges by gamma addition and the same exponential moment bound. These estimates justify (25), (26) and the integrations. Within open rectangles one may also differentiate the tilted integrals in their gamma shapes, since for fixed duration variables the event defining the sign does not depend on the shapes.

From \(-\partial_y C_+=C_+j\), (25), (26),
\[
 \int_0^1 (1-p)\,dq/d=\ln(1/p),\qquad B(q)/q-p/(qd)=b_p,
\]
we get the equation for \(f\) in (23). Exchanging axes gives that for \(h\).

For a fixed \(x\) strictly inside a segment, the past \(Y\)-arrival can jump just after a subdivision line if the next \(Y\)-piece must wait for \(X\) through a coordinate \(x_0\). At an interior crossing of the section we have \(x_0<x\). Thus the extra wait is only up to a time strictly below the \(X\)-arrival through \(x\). It changes neither the sign of \(S\) nor its value on \(S<0\) in the limit. The past completion time also has the same limit. Coupling vanishing pieces as before shows that \(P_0,Y_p\), hence \(f\), have matching traces. The field \(h\) may jump there, and \(f\) may jump across a vertical line. In (23) and (27) the fields that may jump along a section enter only as integrands. The probability of equality of the two relevant arrivals is zero, by the positive final \(X\)-piece. At \(y=l(x)\), either \(Y\) is at zero or \(X\) had to wait for \(Y\) through \(l(x)\) before advancing a positive distance to \(x\). Thus \(S>0\) there, also in the limit from inside, giving \(f=1\). The other boundary and traces are symmetric. The right sides of (23) are bounded by a constant plus \(\ln(1/p)\), respectively \(\ln(1/q)\), so the slice equations integrate to the boundaries.

### 7.2. Differentiating the size of the box

A dot denotes differentiation at \(\lambda=0\) under multiplication of all physical coordinates, including the cut \((x,y)\), by \(e^\lambda\). Keep \(p,q\) fixed. On the original coordinates the integral of (20) from \(y\) to \(b(x)\) picks up a factor \(e^\lambda\) from length. Differentiating it and the analogous horizontal integral gives
\[
 \begin{aligned}
          -\dot k_y&=\int_0^1(\mathcal D-b_p \dot k-b_q \dot\ell)\,dq,\qquad
          \dot k|_{y=b(x)}=0,\\
          -\dot\ell_x&=\int_0^1(\mathcal D-b_p \dot k-b_q \dot\ell)\,dp,\qquad
          \dot\ell|_{x=r(y)}=0.
 \end{aligned}                                                       \tag{27}
\]
Indeed the derivatives of the last expression for \(\mathcal D\) in (20) with respect to \(k,\ell\) are \(-b_p,-b_q\).

To justify this differentiation uniformly near the segment ends, differentiate the gamma densities rather than the schedules. A shape \(l\) contributes the factor \(l(\ln w-\Gamma'(l)/\Gamma(l))\). For \(0<l\le 2T+1\) its absolute expectation weighted by \((1+w)e^{w/2}\) is bounded. Near zero use \(1/\Gamma(l)=O(l)\), \(l\Gamma'(l)/\Gamma(l)=O(1)\), both from \(\Gamma(l+1)=l\Gamma(l)\), and \(\int_0^1 w^{l-1}|\ln w|\,dw=l^{-2}\). At infinity the exponential tail suffices. For (17) divided by \(p\) the integrand before tilt is bounded by \(2\) if \(p\le1/2\), and by \(2\sum w_i\) otherwise. With finitely many pieces and \(C_+\ge1\), this bounds \(\dot k,\dot\ell\) uniformly, also for dilations in a neighborhood of one. The differentiated integrand in (27) is bounded by a constant times \(1/d\). This proves the differentiations of the integrated equations and permits the integrations by parts below. The same argument gives differentiability of \(F\) under dilation.

Multiply (27) by \(f(p)\) and \(h(q)-1\), respectively, integrate over the region and the parameters, and add. On the left integrate by parts on each section. The only boundary term is
\[
                         \int_0^A\int_0^1 \dot k(x,l(x),p)\,dp\,dx .
\]
The interior terms are the integrals of \(\dot k f_y+\dot\ell h_x\) with the appropriate parameter measures. By (23) these equal the integral of \(-\Delta(b_p \dot k+b_q \dot\ell)\), cancelling exactly the same terms on the right. Since \(f+h-1=\Delta\), the boundary term equals the integral of \(\mathcal D\Delta\). Differentiating \(F=\int_0^A g(x,l(x))\,dx\) gives \(D_{\rm tot}\) equal to \(F\) from the length factor plus this boundary term. This proves (24). \(\square\)

In particular (21), (24) and \(0\le\Delta\le1\) give \(D_{\rm tot}\le2F\).

## 8. The growth inequality

**Lemma 6 (G).** In every corridor \(P\) in a box of semiperimeter \(T\),
\[
                D_{\rm tot}(P)\le\theta\ln C(P)+\sigma T             \tag{G}
\]
for each of the following pairs.
\[
 \begin{array}{c|c}
       \theta&\sigma\\ \hline
       2&0\\
       34001/20000 & 77950485925286167/3000000000000000000\\
       28001/20000 & 5331998405564551/60000000000000000\\
       22001/20000 & 183741979280013399/1000000000000000000
 \end{array}
\]

*Proof.* The first pair was obtained in Section 7. We give a sufficient test for the other three and verify it in Section 9. When a box side vanishes the result follows from \(C=1\), so take both sides positive. Write
\[
  \theta=1+m+\epsilon,\quad 0<m<1,\quad \beta=1-m,\quad
  e=(1-f)/\beta,\quad r=(1-h)/\beta,\quad
  \zeta=1-u-v,\quad \Delta=1-\beta(e+r).
\]
Here \(m\) is a new parameter, unrelated to the integer in Lemma 1. We have \(0\le u,v\le1,\ e,r\ge0,\ \zeta,\Delta\ge0\). Consider a continuously differentiable potential \(\Phi(p,u,e)\) on the unit cube with
\[
           \Phi\ge0,\quad\Phi_u\ge0,\quad\Phi_e\le0,\qquad
                   \sigma=\int_0^1\Phi(p,1,0)\,dp .                 \tag{28}
\]
Extend it constantly in \(e\) beyond 1. Denote by \(\Phi_f=-\Phi_e/\beta\) its derivative in the variable \(f\). Primes on symbols below mean exchange of the triples \((p,u,e),(q,v,r)\), so for instance \(\Phi'_h=-\Phi'_r/\beta\).

### 8.1. Corrections with nonnegative integral

At fixed \(x,y\), (22) expresses \(f(p)\) as a positive mixture of \(z=\exp(-(1/p-1)t)\), \(t\ge0\), with total coefficient at most one. Indeed the constant \(P_0\) corresponds to \(t=0\) and the mass bound was proved by imposing the wait at the cut. Add a zero value to complete a probability mixture. Since \(p(1-p)z'=-z\ln z\), concavity and Jensen's inequality give
\[
        0\le p(1-p) f'(p)\le -f(p)\ln f(p)
                     \le (1-f(p))-\tfrac12(1-f(p))^2 .              \tag{29}
\]
In this formula the prime is an ordinary derivative in \(p\). The last inequality follows by integration of \(\ln(1-s)\le-s\). The same statement holds on the other axis.

For each correction take integers \(a\ge0,\ k\ge1\) and one of the functions
\[
           g(e,r)=(1-e-r)_+^k\qquad\text{or}\qquad
           g(e,r)=(1-e/c_0)_+^k,\quad 0<c_0\le1 .
\]
The letter \(k\) in these formulas is an exponent, distinct from \(k(p)\) in (16). Put
\[
 \mathcal H=(1-p)^a\big[(1-(2+a)p)g-e(1-\beta e/2)g_e\big].                 \tag{30}
\]
Along the actual profile \(e(p)\), holding \(q,v,r\) fixed, \(\mathcal H\) bounds from above the derivative of \(p(1-p)^{1+a}g(e(p),r)\). Indeed \(g_e\le0\) and (29) gives \(-p(1-p)e'(p)\le e(1-\beta e/2)\). The primitive vanishes at both ends, so \(\int_0^1 \mathcal H\,dp\ge0\). One may first integrate on compact subintervals of \((0,1)\) and then use boundedness of \(\mathcal H\). At a break of \(g\) use the derivative from the active side. The derivative of an absolutely continuous scalar profile vanishes almost everywhere on any level set, and the extra upper bound in (30) there is nonnegative.

For each correction choose a bounded nonnegative function \(\Gamma_0(q,v,r)\), zero for \(r>1\). It may differ between terms. Multiplication by \(\Gamma_0(q,v,r)/(1-qv)\) is independent of \(p\) at fixed \(q,x,y\). Consequently
\[
        \iint\left(\frac{\mathcal H\Gamma_0(q,v,r)}{1-qv}
                  +\frac{\mathcal H'\Gamma_0(p,u,e)}{1-pu}\right)\,dp\,dq
                       \ge0.                                       \tag{31}
\]
These denominators have bounded reciprocals on the actual fields by (17).

### 8.2. A pointwise sufficient test

We require the following inequality for all \(0<p,q<1\), all \(u,v\ge0\) with \(u+v\le1\), and all \(e,r\ge0\) with \(\beta(e+r)\le1\). Here \(e\) and \(r\) may be greater than 1.
\[
\begin{aligned}
 &\zeta\big[(1-pu)^2\Phi_u+(1-qv)^2\Phi'_v-\beta(1-e-r)+\epsilon\big]\\
 &\quad+\Delta\big[(1-pu)(1-p+pv)\Phi_f
                         +(1-qv)(1-q+qu)\Phi'_h\big]\\
 &\qquad\ge\sum\big[d(1-pu)\mathcal H\Gamma_0(q,v,r)
                           +d(1-qv)\mathcal H'\Gamma_0(p,u,e)\big].
\end{aligned}                                                       \tag{32}
\]
The sum is over the chosen corrections. At \(e+r=1\) for the first type of \(g\), and at \(e=c_0\) for the second, use in (32) the same value of \(\mathcal H\) as in (31), taken from the active side. The analogous convention holds for \(\mathcal H'\). As noted after (30), this value is an upper bound for the derivative almost everywhere, so (31) still holds. To see the implication, divide by \(d(1-pu)(1-qv)\). By (20) the first multiplier becomes \(\mathcal D\), and \(-\beta(1-e-r)+\epsilon=m+\epsilon-\Delta\). The two multipliers of the derivatives in \(f,h\) become \(\Delta b_p,\Delta b_q\), since for example \(b_p=(1-p+pv)/(d(1-qv))\). Integrate in \(p,q\) and use (31). At fixed \(p\) we have \(du/dk=(1-pu)^2\). Thus (20) and (23) give
\[
 \iint\mathcal D(\Delta-m-\epsilon)\,dp\,dq
     \le -\int_0^1\partial_y\Phi(p,u,e)\,dp
         -\int_0^1\partial_x\Phi(q,v,r)\,dq .                       \tag{33}
\]
On the face \(e=1\) we may use the derivative from within the cube for \(\Phi_e\), by the same level-set observation applied on the spatial sections. Likewise for \(r=1\). The derivatives along sections are integrable by (20), (23) and boundedness of the partial derivatives on the cube.

Integrating over \(\mathcal R\), the left side of (33) is \(D_{\rm tot}-(1+m+\epsilon)F\), by (21) and (24). On a vertical section the boundary difference on the right is bounded by \(\int\Phi(p,1,0)\,dp=\sigma\), by (23), (28) and nonnegativity at the other end. The same bound holds on a horizontal section. Thus the right side is at most \(\sigma(A+B)\).

All corrections vanish if \(e>1\) or \(r>1\), and then the left side of (32) is nonnegative by (28) and \(\zeta,\Delta\ge0\). For the first type of \(g\) alone, the same reasoning applies whenever \(e+r>1\). It remains to check the stated parts of the two unit cubes.

## 9. Exact verification of (32)

### 9.1. Data

The data are in the directory `sharper-bounds/certificates/lower` of the repository. Use the three files in order of decreasing \(\theta<2\), `row70.json`, `row40.json`, `row10.json`. In all rows \(\epsilon=1/20000\). For \(m=7/10,2/5,1/10\) the respective values of \(\eta\) are \(1/20000,1/20000,1/2000\). Every number in the files is an integer or a rational string, with finite decimals interpreted exactly.

The potential on the cube is a tensor product spline in the order \(u,e,p\), plus \(\eta\beta(1-e)\). Use open quadratic B-splines with distinct knot lists `ug`, \((i/5)_{i=0}^5\), `pg`. Repeat the two endpoints to multiplicity three in each list. The array `C` of size \(7\times7\times5\) divided by `scale` gives the spline coefficients. To specify the basis, take degree zero indicators of the knot intervals and use the recurrence
\[
 B_{i,j}(z)=\frac{z-t_i}{t_{i+j}-t_i}B_{i,j-1}(z)
       +\frac{t_{i+j+1}-z}{t_{i+j+1}-t_{i+1}}B_{i+1,j-1}(z)
\]
for the padded knots \(t_i\), with zero terms at zero denominators and one-sided endpoint values. The quadratic functions are continuously differentiable at simple interior knots. The recurrence gives nonnegative basis functions and the derivative formula
\[
 B'_{i,j}=\frac{jB_{i,j-1}}{t_{i+j}-t_i}
                  -\frac{jB_{i+1,j-1}}{t_{i+j+1}-t_{i+1}} .
\]
Hence the checks on the control coefficients, nonnegative, nondecreasing in \(u\) and nonincreasing in \(e\), imply (28)'s sign conditions. At \(u=1,e=0\) only the last \(u\)-index and first \(e\)-index contribute. The integral of \(B_{i,2}\) in \(p\) is \((t_{i+3}-t_i)/3\), by integrating the recurrence on its at most three knot intervals. This gives the rational \(\sigma\) in each row after adding \(\eta\beta\).

The field `terms` lists \((a,k,c_0)\), using zero in the last slot for the first type of \(g\). The first row uses
\((0,1,1),(0,2,3/10),(1,2,1)\). Each other row uses
\((0,1,0),(0,2,0),(1,2,0)\).
For each term its \(\Gamma_0\) on the cube has an open quadratic basis on the knots at indices \(0,2,3,5\) of `ug` (indices start at zero), and the linear basis \(1-z,z\) in each of \(e,p\). Each successive block of 20 entries of `G` divided by `scale` specifies the \(5\times2\times2\) coefficients in that order, last index varying fastest. All entries are nonnegative.

The remaining fields are as follows. The entries `m`, `eps`, `eta` and `sigma` give \(m,\epsilon,\eta\) and the value of \(\sigma\) for the row. The entry `M` is the number of knot intervals in \(e\), here 5. The entries `ca`, `cb`, `cp` are the numbers of knot intervals of \(\Gamma_0\) in \(u,e,p\), here 3, 1 and 1, with degrees 2, 1 and 1. The list `sub` gives the number of equal parts into which Section 9.2 divides each main knot interval in \(u,e,p\), here 2 for each.

### 9.2. Reduction to products of Bernstein coefficients

Bisect every knot interval in all three main lists. The break \(3/10\) is a subdivision point. The second-type term with \(k=1\) has \(c_0=1\), so its derivative on the cube is taken from the active side. All other second-type breaks have continuous first derivatives. For the first type, on cells meeting \(e+r<1\) use the polynomial \((1-e-r)^k\) on the whole cell. Values at \(e+r=1\) use the active derivative. It suffices to check these cells because the remaining region was covered after (33). For the second type check the entire pair of cubes subject to \(\zeta\ge0\). On all tested pairs of \(e,r\) cells the program checks \(\beta(e_{\max}+r_{\max})\le1\).

The following formulas give the exact polynomial checked in each cell. Use letters local to this calculation and let
\[
 \begin{array}{ll}
 L=(1-pu)^2\Phi_u-\beta(1/2-e)+\epsilon/2,\\
 N=(1-pu)(1-p)\Phi_f,           & Q_0=(1-pu)p\Phi_f,\\
 F_0=(1-\beta e)N,             & G_0=(1-\beta e)Q_0,\\
 J_0=-\beta N,                 & D_0=-\beta Q_0,\\
 A_0=(1-u)L+F_0,               & B_0=G_0-L .
 \end{array}
\]
One half of the left side of (32) is
\[
        \zeta L+\Delta(N+vQ_0)
            =A_0+v B_0+rJ_0+vrD_0 .                               \tag{34}
\]
Add the exchanged half. For a correction of the first type, expand
\[
                g=\sum_{h=0}^k g_h(e)r^h,\qquad
                g_h=(-1)^h\binom{k}{h}(1-e)^{k-h}.
\]
For the second type take only \(h=0\), with \(g_0=g\). Define \(\mathcal H_h\) by (30) with \(g_h\) and its derivative. Since \(d=p+(1-p)q\), one half of a right-side term is the sum of products
\[
 \underbrace{(1-pu)p_j \mathcal H_h}_{\text{in }u,e,p}
       \ \underbrace{q^j r^h\Gamma_0(q,v,r)}_{\text{in }v,r,q},
               \qquad j=0,1,\quad p_0=p,\quad p_1=1-p .            \tag{35}
\]
Thus there are 6 products per orientation in the first row and 16 in each other row.

On each three-dimensional cell all factors have coordinate degrees at most \((4,3,4)\). In (34), multiplication of the linear \(u\)-derivative by \((1-u)(1-pu)^2\) reaches degree 4 in \(u\), and the quadratic dependence on \(p\) gains at most two powers. The \(e\)-derivative is linear in \(e\) before multiplication by \(1-\beta e\). In (35), \(e(1-\beta e/2)g'_h\) has degree at most \(k+1\le3\), and the degree in \(p\) is at most \(a+3\le4\). The other factor has degree at most \(1+h\le3\) in \(r\). The verifier uses these degrees also for lower-degree terms.

In a coordinate of degree \(n\), rescale the cell to \([0,1]\) and take the basis \(\binom ni z^i(1-z)^{n-i}\). It is nonnegative and sums to one. Invert its evaluation matrix at the \(n+1\) points \(j/n\) with rational arithmetic. The matrix is invertible by polynomial interpolation. Applying this independently in each coordinate gives the Bernstein coefficients exactly. Products on disjoint triples of variables have coefficients equal to the products of the individual coefficients. In particular for \(v,r,vr\) in (34) the coefficients are the corresponding equispaced coordinates and their products, since the basis reproduces linear functions. Nonnegativity of all resulting coefficients proves the polynomial inequality throughout the cell. The evaluation points serve to compute coefficients, so a sign test only at the points would be insufficient.

For pairs of \(u,v\) cells wholly in \(u+v\le1\), check (34) as written. If the cells straddle \(u+v=1\), replace \(\zeta\) in (34) and its exchange by an independent variable \(z\). Check the polynomial twice, at \(z=0\) and at \(z=1-u_{\min}-v_{\min}\). For the first test use \(F_0,G_0\) in place of \(A_0,B_0\). For the second add \(z(L+L')\) to the first result. Affinity in \(z\) proves the desired inequality at \(z=\zeta\) throughout the required part of the cells. Pairs with \(u_{\min}+v_{\min}\ge1\) need no separate test, since their feasible boundary is reached by continuity from \(u+v<1\). The same closure argument applies to the active side of \(e+r=1\).

Endpoint coefficients in one coordinate agree between adjacent cells, by continuity of the polynomial pieces used for the factors. For the joint corrections these are the extended polynomials before imposing the active region. Sharing endpoints leaves \(41,31,25\) coefficient indices for \(u,e,p\), respectively. A shared pair of indices may require both the ordinary and the two crossing tests. For the latter the verifier takes the largest applicable upper value of \(z\), which suffices by the same affinity argument. The region tests on \(u,v\) are independent of those on \(e,r\).

### 9.3. Directed rounding and reproduction

The Python program constructs these tables with integers and fractions. For the final pair loop take a common integer scale \(Q\), a multiple of the product of the common denominators of the \(u\)- and \(e\)-coordinates, rounded down to such a multiple from \(10^{15}\). All coordinates, products \(vr,ue\) and bounds on \(z\) are stored exactly in units of \(1/Q\). Round the seven columns \(A_0,B_0,J_0,D_0,L,F_0,G_0\) down. Their multipliers in the checks are all nonnegative. For each product (35), verify that the second factor has nonnegative Bernstein coefficients. Round the first factor up, then use an upper rounding of the second factor if the rounded first factor is positive and a lower rounding otherwise. This bounds the product from above in either case. Subtracting these products gives lower bounds on the coefficients to be checked.

The C++ loop reads signed 64-bit integers, checks every input magnitude against \(10^{18}\) and evaluates the lower bounds in units of \(1/Q^2\) with signed 128-bit arithmetic. There are at most \(2\cdot16+2\cdot4+2=42\) products of magnitudes at most \(10^{18}\) by \(10^{18}\), and \(42\cdot10^{36}<2^{127}-1\). The two products with the common factor \(z\) may be evaluated after adding their other factors in 128 bits. The loop uses symmetry, checking each unordered pair of triples including the diagonal.

Run `python3 sharper-bounds/certificates/lower/verify.py` from the root directory of the repository, with Python 3.10 or later and a C++17 compiler supporting `__int128`. The default compiler is `c++`, overridable by `CXX`. The program compiles `pairs.cpp` in a temporary directory, tests the three JSON files and evaluates the bound \(0.391426\) of version 2.0.0. Section 10 does not use that evaluation. Only the standard libraries are used. The pair counts before doubling the crossing tests are
\[
 \begin{array}{c|r|r}
 m & \text{ordinary} & \text{crossing}\\ \hline
 7/10&329452500&115622250\\
 2/5 &173928750& 66894750\\
 1/10&148907950& 66894750
 \end{array}
\]
All lower bounds pass. This verifies (32) and finishes the proof of Lemma 6. \(\square\)

## 10. From the mass to the constant

A separator of side \(u\) can pay for two changes of a corridor. We can reduce the scale used to measure the mass, and we can move both walls outwards. This section proves the two additional growth inequalities needed for the latter operation. Together with Lemma 6 they give
\[
                        c>0.39363417438817 .
\]

### 10.1. Moving the gates

For \(b\ge0\), let \(O_bP\) keep the same box and replace
\[
                Y(t)\to X(s+)
       \quad\text{by}\quad
                Y(t-b/2)\to X((s+b/2)+),
\]
with the same convention after interchanging the axes. Delete vacuous gates. The resulting operations compose by addition. A nonvacuous gate implied by the others is dominated by a gate of the same direction with source at least as large and target at most as large. Indeed on a common subdivision implication means precedence, by Section 4. In a chain of dependencies giving that precedence take the first change of axis. The intervening coordinates on either axis can only increase. This dominance is preserved under \(O_b\), so the operation is well defined on corridors.

After deletion of dominated gates call a corridor regular if all gate coordinates are interior and no two coordinates on the same axis coincide. We require this only when both axes have positive length. For regular \(P\) put
\[
           \mathcal B(P)=
        \left.\frac{d}{db}F(O_bP)\right|_{b=0+},
           \qquad I(P)=D_{\rm tot}(P)-F(P).
\]
Here \(F(P)=\ln C(P)\) as in Section 6. The derivative exists by differentiating the densities of the positive gamma shapes at fixed order, as in Section 7.2. Let \(E(P)\) be the sum of the maximum lengths of the four possible runs on the outer sides of the box. Take the four maxima separately over paths in \(P\), for the initial and final runs on each axis.

We will use rows \((m,a,\sigma)\), all entries nonnegative, satisfying
\[
          I(P)\le m F(P)+a\mathcal B(P)+\sigma T+L E(P) .          \tag{G+}
\]
For each row choose \(L\ge0\). This entails no loss since \(E(P)\ge0\). For \(a=0\) omit the derivative and require the inequality for all corridors. Thus each pair of Lemma 6 supplies a row \((\theta-1,0,\sigma)\) with \(L=0\). For \(a>0\) only regular corridors are needed. We prove below that we can also use
\[
       (m,a,\sigma)= (1/5,7/4,0),\qquad (3/10,11/10,0),
                     \qquad L=a .                                \tag{36a}
\]

**Lemma 7 (choice of weights with widening).** Fix \(0<d_0<e_0<1\). On each interval of a finite partition of \([d_0,e_0]\) choose a row satisfying (G+). Define continuous functions \(\rho,W,K\). Up to \(d_0\) let
\[
          \rho(u)=u,\qquad W(u)=u^2/d_0,\qquad K(u)=u/d_0 .
\]
On each open partition interval set
\[
 \rho'=\frac{1}{1+a},\qquad
 W'=(1+m)\frac{W\rho'}{\rho},\qquad
 K'=\left(m+\frac{\sigma}{\ln 2}\right)\frac{W\rho'}{\rho^2}.
\]
Continue the functions constantly after \(e_0\). Then
\[
       c\ge
          \frac{\displaystyle\int_0^{e_0}W(u)\,du+(1-e_0)W(e_0)}
               {K(e_0)} .                                         \tag{36}
\]

*Proof.* Take a tree of visits, as in Section 3, in a box of lengths \(A,B>0\) and semiperimeter \(T=A+B\). The case of a zero length has no branching of positive entropy. Place \(N\) copies in succession, translating the origin of copy \(i+1\) to \((iA,iB)\). Require passage through every such junction by imposing both gates there. Use the product law on the \(N\) copies. At each step perform the pending visit of largest side among the unfinished copies, with a fixed rule for ties. Sides are nonincreasing because the new pending visit in a copy is a descendant of the last. Conditional on the choices made, the law in each copy is its original conditional law there. Indeed the choice of the next copy is determined by the choices already observed. The expected sum of the weighted entropies is therefore \(N\) times the original sum.

Keep the junction gates and add for each option the gates of its comparisons with the other options at that visit. Every resulting corridor \(R\) contains the paths of its descendant leaves. Write
\[
    b(u)=\min(u,e_0)-\rho(u),\qquad Q_u=(O_{b(u)}R)/\rho(u)
                        \quad (u>0),
\]
where division by a number dilates all coordinates by its reciprocal. Thus \(b\ge0\), and \(b'=a\rho'\) on the partition intervals. Choose an integer \(j_0\) with \(j_0\min(A,B)>1\) and take \(N>2j_0\). The junctions of indices \(j_0,N-j_0\) give
\[
                     E(Q_u)\le(2j_0 T+2b(u))/\rho(u).             \tag{36b}
\]
For example, the initial run on \(X\) before dilation is at most \(j_0 A+b/2\), since going farther requires positive progress on \(Y\). The last run on \(X\) is at most this long because reaching \(Y=NB\) requires \(X\ge(N-j_0)A-b/2\). The two other bounds follow by exchange of the axes.

Put \(H=K-W/\rho\) for \(u>0\), with \(H(0)=0\). It vanishes up to \(d_0\) and satisfies \(H'=(\sigma/\ln 2)W\rho'/\rho^2\) on the partition intervals. Define \(J\) to vanish up to \(d_0\), to be constant after \(e_0\), and to be continuous with
\[
                     J'=\frac{L(2j_0T+2)W\rho'}{\rho^2\ln 2}
\]
on the partition intervals. In particular \(J\) is independent of \(N\). Use
\[
           \mathcal P_u(R)=H(u)NT+W(u)\log C(Q_u)+J(u).
\]
By (9) this lies between zero and \(K(e_0)NT+J(e_0)\).

The potential is nondecreasing in \(u\). Up to \(d_0\) this follows from \(I\le F\), which is the first row of Lemma 6, \((\theta,\sigma)=(2,0)\). On a partition interval with \(a>0\), only finitely many values of \(u\) can have a gate coordinate meet a box endpoint or a coordinate of the opposite kind. Coordinates of the same kind move together, and coincident ones can be reduced by dominance. At the other values \(Q_u\) is regular. If \(a=0\), only the scale varies. Between changes of order, differentiation of the positive segment lengths gives
\[
 \mathcal P'_u(R)=
 \frac{W\rho'}{\rho\ln 2}
 \left[mF(Q_u)-I(Q_u)+a\mathcal B(Q_u)+\frac{\sigma NT}{\rho}\right]+J'
 \ \ge\ 0
\]
by (G+) and (36b). Here an increase \(db\) of the opening before dilation opens the dilated corridor by \(db/\rho\).

For continuity at a change of order, couple the gamma durations by addition. A segment of length tending to zero disappears in probability. On deleting these segments from the order induced on the surviving tasks one obtains the limiting order. Indeed a gate that stays effective still gives every required comparison by extending along the two axes. Conversely any comparison between surviving tasks on different axes follows from one change of axis in a dependency chain, as in the dominance argument. A gate that becomes vacuous cannot furnish that change between surviving tasks. Thus the longest chain lengths converge in probability, and (8) gives continuity by uniform integrability, using \(G_P\le\frac12\sum w_i\). This proves the asserted monotonicity on all of \((0,1]\).

For a visit of side \(u\) the two opened gates of each separator in (5) are the opposite gates of the concentric square of side \(u-b(u)\). It is still in the box and its dilated side is at least one. At fixed \(u\), writing \(Q_{u,i}\) for the corresponding child corridors after opening and dilation and \(p_i\) for the conditional probabilities, Jensen's inequality and Lemma 3 give
\[
      -\sum_i p_i\log p_i+\sum_i p_i\log C(Q_{u,i})
           \le\log\sum_i C(Q_{u,i})\le\log C(Q_u).
\]
Hence the potential pays for the weighted choice entropy and the expected child potential. At a child we can decrease the side to its own side, or discard the potential at a leaf. Iteration bounds \(N\) times the original weighted sum by \(K(e_0)NT+J(e_0)\). Divide by \(N\) and let \(N\to\infty\). Apply Lemma 2 to \(W/K(e_0)\) to obtain (36). \(\square\)

### 10.2. The first variation on a staircase

We now prove (36a). Work in a regular corridor. Use the fields and coordinates of Sections 6 and 7, in particular \(d=p+q-pq\) and \(\mathcal D\) from (20). Call \(y=b(x)\) the upper boundary, meaning the one of largest \(y\), and \(x=r(y)\) the right boundary. Here upper and lower refer to the values of the coordinate, irrespective of how the box is drawn. Put
\[
             S_p=\int_0^1\mathcal D\,dq,\qquad
             T_q=\int_0^1\mathcal D\,dp.
\]
We have \(0\le\mathcal D\le1/d\) and
\[
       \int_0^1\frac{dq}{d}=\frac{-\ln p}{1-p},
       \qquad \iint\frac{dp\,dq}{d}=\zeta(2).
\]
In this section an integral over a mark \(p\) or \(q\) has limits 0 and 1 unless stated otherwise.

A gate \(X(c_0)\to Y(t+)\) gives a horizontal upper step \(y=t\) ending at \(x=c_0\). Denote its interval by \(J_t\). The two one-sided rates of increase of \(F\), per unit increase of \(t\) and per unit decrease of \(c_0\), respectively, are
\[
 \begin{aligned}
    &\int_{J_t}\int f(p) S_p\,dp\,dx,\\
    &\int f(p)(c_0,t)\,k(p)(c_0+,t)\,dp .                        \tag{36c}
 \end{aligned}
\]
In the first integral use traces on the step from within the region. In the second the trace of \(f\) is the same from the two sides of the vertical through the corner. Interchange the axes for a gate of the other kind, using \(h,\ell,T_q\) at the right boundary. The sum of all these rates is \(2\mathcal B(P)\), since the individual changes have speed \(1/2\) in the opening and the order is locally fixed.

To prove (36c), make one of the two indicated changes by a small amount \(\delta>0\). Use a tilde for the new fields restricted to the old region. The lower boundary \(l(x)\) and right boundary \(r(y)\) have not moved. Write
\[
             U_p=\widetilde k(p)-k(p),\qquad V_q=\ell(q)-\widetilde\ell(q).
\]
In the old region
\[
 \widetilde{\mathcal D}-\mathcal D
       =-\widetilde b_p U_p+b_q V_q,\qquad
 \widetilde b_p=b_p-V_q .
\]
Here and in the rest of the argument, the section equations for the enlarged region are used only on the part inside the original one. By (20), \(U\) has datum \(\widetilde k\) on the upper boundary and \(V\) has datum zero on the right. Both differences are nonnegative. Indeed the equations along sections, integrated from these boundaries with integrating factors for the diagonal terms, transfer \(V\) to \(U\) with kernel \(b_q\) and \(U\) to \(V\) with kernel \(\widetilde b_p\). These kernels are nonnegative and their integral operators between the two mark spaces \(L^2(0,1)\) have bounded norm. The fields added to the kernels are bounded as in Section 6, and for \(1/d\) one can use Schur's test with weight \(p^{-1/2}\), splitting at \(q=p\) and using \(d\ge\max(p,q)\). On a strip of sufficiently small width in \(x+y\) these integral equations are contractions in the essential spatial supremum of the mark norms. The integrating factors in the direction of integration are at most one. Iteration from zero, starting on the side of largest \(x+y\) and proceeding strip by strip, proves the signs.

The section equations imply
\[
       \partial_y\int U_p\,dp+\partial_x\int V_q\,dq=0.
\]
Let \(c_\delta\) be the integral of the upper datum over \(x,p\). On each horizontal cut the integral of \(U\) over \(x,p\) is at most \(c_\delta\), by integration over the part with larger \(y\). The right flux is zero and the left flux enters with a minus sign. Thus the integral of \(U\) over the whole region and its mark is at most \(T c_\delta\). We have \(c_\delta=O_P(\delta)\). For a decrease of \(c_0\) the datum is bounded and supported in an interval of width \(\delta\). For an increase of \(t\) it is the integral of \(\widetilde S_p\) through a strip of height \(\delta\), by (20).

Also \(\int V_q\,dq=o(1)\) uniformly. Integrating from the right and dropping the diagonal damping bounds this integral at \((x,y)\) by
\[
     \int_x^{r(y)}\int[-\ln p+\widetilde j] U_p(z,y)\,dp\,dz .
\]
On \(p<\sqrt\delta\) use uniform boundedness of \(U\), and on the rest use the horizontal cut bound. These bounds hold with the same constants for small \(\delta\) by (9) and (17). In particular the two parts cost \(O_P(\sqrt\delta(1+|\ln\delta|))\) and \(O_P(c_\delta(1+|\ln\delta|))\), respectively.

The product rule along sections and (23) give
\[
   \partial_y\int f U_p\,dp + \partial_x\int(1-h)V_q\,dq
                       =-\iint\Delta U_p V_q\,dp\,dq .
\]
The right side has spatial integral \(o(\delta)\) by the two preceding estimates. The left input has \(h=1\) and the lower input \(f=1\). On the latter, the integral of \(U\) is exactly \(\widetilde F-F\), by the boundary formula in the proof of Lemma 4. Hence \(\widetilde F-F\) equals the integral of the upper datum times \(f\), up to \(o(\delta)\).

For a decrease of \(c_0\), rescale the affected interval \(c_0-\delta<x<c_0\) to unit length. The new gate is already released throughout this interval, including in the future with the extra \(X\)-duration. The datum tends to \(k(p)(c_0+,t)\). For an increase of \(t\), rescale the new strip instead. There \(\widetilde k\to0\) by (20), and \(\widetilde\ell\) tends to its old trace from \(y<t\). In both orders the extra \(Y\)-duration is put before the residual free \(Y\)-piece, however short that piece is. The wait for \(X(c_0)\) comes after it. Thus the limit of \(\widetilde S_p\) is the stated trace of \(S_p\). These limits follow by coupling the gamma durations by addition, as in Section 6.2. At the corner the past on approaching from the step or from \(x>c_0,\ y=t\) has the same limiting arrivals, since the gate concerns only \(Y\) beyond \(t\). No other gate is incident there, and the two final positive pieces of the past give no tie in the limit. Formula (22) therefore gives the common trace of \(f\). The uniform field bounds and \(\widetilde S_p\le-\ln p/(1-p)\) justify the integrations. This proves (36c).

### 10.3. An energy inequality

In an open rectangle we also need the derivatives in the other direction. Write \(K_p=\partial_x k(p)\) and \(K'_q=\partial_y\ell(q)\), where the prime indicates interchange of the axes. The subscript distinguishes \(K_p\) from the function of the side in Lemma 7. We have
\[
    K_p=\int\left(\frac{k(z)-k(p)}{p-z}+k(p)k(z)\right)dz
        =\int A(p) A(z)\frac{u(z)-u(p)}{p-z}\,dz\ge0 .             \tag{36d}
\]
For the formula, extend the first future \(X\)-task by two independent exponential durations of means \(p,z\). Convolution of their densities gives the ratio \([p A(p)-z A(z)]/(p-z)\) to the original future mass. When applying (19) and differentiating the ratio there is a subtraction of \(A(p)A(z)\). Dividing the difference by \(-pz\) gives the displayed integrand. The sign of the derivative accounts for extending the task backwards. The same domination as in (19) applies to the two consecutive exponentials.

For the inequality, \(u(p)\) is nonincreasing in \(p\). In the equation at the start of the proof of Lemma 4 compare \(p>z\) on the set where \(u(p)>u(z)\). There \(\chi_p\le\chi_z\), and now both factors \(1-u-v\) are nonnegative by that lemma. The positive part of the difference cannot increase on going from the upper boundary towards smaller \(y\), and starts at zero. This also proves monotonicity of \(v\).

The regular derivative in (36d) is \(O_P(1+|\ln p|)\), uniformly up to one-sided traces. Indeed \(|\partial_p k|\le C_P/p\) by (17). For \(p\le1/2\) use
\[
       k(p)=\frac{\mathbb E_{\rm future}(1-\exp(-(1/p-1)S_+))}{1-p}
\]
and \(t e^{-t}\le1\). For \(p\ge1/2\) differentiate the integral in (17) using the uniform first and second moments of the sum of durations under the tilted law. Apply the mean value theorem when \(|z-p|<p/2\), and integrate \(1/|z-p|\) on the rest. In particular (36d) has trace zero on an open horizontal upper step, where \(k=0\).

In the interior put
\[
             M_p=\partial_x k(p)+S_p,\qquad N_q=\partial_y\ell(q)+T_q
\]
as measures, including jumps. The only possible jumps of \(k\) are on \(x=c_0\) at a gate \(X(c_0)\to Y(t+)\), for \(l(c_0)<y<t\). The jump is nonnegative. In the limit from the left the extra \(X\)-duration must finish before the gate releases \(Y\) beyond \(t\). In the limit from the right the gate is already released. Without the extension the limiting future masses agree, and with the extension removing a precedence can only increase the mass. The jump has no effect on the trace of \(\ell\), by (20). A coordinate at which \(X\) is the target of a gate has both sides in the interior only where that gate is already satisfied. The disappearing segment argument in Section 6.2 gives continuity there. On a vertical line carrying a jump of \(k\), the past comparison in (22) gives the same trace of \(f\) from both sides, since the gate has no effect on the past for \(y<t\). Interchange the axes for \(N_q\) and \(h\).

Thus \(M_p\) has regular part \(K_p+S_p\) and on each such vertical segment a line mass with density \(k(p)(c_0+,y)-k(p)(c_0-,y)\) in \(y\). Its final value at \(t\) is \(k(p)(c_0+,t)\), since the trace from the left there is zero. Its initial value is multiplied below by a function vanishing at \(f=1\). The corresponding statements for \(N_q\) hold on horizontal segments.

In the interior the following identities hold as measures,
\[
   \partial_y M_p=\int (b_p M_p-b_q N_q)\,dq,\qquad
   \partial_x N_q=\int (b_q N_q-b_p M_p)\,dp .
\]
Indeed \(M_p=(\partial_x-\partial_y)k(p)\) and \(N_q=(\partial_y-\partial_x)\ell(q)\). Apply the indicated derivatives to (20). The coefficient \(b_p\) has matching traces across each jump of \(k\), and \(b_q\) has matching traces across each jump of \(\ell\). These assertions use the section continuity in (20). There are no products of singular measures. Equivalently one can sum the ordinary equations over open rectangles and retain the line densities just described. Along such a vertical line the density and the trace of \(f\) are absolutely continuous in \(y\), by (20), (23) and passage to one-sided limits with the same integrable bounds. The horizontal statement is identical. In particular crossings of the two kinds of lines produce no point masses.

Put \(P_2(t)=t(1-t)\). The divergence
\[
       \partial_y\int M_p P_2(f)\,dp+
       \partial_x\int N_q P_2(h)\,dq
             =\iint(b_p M_p+b_q N_q)\Delta^2\,dp\,dq
\]
follows from (23) and \(P_2(f)-P_2(h)-P_2'(f)\Delta=\Delta^2\), and its symmetric identity. The product rule applies on the sections and the lines as above. More explicitly, on crossing a horizontal line the trace of \(f\) is continuous and so is \(k\), while \(S_p\) may jump. The jump of \(P_2(f)(K_p+S_p)\) is \(P_2(f)\) times that of \(S_p\), since (36d) has the same trace on both sides. The corresponding rule holds at vertical lines. Thus these products give the same divergence if integrated by summing the rectangles and the line segments separately.

The inputs vanish by \(f=1\) on the lower boundary and \(h=1\) on the left, also at the initial ends of the line masses. At a horizontal upper step the output has density \(S_p P_2(f)\), and the final corner contributes \(k(p)(c_0+,t)P_2(f)\). Both are bounded by the terms in (36c), since \(P_2(f)\le f\). The right boundary is treated symmetrically. The remaining outputs lie on the two outer sides of the box and cost at most \(\zeta(2)\) per unit length. These sides have total length in the region at most \(E(P)\). Discarding nonnegative singular terms in the interior gives
\[
 \begin{aligned}
       \mathcal W(p,q)&=b_p(S_p+K_p)+b_q(T_q+K'_q),\\
       \int_{\mathcal R}\iint \mathcal W\Delta^2\,dp\,dq\,dx\,dy
                     &\le 2\mathcal B(P)+\zeta(2)E(P).              \tag{36e}
 \end{aligned}
\]
All regular integrals are finite by (16), (20), (36d) and the integrability of \(d^{-1}\) times \(1+|\ln p|+|\ln q|\).

### 10.4. The law of the future difference

By (21), (24) and (36e), it suffices to prove at each point in an open rectangle that
\[
      \iint\left[(m-\Delta)\mathcal D+
                       \frac a2\mathcal W\Delta^2\right]dp\,dq\ge0. \tag{36f}
\]
Indeed the resulting boundary coefficient in (G+) is at most \(a\zeta(2)/2\le a\). We first restrict the possible profiles of \(k,\ell\).

**Lemma 7A (a representation by one-dimensional mixtures).** Let \(\alpha=u_0,\ \gamma=v_0=1-\alpha\) at a point in an open rectangle. There are probability measures on \([0,\infty)\) such that \(k,\ell\) are their respective averages of
\[
   k_s(p)=\frac{\alpha}{1-\alpha p}
                \big[1-e^{-s(1/p-\alpha)}\big],\qquad
   \ell_t(q)=\frac{\gamma}{1-\gamma q}
                \big[1-e^{-t(1/q-\gamma)}\big].                   \tag{36g}
\]

*Proof.* The first tasks on the two axes are free. Either can be made longer than the sum of all other durations, so \(0<\alpha,\gamma<1\). We claim that for \(S_+\) of (17) under the tilted future law the function
\[
                          e^{\gamma t}\Pr(S_+>t)
\]
is nonincreasing for \(t\ge0\). Fix the spatial coordinate \(x\) and use \(z=b(x)-y\) on its section, with a dot for differentiation in \(z\). In this proof \(\alpha,\gamma\) vary along the section. For \(\lambda=1/p-1\) set
\[
      L(\lambda)=p k(p)=
                  \int_0^\infty e^{-\lambda t}\Pr(S_+>t)\,dt .
\]
Equations (16), (20) give
\[
 \begin{aligned}
      \dot L &= C_\lambda-H_\lambda L,\\
      C_\lambda&=\int \frac{(1-v(q))B(q)}{1+q\lambda}\,dq,\qquad
      H_\lambda=\int\frac{(\lambda+v(q))B(q)}{1+q\lambda}\,dq
                         =\ln(1+\lambda)+j,\\
      \dot\alpha&=\int\frac{B(q)(\gamma-v(q))}{q}\,dq\ge0 .          \tag{36h}
 \end{aligned}
\]
The sign uses Lemma 4 and \(u(p)\to\alpha\).

Here are details of the last passage to the limit. On each compact subinterval in an open rectangle there are constants \(C,\kappa>0\) with
\[
          |k(p)-\alpha|+|\ell(p)-\gamma|\le C p^\kappa .
\]
Indeed the two maximum chain lengths in the future are maxima of finitely many linear forms. For any pair starting on different axes, the difference contains the first free \(X\)-duration with coefficient of absolute value one. The first free \(Y\)-duration has the opposite coefficient. Their shapes are bounded below on this subinterval. By (9), \(C_+\ge1\) and the tilt is bounded by the exponential of half the sum of durations. After this change of rate the mass in any interval of length \(2r\) for the first duration is \(O(r^\kappa)\) for \(0<r<1\), by the gamma density with shape in a compact subset of \((0,\infty)\). Condition on the remaining variables and sum over pairs. Formula (17), splitting at \(S_+=\sqrt p\) and decreasing \(\kappa\) if necessary, gives the assertion and its symmetric version. In (20) the error from replacing \(u(p)\) by \(\alpha\) in \(1-u(p)-v(q)\) therefore tends to zero after integration, bounded by \(O(p^\kappa(1+|\ln p|))\). The other term is dominated near zero by a constant times \(q^{\kappa-1}\), reducing \(\kappa\) to at most one. Integrating the section equation for \(k\) before passing to the limit proves the last identity of (36h).

The probability \(\alpha\) is continuous across interior horizontal subdivision lines along this section. As in Section 6.2 set the disappearing \(Y\)-piece to zero in the coupled limit. If this piece releases a later \(X\)-task, a chain reaching it through only that vanishing piece is strictly shorter than one reaching it along \(X\), since a positive initial \(X\)-segment remains. It cannot change which axis starts a longest chain. The two remaining free starts have no tie. At the upper boundary the first \(X\)-task is compulsory and \(\alpha\to0\). These arguments concern sections away from the finitely many vertical subdivision lines. The last identity of (36h) thus extends by integration up to the ends of the subintervals, using its nonnegative right side. In particular \(\gamma\) is nonincreasing in \(z\).

Fix the desired endpoint \(z_*\) and put \(\beta=\gamma(z_*)\). For \(0\le z\le z_*\) set \(R_\lambda=\alpha-(\lambda+\beta)L(\lambda)\). By (36h),
\[
 \dot R_\lambda+H_\lambda R_\lambda
   =\int \frac{B(q)}{1+q\lambda}
      \left[\frac{(\gamma-v(q))(1-q)}{q}
                     +(\gamma-\beta)(1-v(q))\right]dq .
\]
The initial value at \(z=0\) is zero. For almost every \(z\) the right side is a Laplace transform of a positive measure, since \(\gamma\ge\beta\) and \(1/(1+q\lambda)\) is the transform of an exponential distribution. Propagation from \(z\) to \(z_*\) multiplies it by
\[
          (1+\lambda)^{-(z_*-z)}
                       \exp\left(-\int_z^{z_*}j\,dz\right),
\]
again the transform of a positive measure by the gamma law. Integration gives a positive measure with transform \(R_\lambda(z_*)\). It is finite by taking \(\lambda\downarrow0\) in \(R_\lambda\).

At the endpoint the transform is also
\[
   \mathbb E_{\rm future}\big[{\bf1}_{S_+>0}e^{-\lambda S_+}\big]
                -\beta\int_0^\infty e^{-\lambda t}\Pr(S_+>t)\,dt .
\]
Uniqueness for Laplace transforms of finite measures gives
\(-d\Pr(S_+>t)-\beta\Pr(S_+>t)\,dt\ge0\) on \((0,\infty)\). This proves the claimed monotonicity. Moreover \(e^{\beta t}\Pr(S_+>t)\to0\). In fact \(S_+\) is bounded by the future completion time, whose exponential moment of order \(\beta<1\) is finite under the tilted law by (8) and homogeneity of that time. The right-continuous function \(e^{\beta t}\Pr(S_+>t)/\alpha(z_*)\) is consequently the survival function of a probability on \([0,\infty)\). Substituting it into \(L(\lambda)\) and integrating first up to a draw \(s\) from this probability yields the formula for \(k_s\). Exchange the axes for \(\ell_t\). \(\square\)

### 10.5. Reduction to two cutoffs

Keep the actual past fields \(f,h\) fixed for now. As a function of \(k\) with \(\ell\) fixed, the expression on the left of (36f) is at most quadratic. For fixed \(q\) put \(d_p=\Delta(p,q)\) and \(B_p^*=(1-p)/d+\ell(q)\). The terms of degree two come from \(b_q T_q\) and \(b_p K_p\). Up to the positive factor \(a/2\), the coefficient of \(k(p)k(z)\) before symmetrization is
\[
                         (B_p^*-B_z^*)d_p^2 .
\]
Indeed \(\mathcal D\) has slope \(-B_z^*\) in \(k(z)\) at the integration mark \(z\) of \(T_q\), and (36d) contains \(k(p)k(z)\). Averaging the coefficients with \(p,z\) interchanged gives a nonpositive number. The function \(B_p^*\) decreases in \(p\) and \(d_p\) increases by (22), with \(d_p\ge0\). In the mixture (36g), \(k_s(p)\) and \(k_s(z)\) are increasing functions of the same \(s\), hence have nonnegative covariance. It follows that (36f) evaluated at the mean profile is at least the mean of its evaluations at \(k_s\). The same proof applies to \(\ell_t\) after this substitution.

For integrability in this argument fix \(0<\alpha<1\). The single-cutoff kernels in (36d) are nonnegative. One direct formula for their integrand, with \(\lambda_p=1/p-\alpha\), is
\[
 \frac{\alpha}{pz}
  \left[\int_0^s e^{-\lambda_p j-\lambda_z(s-j)}\,dj
         +\alpha\int_{\substack{0\le j,l\le s\\j+l\ge s}}
                       e^{-\lambda_p j-\lambda_z l}\,dj\,dl \right].
\]
This follows by substituting \(k_s(p)=(\alpha/p)\int_0^s e^{-\lambda_p j}dj\). The divided difference of the integrals subtracts the triangle \(j+l\le s\) from the product. Since \(\int_0^s e^{-\lambda_p j}dj\le p/\gamma\), the integrand is bounded by \(1/(\gamma\max(p,z))+1/\gamma^2\). The product terms are bounded and the same estimates with the axes exchanged apply to \(\ell_t\). These bounds and (36d) justify the averages and integrations, including for the divided differences after separating off their products.

It therefore suffices to take the two profiles in (36g) at arbitrary \(s,t\). From now on we allow \(\Delta\) to be any measurable function \(\xi:(0,1)^2\to[0,1]\). We do this only after the monotonicity argument. The required test is
\[
       m\iint\mathcal D\ \ge\
           \iint\left(\mathcal D\xi-\frac a2\mathcal W\xi^2\right)
                    \quad(0\le\xi\le1),                           \tag{36i}
\]
with integration in \(p,q\). A sum of pairs \((D_i,W_i)\) satisfying this test also satisfies it, and the second component can always be increased.

### 10.6. Integrated kernels for a single cutoff

Put \(\mu_p=1/p-1,\ x=s\mu_p,\ \eta=s\gamma,\ w=e^{-x}\) and write
\[
           \mathcal E_p=e^{-x-\eta},\qquad
           \mathcal E'_q=e^{-t(\mu_q+\alpha)} .
\]
In this calculation \(g=\int k(p)\,dp\). From (20) and (36g),
\[
 \begin{aligned}
   \mathcal D&=\frac{\alpha\mathcal E_p/d+\gamma\mathcal E'_q b_q}{1-\gamma q},
       &b_p&=\frac{(1-\alpha p)/d-\gamma\mathcal E'_q}{1-\gamma q},\\
   d\mathcal D&=\alpha\mathcal E_p B(q)+\gamma\mathcal E'_q A(p),
       &b_q&=(1-q)/d+k(p).                                      \tag{36j}
 \end{aligned}
\]
In particular the two terms in the first expression for \(\mathcal D\) are nonnegative. The upper bound \(d\mathcal D\le1\) follows directly from (20).

Use the functions
\[
 \begin{aligned}
     P_1(v)&=\int_0^\infty \frac{e^{-v y}}{1+y}\,dy
                                =e^v E_1(v),\qquad
     E_1(v)=\int_v^\infty e^{-y}\frac{dy}{y},\\
     C_1(v)&=\int_0^1 e^{-vz}\,dz,\qquad
     G_1(v)=\int_0^1\frac{1-e^{-vz}}{z}\,dz,\\
     L_1(v)&=\int_0^1\frac{e^{-v(1-z)}-e^{-v}}{z}\,dz .
 \end{aligned}
\]
Here \(v>0\) for the first line. The other functions are defined also at zero. For \(v>0\) we have \(G_1(v)=\ln v+\gamma_{\rm E}+E_1(v)\), by differentiation, with \(\gamma_{\rm E}=G_1(1)-E_1(1)\). Also \(G_1'=C_1\ge1/(1+v)\), so \(G_1(v)\ge\ln(1+v)\).

For \(s>0\) and \(0<\gamma<1\),
\[
 \begin{aligned}
    g&=-\ln\gamma-e^{-\eta}\big[P_1(\eta)-P_1(s)\big]
       =\ln s+\gamma_{\rm E}-G_1(\eta)+e^{-\eta}P_1(s),\\
    K_p&=\frac{\alpha e^{-\eta}}{1-\alpha p}
       \left[L_1(x)+wG_1(\eta)+(1-\mathcal E_p)P_1(s)\right].
                                                                  \tag{36k}
 \end{aligned}
\]
The first formula follows on substituting \(y=\mu_p\). With \(y\) increasing, \(k(p)|dp|=(1-e^{-s(y+\gamma)})[(y+\gamma)^{-1}-(y+1)^{-1}]\,dy\).

For the second formula write
\[
              \mathfrak D h(p)=\int\frac{h(p)-h(z)}{p-z}\,dz,
              \qquad h_s(p)=e^{-s\mu_p}.
\]
Substitution of \(v=s\mu_z\) gives
\[
   \mathfrak D h_s(p)
      =\int_0^\infty(e^{-x}-e^{-v})
                    \left(\frac1{v-x}-\frac1{v+s}\right)dv
      =L_1(x)+w(\ln s+\gamma_{\rm E})+P_1(s).
\]
Indeed subtract \(w(1-e^{-v})/v\) from \((w-e^{-v})/(v-x)\). The remainder is
\(\int_0^1(e^{-x(1-z)}-e^{-x})e^{-vz}\,dz\), nonnegative with integral \(L_1(x)\) in \(v\). The integral of \((1-e^{-v})/v-1/(v+s)\) is \(\ln s+\gamma_{\rm E}\) by the formula for \(G_1\). Finally substitution of \(k(p)=\alpha(1-\mathcal E_p)/(1-\alpha p)\) in (36d) gives
\[
       (1-\alpha p)K_p
                =\alpha\left[\mathfrak D\mathcal E(p)-\mathcal E_p g\right].
\]
This proves (36k). There is an identical formula for \(K'_q\) on exchanging the axes. For \(\gamma=0\) and finite \(s>0\) use the second expression for \(g\) and the displayed expression for \(K_p\), by continuity at each \(0<p<1\). Indeed \(k_s(z)\) is bounded by \(2\max(1,s)\) for all \(z\) by splitting at \(1/2\), and is uniformly smooth near a fixed interior mark, so one can pass to the limit in (36d). At \(s=0\) take \(k=K_p=0\). For \(s=\infty\) and \(\gamma>0\) take \(k(p)=\alpha/(1-\alpha p)\) and \(K_p=0\), directly from (36d).

### 10.7. Reduction to bounded parameters

For the estimates in this subsection assume \(m,a>0\) and \(2ma\ge33/50\). For a pair \((D_i,W_i)\) in (36i) with \(D_i\ge0\), it suffices to have \(W_i\ge D_i/(2ma)\). Indeed the right-hand integrand is at most \(D_i(\xi-\xi^2/(4m))\le mD_i\).

**Small \(\gamma\) and large \(s\).** Suppose \(0\le\gamma\le1/16,\ 24\le s<\infty\), with arbitrary \(t\) (including \(t=\infty\)). At a fixed \(q\) denote integration in \(p\) by angle brackets. Set
\[
            u_*=1/s,\qquad C=\langle b_q\rangle=g-\ln q .
\]
Discard \(b_p S_p\) and \(b_q K'_q\) from \(\mathcal W\). By (36j) the remaining terms \(b_qT_q+b_pK_p\) and the full \(\mathcal D\) split as follows,
\[
 \begin{aligned}
     D_1&=\frac{\alpha\mathcal E_p}{d(1-\gamma q)},&
     W_1&=b_q\langle D_1\rangle+\frac{(1-\alpha p)K_p}{d(1-\gamma q)},\\
     D_2&=\frac{\gamma\mathcal E'_q b_q}{1-\gamma q},&
     W_2&=\frac{\gamma\mathcal E'_q}{1-\gamma q}(C b_q-K_p).
 \end{aligned}
\]
First \(K_p\le(1+u_*)k(p)\). In fact
\[
    L_1(x)+wG_1(\eta)
       =\int_0^1 e^{-x(1-z)}
                 \frac{1-e^{-(x+\eta)z}}{z}\,dz
       \le(x+\eta)C_1(x).
\]
Use \(C_1(x+\eta)\ge e^{-\eta}C_1(x)\) and \(P_1(s)\le1/s\) in (36k). Also \(g\) increases with both \(\alpha\) and \(s\) by (36g). Evaluation at \(\alpha=15/16,\ s=24\) gives
\[
       C\ge g\ge\ln16-E_1(3/2)
          \ge\ln16-\frac{e^{-3/2}}{3/2}>\frac{13}{5}>
                                 \frac{25}{24}+\frac{50}{33}.
\]
Thus \(W_2\ge(C-1-u_*)D_2\ge D_2/(2ma)\).

For the first pair, use \(p=1/(1+u_*x)\) and put
\[
  \pi_q(x)=\frac{1}{(1+u_*x)(1+u_* qx)},\qquad
  R=\int_0^\infty e^{-x}\pi_q(x)\,dx,\qquad
  M=\frac{u_*\alpha e^{-\eta}}{1-\gamma q}.
\]
We have \(1\ge R\ge(1+u_*)^{-2}\) by Jensen's inequality applied to \((1+u_*x)^{-2}\) under the exponential law. Now \(D_1|dp|=M w\pi_q(x)\,dx\) and \(b_q|dp|\ge k(p)|dp|=\alpha C_1(x+\eta)\,dx/(1+u_*x)\). Hence (36k) yields
\[
 \begin{aligned}
    W_1|dp|&\ge M\pi_q(x)\alpha R
            \left[C_1(x+\eta)+L_1(x)+wG_1(\eta)\right]dx\\
            &\ge M\pi_q(x)\alpha R w(1+3x/2)\,dx .
 \end{aligned}
\]
To see the last step, \(e^x C_1(x+\eta)+G_1(\eta)\) is the integral over \(0<z<1\) of a convex combination of \(e^{x(1-z)}\) and \(1/z\), with weights \(e^{-\eta z},1-e^{-\eta z}\). Both functions are at least \(1+\min(x,1)(1-z)\). Also
\[
        e^x L_1(x)=\sum_{n\ge1}\frac{x^n}{n\,n!}\ge x+x^2/4 .
\]
For \(x\ge1\) use \(1/2+x^2/4\ge x/2\).

Maximization in \(\xi\) now gives
\[
  \left\langle D_1\xi-\frac a2 W_1\xi^2\right\rangle
       \le \frac{M}{2a\alpha R}
             \int_0^\infty\frac{e^{-x}}{1+3x/2}\,dx
       \le mMR=m\langle D_1\rangle .
\]
Indeed the integral is less than \(523/1000\). Its integrand is convex, so the trapezoidal rule with step \(1/8\) bounds the integral from above. With \(v=883/1000>e^{-1/8}\) the rational comparison is
\[
      \frac18\left(\frac12+\sum_{j=1}^{64}\frac{v^j}{1+3j/16}
                         +\frac{v^{65}}{1-v}\right)<\frac{523}{1000}.
\]
On the other hand \(2ma\alpha R^2\ge(33/50)(15/16)(24/25)^4>523/1000\). This proves (36i) in the stated range.

**Large products.** If \(\eta=s\gamma\ge4\), use a star for the quantities with \(s=\infty\) and \(t\) unchanged. Then \(b_p=b_p^*\), \(b_q\ge(1-e^{-4})b_q^*\) and
\[
     \mathcal D-\mathcal D^*
          =\frac{b_p\alpha\mathcal E_p}{1-\alpha p}\ge0,
       \qquad b_p K_p\ge G_1(\eta)(\mathcal D-\mathcal D^*) .
\]
The two relations follow from (20) and (36k), respectively. Thus
\[
       \mathcal W\ge(49/50)\mathcal W^*
                       +G_1(4)(\mathcal D-\mathcal D^*) .
\]
The difference is covered by the pointwise condition, since
\((49/50)G_1(4)\ge(49/50)\ln5>50/33\). It suffices to check (36i) on the face \(s=\infty\) with \(a\) replaced by \(49a/50\). If also \(t\alpha\ge4\), the same argument on that face gives \(\mathcal W^*\ge G_1(4)\mathcal D^*\), since the profile with both cutoffs infinite has zero density. The argument for \(t\alpha\ge4\) alone is symmetric.

**Remaining domains.** Choose \(\alpha\ge1/2\) by symmetry. For \(\gamma\le1/16\) we can first discard \(s\ge24\). For \(\gamma\ge1/16\), \(s\gamma\le4\) implies \(s\le64\), and in both cases \(t\alpha\le4\) implies \(t\le8\). The checks we use are the following.

* In the box \(0\le\gamma\le1/2,\ 0\le\sqrt s\le8,\ 0\le\sqrt t\le3\), use (36i) with the original \(a\). One may omit any subbox entirely in one of the three regions \(\{\gamma\le1/16,\ s\ge24\},\ \{s\gamma\ge4\},\ \{t\alpha\ge4\}\).
* On the face \(0\le\gamma\le15/16,\ 0\le\sqrt s\le8,\ t=\infty\), use (36i) with \(49a/50\). One may omit \(s\gamma\ge4\) by the pointwise estimate just proved.

This one face suffices because when \(s\) is replaced by infinity outside the first discarded region we have \(\gamma\ge1/16\). Exchanging axes then gives a point of the displayed face whenever \(t\alpha\le4\). When \(t\) is replaced by infinity, the first discarded region has already been treated for every \(t\). We include \(\gamma=0\) in the numerical checks for convenience.

### 10.8. Bounds on a full cell of marks

Use the measure \(dp\,dq/d\) and put \(\varrho=d\mathcal D,\ \omega=d\mathcal W\). For each closed parameter box \([\gamma_0,\gamma_1]\times[s_0,s_1]\times[t_0,t_1]\) let \(\alpha_0=1-\gamma_1,\ \alpha_1=1-\gamma_0\). Partition each mark interval \([0,1]\) and take a cell \(i,j\) with marks in \([p_0,p_1]\times[q_0,q_1]\). We give bounds \(\varrho^-\le\varrho\le\varrho^+\) and \(0\le\omega^-\le\omega\) valid for every parameter in the box and all interior marks in the cell. The bounds are uniform up to the edges. The fields themselves need only be defined almost everywhere for integration. At zero marks we use the one-sided conventions below for the factors in the bounds. On the face use \(\mathcal E'_q=0,\ B(q)=1/(1-\gamma q),\ v(q)=\gamma,\ K'_q=0\) in all the rules below.

**Density.** The function \(\varrho\) decreases with \(s,t\) by (20). After fixing \(s,t\), bound the two terms in its formula in (36j) separately. The first decreases with \(\gamma\), since \(\mathcal E_p\) decreases and
\[
           \alpha B(q)=\frac{1-\gamma}{1-\gamma q}
                              (1-\gamma q\mathcal E'_q)
\]
is a product of two nonnegative decreasing factors. The second increases by symmetry. Both terms increase with both marks. Indeed \(\mathcal E_p\) increases with \(p\), as does \(A(p)=1+pk(p)\) by the integral representation in Section 10.5. Thus for \(\varrho^-\) take \(s_1,t_1,p_0,q_0\) in both terms and use \(\gamma_1\) in the first and \(\gamma_0\) in the second. For \(\varrho^+\) reverse every choice and cap the result at one. Use the same rule with the second term zero on the face.

**Integrals.** With cell indices on the bounds, put
\[
   S_i^-=\sum_j\varrho^-_{ij} H_1(p_1;q_0,q_1),\qquad
   H_1(y;l,r)=\int_l^r\frac{dz}{y+z-yz}
      =\frac{1}{1-y}\ln\frac{y+r-yr}{y+l-yl}.
\]
Take \(H_1(1;l,r)=r-l\). Then \(S_i^-\le S_p\) throughout interval \(i\), since the denominator increases in \(p\). Define \(T_j^-\) symmetrically.

**Other derivatives.** Let \(x_0=s_0\mu_{p_1},\ x_1=s_1\mu_{p_0},\ \eta_0=s_0\gamma_0,\ \eta_1=s_1\gamma_1\). For \(s_1>0\) take
\[
 K_i^-=\frac{\alpha_0 e^{-\eta_1}}{1-\alpha_0p_0}
    \left[\min\{L_1(x_0),L_1(x_1)\}
          +e^{-x_1}\ln(1+\eta_0)
          +(1-e^{-x_0-\eta_0})P_1^-(s_1)\right] .                 \tag{36l}
\]
This bounds \(K_p\) from below by (36k). In fact \(L_1'=C_1-L_1\), whence \((e^xL_1'(x))'=e^x C_1'(x)\le0\), so the minimum is at an endpoint. Use zero as a lower bound at an infinite endpoint. This is valid for an unbounded interval because \(L_1\ge0\). The series in Section 10.7 gives lower bounds at all finite endpoints. For \(P_1^-(s_1)\) use any nonnegative lower bound on
\[
       P_1(s_1)=\int_0^1 e^{-s_1\mu_z}\,\frac{dz}{z}.
\]
We use the sum of \(e^{-s_1\mu_l}\ln(r/l)\) over the intervals \([l,r]\) of a partition with \(l>0\), omitting the interval starting at zero. Take \(K_i^-=0\) if \(s_1=0\). Exchange the axes to get \(K_j^{\prime-}\) for a finite second cutoff.

**Energy.** We have \(d b_p=B(q)(1-p+p v(q))\), and similarly for \(d b_q\). The functions \(A,u\) increase with both \(\alpha\) and \(s\). Also \(u\) decreases in \(p\) by the nonnegative integrand in Section 10.5 and the second identity of (36d). For \(A_i^-\) take \(\alpha_0,s_0,p_0\), and for \(u_i^-\) take \(\alpha_0,s_0,p_1\). Make the symmetric choices for \(B_j^-,v_j^-\). We may use
\[
 \omega^-_{ij}=
    B_j^-(1-p_1+p_1 v_j^-)(S_i^-+K_i^-)
      +A_i^-(1-q_1+q_1 u_i^-)(T_j^-+K_j^{\prime-}).               \tag{36m}
\]
All endpoint rules apply separately at each fixed cutoff. At \(p=0\) take \(A=1,\ \mathcal E_p=0\) for \(s>0\), and \(A=\mathcal E_p=1\) for \(s=0\). At \(p=\alpha=1\) take \(k=s,\ A=1+s\) for finite \(s\). The denominator in (36l) uses \(p_0<1\). The mass \(\gamma\) on the axis with infinite cutoff is bounded away from one on the face. These conventions do not use joint continuity at a zero mark and a zero cutoff.

**Cell test.** Put
\[
  \Phi_a(r,z)=\max_{0\le h\le1}(rh-azh^2/2)
     =\begin{cases}
           r-az/2 & r\ge az,\\
           r^2/(2az)& r<az .
       \end{cases}
\]
The lower bound for the cell integrand in the measure \(dp\,dq/d\) is
\[
          \min_{r\in\{\varrho^-_{ij},\varrho^+_{ij}\}}
                  \left[m r-\Phi_a(r,\omega^-_{ij})\right].        \tag{36n}
\]
Indeed this function of \(r\) is concave as an infimum of affine functions, and it increases in the energy bound. On the face use the reduced \(a\). Multiply (36n) by the cell mass, using a lower bound on the mass if (36n) is nonnegative and an upper bound otherwise. Require the sum over all cells to be nonnegative for each row.

The cell mass is the mixed difference at the four corners of
\[
         \operatorname{Li}_2((1-p)(1-q)),\qquad
         \operatorname{Li}_2(x)=\sum_{n\ge1}\frac{x^n}{n^2}.
\]
Its mixed derivative in the open square is \(1/d\). Continuity of the series on the closed interval and integrability of \(1/d\) justify the formula also in the corner cell containing \((0,0)\). This integrates a bound on the entire cell, with no error term depending on variation between nodes.

### 10.9. The finite check

The input `sharper-bounds/certificates/widening/data.json` has SHA-256 digest
`a5505e28f24a3908785cd07ecda6842080eae1097a78ee4869edad64acaa01af`.
It contains two subdivision trees. The following instructions specify the check independently of the program used to find the subdivisions.

1. Require exactly four keys. The value of `rows` is `[[1,5,7,4],[3,10,11,10]]`, giving the numerators and denominators of \(m,a\) in order. The value of `face_factor` is `[49,50]`. Read the strings `face` and `box` on the corresponding domains at the end of Section 10.7.
2. Use integer coordinates in units of \(2^{-16}\) for \(\gamma,\sqrt s,\sqrt t\), omitting the third coordinate on the face. The trees are in preorder. An `X`, `Y` or `Z` splits the first, second or third coordinate, respectively, at the floor of the mean of its integer endpoints. Require an interior split and read the lower and then the upper child, including the split point in both. Square the cutoff coordinates to get the intervals for \(s,t\).
3. A period is a leaf covered by one of the analytic omissions in Section 10.7. Test the stated inequalities over the entire leaf, using the least product for a lower bound on a product. In particular on the face the only permissible omission is \(s_0\gamma_0\ge4\).
4. The letters `a` through `o` are leaves to check by Section 10.8. In order their numbers of intervals on **each** mark axis are
\[
           12,16,24,32,48,64,96,128,160,192,256,320,384,512,768 .
\]
For \(n\) intervals take nodes
\[
    z_i=2^{-26}\left\lfloor
                     2^{26}\frac{i^2(3n-2i)}{n^3}
                     \right\rfloor,\qquad 0\le i\le n .
\]
Use the same formula with \(n=256\) for the lower sum for \(P_1\) in (36l). For a finite endpoint \(x<18\) use the terms \(1\) through \(26\) of the series for \(L_1(x)\), with the factor \(e^{-x}\). Use zero as a lower bound when \(x\ge18\). Cap each of \(S_i^-+K_i^-\) and \(T_j^-+K_j^{\prime-}\) at \(48\) before (36m).
5. Reject any other character, a missing child or an unconsumed suffix. Require (36n) summed with the indicated masses to pass for both rows at every numerical leaf.

**Arithmetic details.** Any sufficiently accurate outward intervals in these tests suffice. Here are bounds and precisions for an integer implementation. A scale \(S\) means that an integer \(j\) represents \(j/S\). Use \(S=2^{58}\) for elementary functions. Round endpoints outwards, with nonnegative lower bounds throughout the computation of the fields and masses.

* For \(e^{-x}\) use \([0,1/S]\) if \(x\ge64\) and exact one at zero. Otherwise enclose \(y=x/128\). Starting with \([0,1]\), replace the interval \(J\) by \(1-yJ/j\) for \(j=16,15,\ldots,1\), then square seven times. The initial interval contains the nested remainder factor by the alternating series for \(0\le y\le1/2\).
* For a rational \(x\ge1\) write \(x=2^k v,\ 1\le v\le2\). Compute \(\ln v\) and \(\ln2\) by \(2\sum_{j=1,3,\ldots,43}z^j/j\) with \(z=(v-1)/(v+1)\), using \(v=2\) for \(\ln2\). Round \(z\), its square, the products giving successive odd powers and the divisions down. Add \(256/S\) per logarithm for an upper bound before combining by \(\ln x=k\ln2+\ln v\). Indeed \(z\le1/3\), the error of the square in units of \(1/S\) is at most \(5/3\), and the power errors satisfy \(e_{j+2}\le e_j/9+1+5/9\), hence are at most two units. Rounding each division costs at most one more unit, and \(2(1/3)^{45}/(45(1-1/9))<1/S\) bounds the tail.
* For \(\operatorname{Li}_2(x)\) with \(0\le x\le1/2\), the arguments have denominator dividing \(2^{52}\). Start with the exact argument and take 58 terms, rounding the power products and the divisions down. Add \(192/S\) for an upper bound. The power error is at most two units since \(x\le1/2\), and the tail is at most \(2^{-58}/59^2\). For larger \(x<1\) use
\[
 \operatorname{Li}_2(x)=\operatorname{Li}_2(1)-\operatorname{Li}_2(1-x)
                          -\ln x\ln(1-x),\qquad
 \operatorname{Li}_2(1)=2\operatorname{Li}_2(1/2)+\ln^2 2 .
\]
The first identity follows by differentiation and the limit at zero, and gives the second at \(1/2\). Evaluate the product of logarithms using the two reciprocals.

Round the mixed differences for masses outwards at scale \(2^{46}\) and \(H_1\) down at scale \(2^{32}\). The remaining double sums can use \(Q=2^{25}\) as follows.

* Form \(\mathcal E_p\) as the product of exponentials in \(x,\eta\) at scale \(S\). Keep the lower sums for \(L_1,P_1\) at that scale. Round the factors \(\alpha\mathcal E_p,A(p),u(p),K_i^-\) and their counterparts on the other axis in the required directions at scale \(Q\). For \(A,u\) one may use
\[
        A=1+\frac{\alpha p(1-\mathcal E_p)}{1-\alpha p},
       \qquad u=\frac{\alpha(1-\mathcal E_p)}{1-\alpha p\mathcal E_p}
\]
with a larger exponential for a lower bound, using Section 10.8 at the exceptional endpoints.
* For \(\varrho^\pm\) add the two products before rounding at scale \(Q\). For \(S_i^-,T_j^-\) sum the products of \(\varrho^-\) with the appropriate \(H_1\) before rounding down. In (36m) form the lower bounds on \(A_i^-u_i^-, B_j^-v_j^-\) and on the two products of the capped sum with \(1-p_1,p_1\), and similarly on the other axis, rounding each down at scale \(Q\). Then sum the four products of these factors with their partners, rounding down once more after addition.
* For (36n) round \(mr\) down. In the first branch add \(az/2\) rounded down and subtract \(r\), and in the second subtract \(r^2/(2az)\) rounded up. Take the smaller result for the two endpoints. The final products with the mass bounds and their sums are exact integers at scale \(2^{46}Q\).

For clarity about integer ranges, one may use arbitrary precision throughout. The supplied checker uses 128-bit products for the elementary functions and the field bounds. Before multiplication by \(S\), the numerator for an exponential is at most \(2^{64}\). The unreduced integer products for the field \(u\) require at most the factors \(2^{16},2^{26},2^{58},2^{25}\) multiplied together. The checker tests that the bounds for \(A,B\) do not exceed \(66\), that the lower bounds for \(u,v\) do not exceed one, and that the row sums for \(H_1\) are less than \(20\). Thus the numerator for (36m) is at most \(4\cdot48\cdot66 Q^2<2^{64}\), and accumulation for \(S_i^-,T_j^-\) fits since \(20\cdot2^{32}Q<2^{64}\). For \(a=a_n/a_d\) the quadratic branch uses at most \(500 Q^2+2\cdot539\cdot12672 Q\) in the numerator including upward rounding. The signed sums with the cell masses use 128 bits. The sum of the upper mass bounds is below two, even allowing the outward rounding errors at all four corners of all \(768^2\) cells.

Run `python3 -I -B sharper-bounds/certificates/widening/verify.py` with `check.cpp` and `data.json` in the same directory. This uses a C++17 compiler supporting `__int128`. The totals are

| Domain | Numerical leaves | Analytic leaves | Mark cells | Lower margin in units of \(1/Q\) |
| --- | ---: | ---: | ---: | ---: |
| Face | 2687 | 74 | 27650304 | 779 |
| Box | 14030 | 225 | 175669568 | 802 |

For each numerical leaf the last column uses the smaller lower sum for the two rows divided by the upper sum for \(\iint\mathcal D\), rounded down in the stated units, then minimized over the leaves. Only the signs of the sums are needed. This finishes (36i), hence (36f) and the two rows (36a).

### 10.10. Evaluation of the weights

Use the following six successive values of \(\rho\) at the partition points in Lemma 7, starting with \(d_0\),
\[
       10^{-7}(3841657,\ 5891225,\ 7143740,\ 7733746,\ 7924268,\ 8315995).
\]
Use the three nonzero-\(\sigma\) rows of Lemma 6, in their displayed order, with \(m=\theta-1,\ a=0\). Then use (36a) with \(m=3/10\) followed by \(m=1/5\). For each interval with endpoints \(x,y\) in the \(\rho\) coordinate put \(v=y/x,\ R=v^m\) and let \(w\) be the value of \(W\) at its start. Write \(H=K-W/\rho\) and \(I_W(u)=\int_0^u W(z)\,dz\). Initially
\[
        u=d_0,\qquad W=d_0,\qquad I_W=d_0^2/3,\qquad H=0 .
\]
Integration of the differential equations in Lemma 7 gives the increments and new weight
\[
   \begin{aligned}
       \Delta u&=(1+a)(y-x),&
       \Delta I_W&=(1+a)wx\,\frac{v^2 R-1}{2+m},\\
       \Delta H&=\frac{\sigma w(R-1)}{mx\ln 2},&
       W_{\rm new}&=wvR .
   \end{aligned}
\]
The final value of \(u\) is \(e_0=184221829/200000000<1\). With \(D=10^{17}\) the five enclosures \(k/D\le R\le(k+1)/D\) in order use the integers
\[
 \begin{array}{r}
      134893244510558085\\
      108017021570594150\\
      100797126070416487\\
      100732769680814531\\
      100969687680837180 .
 \end{array}
\]
For \(m=i/j\), verify \((k/D)^j\le v^i\le((k+1)/D)^j\) by integer comparisons. For \(\ln 2\) take the lower bound \(2\sum_{n=0}^{23}((2n+1)3^{2n+1})^{-1}\). Propagate both endpoints of \(W\), using the lower endpoints for \(I_W\) and the upper ones for \(H\). In (36) take a lower bound for \(I_W+(1-e_0)W\) and an upper bound for \(H+W/\rho\), all at the last point. The rational check `python3 -I -B sharper-bounds/certificates/widening/evaluate.py` gives \(39363417438817179\) upon multiplying this lower quotient by \(10^{17}\) and rounding down. Thus
\[
                 c\ge0.39363417438817179>0.39363417438817 ,
\]
which proves Theorem 1. \(\square\)

# Part II. The upper bound

We now prove Theorem 2. Notation is independent of Part I.

The construction uses monotone paths. A binary decision tells us that the path goes to one side or the other of a square. We can make such a decision without specifying where the path crosses the diagonal of the square. A second source of flexibility is to let the duration and possible heights of a step depend on earlier decisions. In the data the duration can vary between visible states. Section 14 also allows the duration to depend on the chosen label within a state and gives a common test time in that generality.

## 11. Words, paths and chain counts

A path of duration \(D\) and final height \(P\) has coordinates
\[
                (X(t),Y(t))=(X(t),t-X(t)),\qquad 0\le t\le D.
\]
Both coordinates are nondecreasing. The endpoints are \((0,0)\) and \((P,D-P)\). A finite binary decision tree selects a path at each leaf. At a node of **margin** \(s>0\) there is one test time \(t\) for which every completion in branch 1 has \(X(t)\) at least \(s\) larger than every completion in branch 0. We can exchange the branch names to give this orientation.

A block has common \(D,P\) for its paths. Its decisions are taken in successive **reads** of nonincreasing margin. At a read, after every allowed history of earlier reads, there are exactly \(2^m\) outcomes for a fixed integer \(m\ge0\). Call \(m\) the number of message bits. The binary tree for these outcomes need not be balanced. Several blocks are independent. We may merge their reads by decreasing margin, preserving the local order at ties.

**Lemma 8.** Suppose the chosen blocks have \(L\) message bits in total and \(B\) binary decision nodes in total. Suppose also that, for each margin \(s\), the number of message bits in reads of margin at most \(s\) is at most \(As\). Then there is a set of \(2^L\) points in general position with at most
\[
             1+2^{\,2L+2B+A\sum D}
\]
convex subsets. The sum is over the blocks.

*Proof.* Write one physical bit per decision node, using 0 at nodes not visited. Arrange these bits by reads, ancestors first within a read. For two distinct messages, the first unequal bit comes from a node visited by both. Indeed, to disagree on whether a node is visited they must already have separated at an ancestor. In particular all reads preceding a first difference agree, so once one endpoint and the differing position of margin \(s\) are specified there are at most \(2^{As}\) choices of the other endpoint.

Assign distinct real numbers \(\sigma_i\) to the physical positions. Give each block its own disjoint interval of these numbers and order the numbers there by increasing test time, breaking ties arbitrarily. Map a physical word \(u\) to
\[
                   \sum_{i=1}^{B} u_i\epsilon^i(1,\sigma_i).
\]
When \(\epsilon>0\) is small, horizontal order is lexicographic. A chord whose first difference is at \(i\) has slope tending to \(\sigma_i\). All comparisons between different limiting slopes hold simultaneously for small enough \(\epsilon\), by finiteness. In a horizontally increasing triple the two successive first differences have distinct positions. Otherwise the middle bit would have to be both 0 and 1. This gives general position.

Traverse a lower convex chain (cup) from left to right and an upper convex chain (cap) from right to left. In either traversal successive first differences increase in the order of the \(\sigma_i\). Thus the edges assigned to each block occur consecutively, in nondecreasing test time. On a cup follow \(X(t)\) on the current vertex and switch vertices at each assigned edge. The first unequal bit changes from 0 to 1, so at the switch \(X\) increases by at least the margin. Between switches it cannot decrease. Hence the margins sum to at most \(P\). On a reversed cap use \(Y(t)\), which increases at a switch from 1 to 0. This gives the bound \(D-P\).

For each chain its starting vertex and the increasing list of differing positions have at most \(2^L2^B\) possibilities. Given the lists, multiply the bounds on the choices of successive endpoints. For a cup and cap together the exponent is at most \(A\sum D\) in addition to the costs of both lists and starting vertices. Every nonempty convex subset is the union of such a pair, allowing chains of one vertex. This proves the lemma. \(\square\)

## 12. Scheduling by cumulative rates

A **phase** with top margin \(R\in\mathbb N\) supplies a vector \(e_1,\ldots,e_R\ge0\) if for every \(\eta>0\) there is a finite block of duration \(D>0\) with integer margins \(1,\ldots,R\) such that
\[
      \frac R D\sum_{j=h}^R m_j \ \ge\ \sum_{j=h}^R e_j-\eta
                     \qquad(1\le h\le R),                         \tag{37}
\]
where \(m_j\) is the total number of message bits at margin \(j\). Unused margins contribute zero. A larger margin is always useful. In particular the inequalities in (37) do not require a separate lower bound on each difference of consecutive tails.

Each entry of a finite schedule gives a phase, an interval \([a,b]\subset[0,1]\) of positive length and a density \(\rho>0\). Define a measure \(\nu\) by giving each \(t\in[a,b]\) the contributions \(\rho e_j\,dt\) at margins \(tj/R\), for all \(j\) in that phase. Write \(F(s)=\nu([0,s])\).

**Lemma 9.** If \(F(s)\le s\) for \(0\le s\le1\), then
\[
       \limsup_n \frac{\log f(n)}{(\log n)^2}
       \ \le\  \sum_{\rm entries}\rho\,\frac{b^2-a^2}{2}+1-F(1).
                                                                    \tag{38}
\]

*Proof.* Add mass \(1-F(1)\) at margin 1. It is supplied by a phase with \(R=1\) and \(e_1=1\). Take all words with \(d\) ones and \(d\) zeros, use the number of ones up to each time, interpolated linearly, for \(X\), and test letters in order. At a first difference there is a gap of 1 after the tested letter. Retain \(2^{\lfloor\log\binom{2d}d\rfloor}\) words. The bits per unit duration tend to 1.

Subdivide each interval into finitely many cells of length at most \(\delta\). Move each cell's contributions to its right endpoint \(t\), preserving the factors \(j/R\). This only increases the margins. The resulting finite list of masses has total 1 and mass at least \(1-s\) **strictly above** \(s\) for every \(0\le s<1\). At \(s=1\) the same lower bound is zero. For a cell let \(w=\rho\) times its length. Treat the extra mass as one more cell with \(t=1\) and \(w=1-F(1)\), omitting it if zero.

Fix the subdivision and a tolerance \(\eta>0\). For each cell choose a block as in (37), and for a large integer \(N\) use
\[
                \left\lfloor NwR/D\right\rfloor
\]
independent copies. Multiply both coordinates and the time of each copy by \(t/R\), so its margins are \(tj/R\). The sum of the scaled durations is at most \(N\sum wt\). The number of physical positions is \(O(N)\) since all blocks are now fixed.

For each \(s\) the bits strictly above \(s\) number at least
\[
                 N(1-s-\eta\textstyle\sum w)-O(1).
\]
Indeed each contributing cell uses one tail in (37), and rounding the copy numbers loses a bounded amount. The bound also holds at zero. Choose \(0<\alpha<1\) and take \(\eta\sum w<\alpha\). For all large \(N\) retain only the first \(L=\lfloor(1-\alpha)N\rfloor\) message bits in order of decreasing margin. At the last read used, retain a power of two of its outcomes for each history to reach the desired total. Complete all later reads deterministically. This pruning preserves the separations. The bits retained at margins at most \(s\) number at most
\[
          \max\{0,L-N(1-s-\eta\textstyle\sum w)+O(1)\}\le Ns .
\]
Thus Lemma 8 applies with \(A=N\).

For any given \(n\) take the least \(N\) with \(L\ge\lceil\log n\rceil\) and retain any \(n\) of the points. This cannot increase the convex subset count. The logarithm of the count is at most \(N^2\sum wt+O(N)\). Dividing by \((\log n)^2\) and letting \(n\) tend to infinity gives the bound \((1-\alpha)^{-2}\sum wt\). Let \(\alpha\) tend to zero, then let \(\delta\) tend to zero. The right sums give (38). \(\square\)

## 13. Rules inside a rectangle

Use a rectangle with integer sides \(A,B\). A path from \((0,0)\) to \((A,B)\) in the domain
\[
           (A,B,a,b),\qquad 0\le a\le A,\quad 0\le b\le B,
\]
must satisfy
\[
                     X\le a \quad\text{or}\quad Y\ge B-b             \tag{39}
\]
at every point. The full rectangle is denoted by \(\Box(A,B)\). It occurs when \(a=A\) or \(b=B\). A rule gives a finite tree of decisions with rational probabilities and an integer upper bound on the margins, its **margin limit**. The vector \(E\) of a rule records its expected conditional entropy at each margin. A binary node at margin \(h\) with probabilities \(p,1-p\) contributes
\[
      E=H_2(p)\mathbf e_h+pE_{\rm left}+(1-p)E_{\rm right},          \tag{40}
\]
where \(H_2\) is binary entropy and \(\mathbf e_h\) the unit vector. Here left and right refer to the two children in the rule. When a reversal exchanges the branch names we keep each probability with its own subtree. Both child margin limits must be at most \(h\). Independent choices in consecutive rectangles contribute the sum of their vectors. Their decisions can be merged in order of decreasing margin because the joining point is fixed.

The following reductions explain the canonical domains used in the verification. When \(a=0\), first move along the \(Y\)-axis to \(B-b\), leaving \(\Box(A,b)\). When \(b=0\), finish with an \(X\)-segment of length \(A-a\) after \(\Box(a,B)\). For \(A>B\), reverse the path and exchange the axes, taking
\[
         (X,Y)\longmapsto(B-Y,A-X).
\]
With time reversed this gives \((B,A,b,a)\), since (39) becomes the same disjunction in the new coordinates. At a fixed time, differences of \(Y\) are the negatives of differences of \(X\). These operations and their inverses preserve all test margins. We can always choose a deterministic completion, for instance the path moving first along \(Y\) and then along \(X\).

**Lemma 10.** Each of the following rules gives valid tests for all completions, with the indicated entropy vector.

1. In a full rectangle whose side lengths are multiples of \(s\), use all monotone lattice paths of step \(s\) uniformly. Their vector is \(\log\binom{(A+B)/s}{A/s}\mathbf e_s\).
2. In a full rectangle choose \(h\ge1\), \(0\le x\le A-h\), \(0\le y\le B-h\). Use a binary choice of margin \(h\) between rules in \((A,B,x,y)\) and in the reversal of \((A,B,A-h-x,B-h-y)\). Their vectors combine by (40).
3. In a domain (39), fix \(0<t<A+B\). A binary tree chooses one of several values \(x=X(t)\). At a node of margin \(h\) the largest \(x\) on the left plus \(h\) must be at most the smallest \(x\) on the right. At each leaf concatenate independent earlier and later paths through the chosen point. The vector at that leaf is the sum of the two vectors, and internal nodes use (40).

*Proof.* For the lattice paths, test the steps in order. At the end of the first differing step the gap is \(s\). The chain rule for entropy gives the stated vector.

For the second rule, reversal alone means taking \((A-X,B-Y)\) in reverse time. Its effect on the second domain is to require
\[
                    X\ge x+h\quad\text{or}\quad Y\le B-y-h.
\]
Compare at time \(t=x+B-y\). The first domain forces \(X(t)\le x\), since a larger value would give \(Y(t)<B-y\). The second forces \(X(t)\ge x+h\) by the same calculation. Thus the square separates the paths even though neither crossing point has been fixed. Reversal exchanges the order at internal tests, and we label the branches accordingly.

For the last rule, put \(y=B-t+x\), so the point is \((x,B-y)\). We need \(0\le x\le A,\ 0\le y\le B\) and \(x\le a\) or \(y\le b\). Translating the second path to start at zero gives the following domains.
\[
\begin{array}{c|c|c}
\text{condition} & \text{before} & \text{after}\\ \hline
x\le a,\ y\le b&\Box(x,t-x)&\Box(A-x,y)\\
x\le a,\ y>b&\Box(x,t-x)&(A-x,y,a-x,b)\\
x>a,\ y\le b&(x,t-x,a,b-y)&\Box(A-x,y)
\end{array}
\]
Indeed the portion before the point is unrestricted if \(x\le a\), and the portion after it is unrestricted if \(y\le b\). On the remaining portion the table is exactly (39). The gap test at time \(t\) is valid independently of both continuations. Every joining time and position is known before using its subtrees. Induction proves the assertion. \(\square\)

## 14. Strips with variable durations

Take integers \(1\le k<R\). A finite directed graph has visible vertices \(v\), each with an integer width \(w_v\ge0\). Its full states are \(U=(v,i)\), \(0\le i\le w_v\), where \(i\) is hidden. At \(v\) the ordered list of labels consists of triples
\[
                 (u,d,v'),\qquad u\in\mathbb Z,\quad d\in\mathbb Z,\quad d\ge1.
\]
The label specifies the change in reference height, duration and next visible vertex. Its moves \(i\to i'\) must satisfy
\[
             0\le A=u+k(i'-i)\le d,\qquad 0\le i'\le w_{v'}.         \tag{41}
\]
For consecutive labels \((u,d,v')\), \((\bar u,\bar d,\bar v')\) require
\[
      u+kw_{v'}+R\le\bar u,\qquad
      d-u-kw_{v'}\ge\bar d-\bar u+R.                                \tag{42}
\]
To each move attach a rule from Section 13 in \(\Box(A,d-A)\) with margin limit at most \(k\). The margin limit may be as large as \(R\) if both \(w_v=w_{v'}=0\).

**Lemma 11.** For records of \(n\) moves with a known initial state, the visible labels can be tested at margin \(R\) and the remaining state choices at margin \(k\). Rectangle decisions can be inserted in decreasing order of margin, with the visible labels first at \(R\) and the hidden choices first at \(k\). The total duration and final height of a record are determined by its visible labels.

*Proof.* Let \(W_*=\max_v w_v\) and let \(d_*\) be the largest label duration. Prepend and append segments of duration \(kW_*\) with \(X\)-increments \(ki_0\) and \(k(W_*-i_n)\). Then add a final vertical segment of duration \(d_*\) as a buffer. Use deterministic paths for the added segments. The total duration and final height are
\[
             2kW_*+d_*+\sum d,\qquad kW_*+\sum u,                       \tag{43}
\]
by telescoping (41). At a step beginning at time \(t_0\) with reference height \(H\), the actual height is \(H+ki\). For any label the endpoint is
\[
              (H+u+ki',\ t_0-H+d-u-ki').                           \tag{44}
\]
The values \(t_0,H\) are fixed by the preceding visible labels, even if the hidden states have not yet been read.

Consider a threshold between the two labels in (42), with at least one possible continuation on each side. Put
\[
        x_*=H+u+kw_{v'},\qquad y_*=t_0-H+\bar d-\bar u .
\]
By (42) and (44), all endpoints on the lower side have \(X\le x_*\) and \(Y\ge y_*+R\). All endpoints on the upper side have \(X\ge x_*+R\) and \(Y\le y_*\). These statements hold for nonadjacent labels as well by transitivity. At the common time
\[
                         t_*=x_*+y_*+R                              \tag{45}
\]
every lower path has \(X(t_*)\le x_*\). Before its endpoint use monotonicity of \(X\), and after its endpoint use monotonicity of \(Y\). The upper paths have \(X(t_*)\ge x_*+R\) by the two complementary arguments. This time lies within each record. We have \(x_*,y_*\ge0\) in record coordinates by feasibility on both sides. By the second inequality of (42), \(t_*\le t_0+d\le t_0+d_*\). A different label might give a much shorter final step. The buffer ensures that its path is still defined at \(t_*\).

Test successive visible labels by such thresholds. Once the labels are known, the first unequal hidden indices give a gap of at least \(k\) at the corresponding boundary. The states are ordered by these indices, so binary thresholds suffice again. The only rectangle tests needed before the hidden read have both endpoint indices forced to zero. Their placement and rule are fixed by the labels, and their outcomes impose no condition on the hidden states. All other rectangle locations and rules are known after the hidden read. This proves the claimed order. \(\square\)

## 15. From stationary flow to a phase

Each move \(e=(v,i,\lambda,i')\), with label \(\lambda=(u,d,v')\) at \(v\), has a positive integer flow \(n_e\). There is at most one move for fixed \(v,i,\lambda,i'\). Assume total incoming flow equals total outgoing flow \(b_U\) at each full state \(U\), and set
\[
           B_0=\sum_e n_e>0,\quad T=\sum_e n_e d_e,\quad
           \pi_U=b_U/B_0,\quad \bar d=T/B_0 .
\]
Use the stationary law starting with \(\pi\) and choosing \(e\) from \(U\) with probability \(n_e/b_U\). States of zero mass are never used. The visible letter \(L_i\) is the position of the chosen label in its list. Given a visible start and the letters, all visible vertices are determined.

Let \(J\) be the conditional entropy of one move given its full starting state, averaged under \(\pi\). For any integer \(\ell\ge0\), set
\[
          V=H(L_{\ell+1}\mid U_0,L_1,\ldots,L_\ell),\qquad
          E=\sum_e (n_e/B_0) E(e),
\]
where \(E(e)\) is the entropy vector from the rectangle of move \(e\). Coordinates are indexed by margins \(1,\ldots,R\).

**Lemma 12.** Suppose \(0\le J_0\le J\), \(0\le V_0\le\min(V,J_0)\), and \(0\le E_0\le E\) coordinatewise. Then the graph supplies, in the sense of (37), any nonnegative vector whose tails are bounded by the corresponding tails of
\[
        \frac R{\bar d}
             \left(V_0\mathbf e_R+(J_0-V_0)\mathbf e_k+E_0\right).    \tag{46}
\]

*Proof.* Take \(n>\ell\) moves in each record. The entropy of their visible letters with the start known is
\[
        A_n=H(L_1,\ldots,L_n\mid U_0)\ \ge\ (n-\ell)V .
\]
Indeed, for \(i>\ell\) condition additionally on \(U_{i-\ell-1}\) in the \(i\)-th term of the chain rule. The Markov property discards the older information, and stationarity gives \(V\). The joint entropy of all the moves with the start known is \(nJ\). Given the visible letters and the start, the hidden indices determine the moves, so their remaining entropy is \(nJ-A_n\).

Now include the rectangle choices, independent conditional on the moves. When a rule is read before the hidden indices, its two endpoint widths are zero. Conditional on the visible letters and the start it has the same law for every hidden completion. Reading its decisions therefore does not reduce the conditional entropy of the hidden choices. For each rule the sum of its conditional entropies at a margin is given by (40) and the chain rule. Merging independent decisions at a common margin gives the sum of their contributions. Thus by stationarity the conditional entropies of the successive reads, grouped by margin, form the vector
\[
                      A_n\mathbf e_R+(nJ-A_n)\mathbf e_k+nE .       \tag{47}
\]
Here we read all visible labels first, followed by any remaining tests at \(R\). At \(k\) we read all hidden indices before the rectangle tests of that margin.

We give the finite construction realizing these entropies. For this fixed \(n\), the joint distribution of the start and all record outcomes is rational with finite support. Concatenate \(q\) records with exactly these frequencies, taking \(q\) through multiples of a common denominator. Fix in advance the ordered list of starting states with the required counts. For each read, let \(v\) run over histories of a single record including its start. Write \(q_v\) for the count of that history and \(q_{v,b}\) for the count extended by the next outcome \(b\). The number of assignments of the next outcomes to the records is
\[
                         \prod_v\frac{q_v!}{\prod_b q_{v,b}!}.
\]
It depends only on the prescribed counts, every assignment can be extended to the full counts, and its binary logarithm divided by \(q\) tends by Stirling's formula to the corresponding conditional entropy. Use a power of two of the assignments, losing less than one bit per read. Decisions within the read may simply follow the original tests in record order, restricted to retained assignments. No new separation test is required.

The sums of the durations and final heights in (43) are fixed by the counts. In the first read, complete the visible labels of each record before testing those of the next. Equation (43) then gives the starting time and height of the next record for every test. In all later reads these translations are already known. Hence the counts define one block with the common endpoints required in Section 11. Its duration is \(q(n\bar d+2kW_*+d_*)\).

For every threshold strictly above \(k\), the contribution of the graph decisions in (47) is \(A_n\), at least \((n-\ell)V_0\). For every threshold at most \(k\) it is exactly \(nJ\), at least \(nJ_0\). This is why crediting \(J_0-V_0\) at \(k\) is valid as a **cumulative** guarantee even if the hidden choices alone have less entropy. The rectangle terms only increase these tails. Let \(q\) tend to infinity for fixed \(n\), then let \(n\) tend to infinity. Dividing by the duration and multiplying by \(R\) gives (37) for (46). \(\square\)

## 16. Exact verification

The data and the program are in the directory `sharper-bounds/certificates/upper` of the repository. The data in `schedule.json` consist entirely of arrays and integers. The program `verify.py` uses only the Python standard library, version 3.9 or later. From the root directory of the repository, run

```sh
python3 sharper-bounds/certificates/upper/verify.py
```

This took about 45 seconds on our machine. The digest check in the command-line driver identifies the exact file. The SHA-256 digest of `schedule.json` is

```text
1dc25413db1069a87443d699677ba9f381c3eb61c9f9eb886b8dd4cd301c432e
```

The function `verify` independently checks the mathematical conditions on its argument. It does not import an optimizer or any precomputed logarithms.

### 16.1. Data

The outer array is \([H,W,\mathcal I,\mathcal E,\mathcal P]\). All indices into arrays start at zero. The array \(\mathcal P\) contains the phases, and row \(p\) of \(\mathcal E\) contains the claims \(c_{pj}\) in order \(j=1,\ldots,R_p\). Thus \(e_{pj}=c_{pj}/10^{12}\) in (37). An entry \([p,a,b,z]\) of \(\mathcal I\) uses phase \(p\) on \([a/H,b/H]\) with density \(z/W\). Here \(H=2880\) and \(W=10^{14}\).

A phase is \([R,k,\ell,w,\mathcal L,\mathcal T]\). The lists \(w,\mathcal L\) give the widths and the ordered labels at each visible vertex. A label record is \([u,d,v',\text{moves}]\). Its entries \([i,i',n_e,r]\) give the initial and final hidden indices, integer flow and rectangle rule. The verifier checks (41), (42), the width bounds, uniqueness of each move, both margin limits of Section 14 as applicable, and balance of the integer flow at every full state.

The table \(\mathcal T\) starts with the empty array at index zero, meaning a deterministic path in any required domain. Every other row begins with a canonical \([A,B,a,b]\), followed by an integer \(t\). In the following descriptions \(z\) in a binary choice gives left probability \(z/10^{14}\).

* If \(t<0\), the row ends here and specifies the lattice rule of step \(-t\).
* If \(t=0\), the remaining entries are \(h,x,y,z,l,r\) for the second rule of Lemma 10. The last two integers point to the child rules.
* If \(t>0\), the final entry is the tree for the third rule. A leaf \([x,l,r]\) points to the rules before and after the prescribed point. An internal node \([h,z,L,U]\) describes the two subtrees.

A full rectangle is stored with \(a=A,\ b=B\). When \(A=B\) the pair \((a,b)\) is stored in the order produced by the reductions of Section 13. All probability numerators satisfy \(0<z<10^{14}\), densities and flows are positive, claims are nonnegative and durations are at least 1.

The routine `visit` checks the required domain at every reference, including previously computed ones. Pending references detect cycles. It checks the side lengths, inclusion of the square or feasibility of a prescribed point, separation at every test and nonincrease of margin limits. It computes the largest margin and an entropy vector for every referenced rule. All nonzero rules must be reached.

### 16.2. Logarithms and entropy

Let \(Q=2^{52}, M=2^{15}\) and \(S=2^{88}\). The routine `make_log` bounds \(\ln(1+i/M)\) by summing
\[
  \ln(1+1/j)=2\sum_{k\ge1,\ k\ {\rm odd}}
                     \frac{1}{k(2j+1)^k},
  \qquad j=M,\ldots,M+i-1 .
\]
For \(d=2j+1\), the tail after \(k=5\) is at most \(2d^{-7}/(7(1-d^{-2}))<1/S\). The check is made at the smallest \(d\). Keeping three terms and rounding each down in units \(1/S\) therefore gives a sum \(w_i\) with
\[
               w_i\le S\ln(1+i/M)\le w_i+4i .
\]
In particular \(w_M\) bounds \(S\ln 2\) from below. The grid entries
\[
                g_i=\left\lfloor Qw_i/(w_M+4M)\right\rfloor
\]
bound \(Q\log(1+i/M)\) from below. Checking \(Q(w_i+4i)\le(g_i+2)w_M\) bounds their errors by two units.

For a positive integer \(x\), `loglo` removes the integer part of \(\log x\) using the bit length, interpolates linearly on the resulting grid and rounds down. Concavity gives a lower bound. On \([1,2]\) the absolute second derivative of \(\log\) is at most 2, so the interpolation error before scaling is at most \(1/(4M^2)\). The integer \(r=4+Q/(4M^2)\) thus satisfies
\[
                l(x)\le Q\log x\le l(x)+r,\qquad l=\text{loglo}.
\]
For counts \(a_i\ge0\), \(a=\sum a_i\), write \(\mathcal H(a_i)=a\log a-\sum a_i\log a_i\) with \(0\log0=0\). For \(a>0\) the program uses
\[
          \max\left(0,\ a(l(a)-r)-\sum_{a_i>0}a_i l(a_i)\right)
                   \le Q\mathcal H(a_i).
\]
This homogeneous entropy is nondecreasing in every count, since the partial derivative at a positive count is \(\log(a/a_i)\ge0\). Continuity covers zero counts.

### 16.3. Rates and time normalization

The vector of a lattice rule is rounded down using `loglo` on the integer binomial coefficient. At a binary node with numerator \(z\) and denominator \(P=10^{14}\), use the entropy bound on the pair \(z,P-z\), add the two child vectors weighted by \(z,P-z\), and divide by \(P\) rounding down. The entropy term enters only at the tested margin. These operations give lower bounds in units \(1/Q\) by (40).

The sum of homogeneous entropies of the outgoing rows is \(B_0 J\). For \(B_0 V\), `visible` starts separately at each full state \(U\) with weight \(b_U 2^{44}\). For each successive observed letter it propagates a row of weights on the possible hidden states. For a move from \(U\) with current weight \(a\), add \(\lfloor a n_e/b_U\rfloor\) to its destination in the corresponding letter row. Only positive weights are propagated. After \(\ell\) letters accumulate one count per next letter, summing over hidden endpoints. Apply homogeneous entropy to this vector, then sum over all prefixes and all full starts. With exact probabilities the result before logarithm scaling would be \(2^{44}B_0 V\) by conditioning on each start and prefix. The downward propagation and the entropy bounds can only reduce it. Divide by \(2^{44}\) rounding down.

The resulting integers for the joint and visible quantities are lower bounds in units \(1/(QB_0)\). Cap the latter at the former, as in Lemma 12. Add the latter at margin \(R\) and the difference at margin \(k\) to the sum of the rectangle vectors weighted by \(n_e\). If the resulting integers are \(r_j\), the program checks
\[
          \sum_{j=h}^R c_{pj}
                 \le \sum_{j=h}^R
                    \left\lfloor\frac{10^{12}R r_j}{QT}\right\rfloor
                    \qquad(1\le h\le R).
\]
Since \(T=B_0\bar d\), these tests imply exactly the tail hypotheses in (46).

### 16.4. The integral

Let \(L_*\) be the least common multiple of the integers from 1 to the largest top margin. An entry \([p,a,b,z]\) with \(R=R_p\) contributes a constant density on each interval
\[
         \left[\frac {aj}{HR},\frac {bj}{HR}\right],
         \qquad \text{of size}\quad
              \frac {z c_{pj}R}{W\,10^{12}j}.
\]
Use denominator \(HL_*\) for the abscissae and \(W\,10^{12}L_*\) for the slopes. Add and subtract each scaled density at its two endpoints. The program integrates the resulting slopes in sorted order, checking \(F(x)\le x\) at each endpoint including 0 and 1. Linearity gives the inequality between consecutive endpoints. Finally (38) gives the rational bound
\[
                 \frac{\sum z(b^2-a^2)}{2WH^2}+1-F(1).             \tag{48}
\]

There are 195 phases, 45,910 nonempty rule records, 868 schedule entries and 7,558 distinct endpoints including 0 and 1. Of the rule records, 2,235 use the square in Lemma 10. Direct evaluation of (48) gives
\[
  \frac{574459852115176057205509655899}
       {1296000000000000000000000000000}
           < 0.443256058731 < 0.44326 .
\]
This proves Theorem 2. The finite computation certifies this construction only. It gives no optimality claim for the phases or for the resulting coefficient.

## Status of this work

Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, the text, the programs and the certificates of both parts. Claude (Opus 5.6) wrote an earlier version of the reduction in Section 3 and carried out checks and internal review of both parts. Codex wrote Section 10. Claude suggested setting \(Z=0\) in the working notation. Claude and Codex reviewed and edited this update.

For the upper bound, the internal reviewer wrote a separate checker from the text and the data before reading the program of Section 16. It accepts the data and gives the same fraction. For the lower bound, another AI agent wrote a separate checker from the text of Sections 7 to 10 of version 2.0.0 and the data files, without reading the programs of Section 9. It confirms (32) for the three rows with \(\sigma>0\) and the evaluation in that version, which gave \(0.391426\). Claude and Codex wrote a third checker from the text of Section 10 and the data file. It checks both rows of (36a) and the evaluation of (36), using integer and rational arithmetic and binary64 arithmetic with explicit error bounds. All three separate checkers are in `sharper-bounds/certificates/independent`. No human expert has reviewed the work.

The proof of Theorem 1 uses the construction of Howe, Huffman, Kohlmeyer and Kruer [1], which is an unrefereed manuscript, and it uses steps inside its proofs. Theorem 2 does not depend on it. Both proofs are written. The main programs check their numerical parts by exact arithmetic. No part of them is formalized in Lean. The Lean development of [2] proves related estimates for the tree of Part I, but it does not contain Lemma 1 or any later step of that proof. The existence of the limit \(c\) was formalized in Lean 4 by Qin Zhao [4].

## References

1. W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026. GitHub, commit 8021eda.
2. A. Perez-Valseca. [*Bounds for the Erdős–Hammer coefficient of convex subsets*](https://github.com/alejandroperezvalseca/erdos-838/tree/v1.0.0), 28 December 2026. GitHub, version 1.0.0, commit d7094de.
3. wispiANt. [*A computable leading coefficient for the minimum number of convex subsets*](https://github.com/wispiANt/lean-proofs/tree/9c0e9dba02f94332c9c7c210884c025a8cc24675/erdos-hammer-838), 22 December 2026. GitHub, commit 9c0e9db. The written account is the file `informal-proof.md`.
4. Q. Zhao. [*Erdős Problem #838 (JSP-000694): Asymptotics of Convex Subsets of Planar Point Sets in Lean 4*](https://github.com/Drag0ndddd1118/jsp-000694-formalization/tree/870ccebc0fa106ed2d49ead86ed6f9e4213ce63d), 2026. GitHub, commit 870cceb.
5. C. Davis and OpenAI Codex. [*Counting chains improves the lower bound in the Erdős–Hammer problem*](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md), 11 December 2026. GitHub, commit 2ced98d.
6. C. Ibáñez Sánchez. *An upper bound below one half for the Erdős–Hammer coefficient*, *An upper bound of 0.466 for the Erdős–Hammer coefficient* and *A longer covering certificate for the Erdős–Hammer problem*, 21 December 2026. In the deposit *Prescribed areas, difference divisibility and further bounds for Erdős problems 352, 635, 654, 657, 786 and 838*, DOI [10.5281/zenodo.25490913](https://doi.org/10.5281/zenodo.25490913).
7. Y. Hu, G. Shao and G. Shen. [*A new upper bound for the Erdős–Szekeres conjecture*](https://arxiv.org/abs/2611.29344v4), 2026. arXiv:2611.29344v4.
8. R. P. Stanley. [*Two poset polytopes*](https://doi.org/10.1007/BF02187680). Discrete Comput. Geom. 1 (1986), 9–23.
9. N. Savova. [*Point sets with few convex subsets: iterated blow-ups and exact small values*](https://doi.org/10.5281/zenodo.22943888), September 2026. Version 1.0.0, DOI [10.5281/zenodo.22943888](https://doi.org/10.5281/zenodo.22943888), [commit 5215922](https://github.com/NikolSavova/erdos-838-convex-subsets/tree/52159227983814f01cddb6478234eba2b8d3af15).
