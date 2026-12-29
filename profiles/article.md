# Entry profiles and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [U] in release 2.3.0 gives \(0.39504<c<0.44320\). We prove
\[
  c\ \ge\ 0.3951126253039397\ >\ 0.39511 . \tag{1}
\]
The upper bound in [U, §6] is unchanged, so \(0.39511<c<0.44320\). The proof of (1) does not use the upper bound. All decimals in inequalities are exact.

**What changes.** The proof of [SB, Lemma 6] bounds a potential where each section of the region of paths begins. The potential increases with a field \(u(p)\), and that proof uses its value at \(u=1\) for every parameter \(p\). We use two facts about the actual field. It is nonincreasing in \(p\), and values near 1 for \(p\) near 1 make a second integral large. That second integral adds up to \(F=\ln C(P)\) over all sections, so part of the bound can be charged to \(F\). This gives eleven new rows of the growth inequality with \(a=0\). We keep the pointwise inequality [SB, (32)], its corrections [SB, (31)] and all published certificates. The final evaluation uses [SB, Lemma 7] and the last two rows of [U, §5].

## 1. The profile at the start of a section

We use the notation of [SB, §§6–8]. For a corridor \(P\) in a box with sides \(A,B\), \(\mathcal R\) is the closed region of points through which an admissible path can pass. Its vertical sections are \([l(x),b(x)]\) and its horizontal sections \([a(y),r(y)]\). We call \(y=l(x)\) and \(x=a(y)\) the **entries** of these sections, and \(y=b(x)\) and \(x=r(y)\) their exits. The fields \(k,\ell,u,v\) and the ratios \(A(p),B(q)\) are those of [SB, (16)]. In particular
\[
 A(p)=1+pk(p)=\frac1{1-pu(p)},\qquad k(p)=\frac{u(p)}{1-pu(p)},\qquad d=p+q-pq . \tag{2}
\]

**Lemma A.** For almost every \(x\) the function \(p\mapsto u(p)\) is nonincreasing on \((0,1)\) at every point of the vertical section at \(x\), including its entry. The same holds for \(q\mapsto v(q)\) on almost every horizontal section.

*Proof.* If the section has length zero, then \(k=0\) and \(u=0\) by [SB, §6.2]. Otherwise \(du/dk=(1-pu)^2\) and [SB, (20)] give, as in the proof of [SB, Lemma 4],
\[
 -\partial_y u(p)=\int_0^1\frac{(1-pu(p))(1-u(p)-v(q))\,B(q)}{d}\,dq . \tag{3}
\]
All factors are nonnegative, since \(u+v\le1\) by [SB, Lemma 4]. Let \(0<p_1<p_2<1\). At a point where \(u(p_1)<u(p_2)\) we have
\[
 1-p_1u(p_1)\ge1-p_2u(p_2),\qquad 1-u(p_1)-v(q)\ge1-u(p_2)-v(q),
\]
and \(1/d\) is larger at \(p_1\) than at \(p_2\). Hence \(-\partial_yu(p_1)\ge-\partial_yu(p_2)\) at almost every such point. By [SB, §6.2] both functions are absolutely continuous on the section and vanish at its exit. So \((u(p_2)-u(p_1))_+\) is zero at the exit and does not increase as \(y\) decreases to the entry. It is therefore zero throughout.

Apply this for all pairs of rational parameters, which excludes only a null set of \(x\). By [SB, (16)–(17)] \(u(p)\) is continuous in \(p\), also for the one-sided traces, and the result follows for all \(p_1<p_2\). Exchange the axes for \(v\). \(\square\)

## 2. Exchanging the two growth constants

Take \(m\in\{7/10,2/5,1/10\}\), one of the three rows of [SB, Lemma 6] with \(\sigma>0\). Let \(\epsilon=1/20000\), \(\beta=1-m\), and let \(\Phi(p,u,e)\) be the potential of that row in [SB, §9.1]. Recall that \(I(P)=D_{\mathrm{tot}}(P)-F(P)\) and that a row \((m,a,\sigma,L)\) satisfies (G+) of [SB, §10.1] if \(I\le mF+a\mathcal B+\sigma T+LE\), where \(T=A+B\). For \(a=0\) the inequality is required for all corridors.

**Lemma B.** Let \(\lambda\ge0\). Suppose that \(\sigma_\lambda\ge0\) satisfies
\[
 \int_0^1\Big[\Phi(p,u(p),0)-\lambda\,\frac{u(p)}{1-pu(p)}\Big]dp\ \le\ \sigma_\lambda \tag{4}
\]
for every nonincreasing \(u:(0,1)\to[0,1]\) for which \(\int u/(1-pu)\,dp\) is finite. Then (G+) holds for the row
\[
 (m+\epsilon+2\lambda,\ 0,\ \sigma_\lambda,\ 0). \tag{5}
\]

*Proof.* If one side of the box is zero, then \(C(P)=1\) under every dilation and \(I=F=0\). Take both sides positive. The proof of [SB, (33)] from [SB, (31)–(32)] does not involve the entries, and we use its conclusion unchanged. Integrate it over \(\mathcal R\). By [SB, (21) and (24)] the left side is \(D_{\mathrm{tot}}-(1+m+\epsilon)F=I-(m+\epsilon)F\).

On the right, the vertical section at \(x\) contributes the value of \(\int\Phi(p,u,e)\,dp\) at its entry minus the value at its exit. The latter is nonnegative because \(\Phi\ge0\), and we drop it. At the entry \(f(p)=1\) by [SB, (23)], so \(e=(1-f)/\beta=0\). There \(u(p)\) is nonincreasing by Lemma A, and \(k(p)=u(p)/(1-pu(p))\) is bounded by [SB, §6.1]. Thus (4) applies and the contribution is at most
\[
 \int_0^1\Phi(p,u(p),0)\,dp\ \le\ \sigma_\lambda+\lambda\int_0^1k(p)\,dp=\sigma_\lambda+\lambda\,g(x,l(x)),
\]
with \(g\) as in [SB, (16)]. A section of length zero contributes nothing, and there \(g=0\), so the same bound holds. The proof of [SB, Lemma 4] gives the first of the formulas
\[
 F=\int_0^Ag(x,l(x))\,dx=\int_0^Bj(a(y),y)\,dy , \tag{6}
\]
and the second follows by exchanging the axes. The vertical sections therefore contribute at most \(\sigma_\lambda A+\lambda F\). The horizontal sections use the same function \(\Phi\), with \((q,v,r)\) in place of \((p,u,e)\), and contribute at most \(\sigma_\lambda B+\lambda F\). Altogether
\[
 I-(m+\epsilon)F\le2\lambda F+\sigma_\lambda T ,
\]
which is (G+) for the row (5). \(\square\)

The bound is applied to each section separately. The proof uses no relation between the profiles at two different entries. In [SB, §8.2] the entry term is instead bounded at each \(p\) by \(\Phi(p,1,0)\), using \(\Phi_u\ge0\), which gives the constant \(\sigma\) of [SB, (28)].

## 3. A finite bound for the integral

We now compute an admissible \(\sigma_\lambda\) for a given \(\lambda\). The data are the files `row70.json`, `row40.json` and `row10.json` of [SB, §9.1], in `sharper-bounds/certificates/lower`. At \(e=0\) only the first index in \(e\) of the spline contributes, and the term \(\eta\beta(1-e)\) adds the constant \(\eta\beta\). So \(\Phi(p,u,0)\) is a quadratic spline in each of \(p\) and \(u\).

**Cells.** Divide each interval between consecutive distinct knots into 12 equal parts. The three intervals of `pg` give 36 cells \(I_i\) in \(p\), and the five intervals of `ug` give 60 cells \(J_j\) in \(u\). Number both from zero in increasing order, and let \(\omega_i\) be the length of \(I_i\). On \(I_i\times J_j\) let \(z<1\) be the product of the two midpoints. The tangent to \(1/(1-t)\) at \(t=z\) gives, for \(pu<1\),
\[
 \frac{u}{1-pu}\ \ge\ S(p,u)=\frac{u(1-2z+pu)}{(1-z)^2} . \tag{7}
\]
The only excluded point of the square is \(p=u=1\), which does not affect integrals in \(p\). Both \(S\) and \(\Phi(p,u,0)\) are polynomials on the cell, of degree at most two in each variable.

**Coefficients.** Write both polynomials in the quadratic Bernstein basis of the cell in each variable,
\[
 b_0(t)=(1-t)^2,\qquad b_1(t)=2t(1-t),\qquad b_2(t)=t^2 ,
\]
where \(t\) is the fraction of the cell. On a cell \([\alpha,\alpha']\) the variable itself has coefficients \(\alpha,(\alpha+\alpha')/2,\alpha'\) and its square \(\alpha^2,\alpha\alpha',\alpha'^2\). A quadratic with values \(X,Y,Z\) at the left end, midpoint and right end has coefficients \(X,\ 2Y-(X+Z)/2,\ Z\). Applying this rule to the B-splines in each variable gives the coefficients of \(\Phi\). Round the coefficients of \(\Phi\) up and those of \(S\) down to multiples of \(10^{-14}\). Let \(c_{ij}^{sh}\) be the rounded coefficient of \(\Phi\) minus \(\lambda\) times that of \(S\), with \(s,h\in\{0,1,2\}\) for \(p\) and \(u\) respectively. Since \(\lambda\ge0\) and the basis is nonnegative, on the cell and for \(pu<1\)
\[
 \Phi(p,u,0)-\lambda\frac{u}{1-pu}\ \le\ \sum_{s,h}c_{ij}^{sh}\,b_s\,b_h . \tag{8}
\]
Two adjacent cells may give different bounds at a common knot. Either is valid.

**Lemma C.** For \(s=0,1,2\) let
\[
 V_s=\max\sum_{i=0}^{35}\omega_i\,c_{i\,j_i}^{s\,h_i}, \tag{9}
\]
over all choices of \(0\le j_i\le59\) and \(h_i\in\{0,1,2\}\) for which \(3j_i+h_i\) is nonincreasing in \(i\). Then any \(\sigma_\lambda\ge\max(0,(V_0+V_1+V_2)/3)\) satisfies (4).

*Proof.* Let \(u\) be a profile as in Lemma B. Fix \(\tau\in(0,1)\) and let \(p_i\) be the point of \(I_i\) at the fraction \(\tau\) of its length. Then \(p_i\) increases with \(i\), and \(u(p_i)\) does not increase. Assign \(u(p_i)\) to a cell \(J_{j_i}\), using the same convention at the knots for all \(i\), and let \(t_i\in[0,1]\) be its fraction of that cell. Then \(j_i\) is nonincreasing, and \(t_i\) is nonincreasing while \(j_i\) stays the same.

Take two independent uniform variables on \((0,1)\), the same two for all \(i\), and let \(h_i\) be the number of them that are at most \(t_i\). Then \(h_i=h\) with probability \(b_h(t_i)\) for \(h=0,1,2\). The numbers \(3j_i+h_i\) are nonincreasing. If \(j_i=j_{i+1}\), this holds because \(t_{i+1}\le t_i\). If \(j_{i+1}<j_i\), then \(3j_{i+1}+h_{i+1}\le3j_i-1\). So every outcome is an admissible choice in (9), and taking expectations gives
\[
 \sum_i\omega_i\sum_hc_{i\,j_i}^{sh}\,b_h(t_i)\ \le\ V_s\qquad(s=0,1,2).
\]
Multiply by \(b_s(\tau)\ge0\), add over \(s\) and integrate over \(\tau\). Each \(b_s\) has integral \(1/3\), so the right side becomes \((V_0+V_1+V_2)/3\). By (8) the left side is at least
\[
 \sum_i\omega_i\int_0^1\Big[\Phi(p_i,u(p_i),0)-\lambda\,\frac{u(p_i)}{1-p_iu(p_i)}\Big]d\tau .
\]
Since \(dp_i=\omega_i\,d\tau\), this is the integral in (4). \(\square\)

**Computing the maximum.** For fixed \(s\) start with a zero vector of 180 entries, indexed by \(3j+h\). For \(i=0,1,\dots,35\) in turn, add \(\omega_ic_{ij}^{sh}\) to entry \(3j+h\), and then replace each entry by the maximum of the entries from that position to the end. By induction on \(i\), entry \(\rho\) is then the largest partial sum over admissible sequences whose last index is at least \(\rho\). After the last step \(V_s\) is entry zero. The calculation is exact. All \(\omega_i\) are integers after multiplication by \(12\cdot10^7\), and we take \(\lambda=\nu/2000\) with integer \(\nu\).

**Results.** We take \(\sigma_\lambda\) to be \((V_0+V_1+V_2)/3\) rounded up to a multiple of \(10^{-10}\). The coefficient in (5) is \(m_\nu=m+\epsilon+2\lambda\), which equals \(m+1/20000+\nu/1000\). The columns give \(100m\), \(\nu\), \(20000\) times \(m_\nu\) and \(10^{10}\) times \(\sigma_\lambda\).

| Row | \(\nu\) | \(20000\,m_\nu\) | \(10^{10}\sigma_\lambda\) |
|---:|---:|---:|---:|
| 70 | 26 | 14521 | 231767536 |
| 70 | 6 | 14121 | 250497042 |
| 70 | 4 | 14081 | 252707329 |
| 70 | 2 | 14041 | 255712476 |
| 70 | 1 | 14021 | 257611803 |
| 40 | 16 | 8321 | 847593343 |
| 40 | 10 | 8201 | 861335842 |
| 40 | 6 | 8121 | 871551856 |
| 40 | 3 | 8061 | 879828179 |
| 40 | 1 | 8021 | 885677468 |
| 10 | 30 | 2601 | 1724793074 |

By Lemmas B and C each line gives a row \((m_\nu,0,\sigma_\lambda,0)\) of (G+). For comparison, the values of \(\sigma\) in [SB, Lemma 6] are approximately 0.025983, 0.088867 and 0.183742, with coefficients \(m+\epsilon\).

## 4. Evaluating the lower bound

Apply [SB, Lemma 7] with thirteen rows. The first eleven are those of the table, in order. The last two are
\[
 (m,a,\sigma,L)=(2494/10015,\ 1730/2003,\ 0,\ 1730/2003),\qquad(1/5,\ 7/4,\ 0,\ 7/4).
\]
The first of these is proved in [U, §§1–4], using the certificates of [S]. The second is in [SB, (36a)]. The fourteen successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 380303,\ 400487,\ 434871,\ 504242,\ 563373,\ 586604,\ 615750,\\
 647546,\ 671598,\ 689999,\ 708594,\ 724877,\ 804768,\ 821521 .
 \end{gathered} \tag{10}
\]
The first is \(d_0\). As in [SB, §10.10], start with \(u=W=d_0\), \(I_W=d_0^2/3\) and \(H=0\). For the row used between consecutive values \(x<y\) put \(v=y/x\) and \(R=v^m\). With \(W\) at the start of the interval,
\[
 \begin{aligned}
  \Delta u&=(1+a)(y-x), &\qquad \Delta I_W&=(1+a)Wx\,\frac{v^2R-1}{2+m},\\
  \Delta H&=\frac{\sigma W(R-1)}{mx\ln2}, &\qquad W_{\mathrm{new}}&=WvR .
 \end{aligned}
\]
The final value of \(u\) is \(e_0=1473953157/1602400000<1\), as the lemma requires. If \(W\) and \(\rho=0.821521\) are the final values, then [SB, (36)] reads
\[
 c\ \ge\ \frac{I_W+(1-e_0)W}{H+W/\rho} . \tag{11}
\]

**Rounding.** For \(1<v\le2\) put \(z=(v-1)/(v+1)\). Then
\[
 0<\ln v-2\sum_{\substack{1\le j\le29\\ j\text{ odd}}}\frac{z^j}{j}<\frac{2z^{31}}{31(1-z^2)} .
\]
Multiply the two bounds for \(\ln v\) by \(m\) and round outward to multiples of \(10^{-17}\). This encloses \(\ln R\) in an interval \([t_-,t_+]\) with \(0<t_-\le t_+<1\). The Taylor polynomial of degree 18 at \(t_-\) is a lower bound for \(R\). At \(t_+\) add \(t_+^{19}/[19!\,(1-t_+/20)]\) for an upper bound. Round outward again to multiples of \(10^{-17}\). Use the lower ends to propagate a lower bound for \(W\) and \(I_W\), and the upper ends for an upper bound for \(W\) and \(H\). In \(\Delta H\) use the sum above at \(v=2\) as a lower bound for \(\ln2\). All other operations are exact.

The resulting lower bound for (11), multiplied by \(10^{16}\) and rounded down, is \(3951126253039397\). This proves (1).

**Reproduction.** The following commands run from the root of the repository with the Python standard library. They read only the three files named in Section 3 and check their SHA-256 digests.

```sh
python3 -I -B profiles/verify.py
python3 -I -B profiles/independent/check.py
```

The first program follows Sections 3 and 4 as written. The second was written from the proof and the published data before its author read the first. It obtains the spline coefficients from de Boor's algorithm, traverses the cells in \(p\) in the opposite direction, encloses each \(R\) on a grid of step \(10^{-23}\) by comparing integer powers with outward rounding, and integrates \(K=H+W/\rho\) directly. It confirms the eleven numerators and \(e_0\). Its sharper enclosures give \(39511262530393990926\) for the lower bound in (11) multiplied by \(10^{20}\) and rounded down. Neither program rechecks [SB, (32)] or the last two rows. See `profiles/README.md` for the checks on which they rely.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [SB], [S] and [U]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and wrote both programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.3.0/sharper-bounds/sharper-bounds.pdf), release 2.3.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.3.0/supplement/supplement.pdf), release 2.3.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.3.0/updates/updates.pdf), release 2.3.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
