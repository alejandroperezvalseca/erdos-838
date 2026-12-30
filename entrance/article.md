# Entrance densities and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

30 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** This note continues [RV], which gives \(c\ge0.4008722360605174\) in release 2.14.0. We prove
\[
  c\ \ge\ 0.4010393296125924\ >\ 0.401 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.401<c<0.44320\). The proof of (1) does not use the upper bound. It deduces the bound from the rows with intermediate steps of the unrefereed manuscript [H], through [SB, §§2–3 and Lemma 7]. All decimals in inequalities are exact.

**What changes.** As in [RV] there are 101 rows, and all of them are new.

1. In the 79 rows that open the gates, the corners of a corridor were charged with the largest possible density. Section 1 charges them with the actual density at the entrance of each section. Section 2 bounds the density at the exit in terms of the one at the entrance. So a section with a large cost at a step has a small cost at the corners. Section 3 integrates this, and Section 4 gives the rows.
2. In the 22 rows that keep the gates, the finite check of [TP] chooses the worst values of the two fields of the future separately at each pair of marks. But one field depends only on \(p\) and the other only on \(q\). Sections 5 to 8 use this to lower the table of [TP, §3] without repeating its check. Section 9 describes a second finite calculation, which bounds the difference only, and Section 10 gives the rows.

Section 11 evaluates (1).

We use the notation of [B, §§1–3] and [RV, §§5–6] in Sections 1 to 4, and that of [PM], [TP], [MG] and [RV, §§1–4] in Sections 5 to 10. The function \(E(t)\) of [PM, §3] is not the sum of lengths \(E\) in the condition (G+) of [SB, §10.1], and we always write its argument.

## 1. The density at the corners

In Sections 1 to 4 let \(P\) be a regular corridor with both sides positive. We write \(l(x)\le y\le b(x)\) for its vertical section at \(x\). The upper end \(b(x)\) is the exit of the section and the lower end \(l(x)\) its entrance. Away from the gate coordinates these sections have positive length. Indeed their ends are either box boundaries or coordinates of opposite gates, which are interior and distinct by regularity. The same holds with the axes exchanged. Let
\[
 k_-(p)=k(x,l(x)^+,p),\qquad s=-\ln p,\qquad w(p)=\frac s{1-p},
\]
where \(k_-\) is the trace from inside the region. The horizontal sections have the corresponding quantities with the axes exchanged. In this section and in Section 3, \(\Sigma\int dx\) means the integral over the vertical sections plus the one over the horizontal sections, with the axes exchanged in its integrand. So \(\Sigma\int dx=T\). This is an exchange within the same corridor \(P\), and not the reversal of [RV, §5].

**Lemma 1.** We have
\[
 \mathsf C[1]\ \le\ \zeta(2)\,T-\Sigma\iint s\,k_-(p)\,dp\,dx . \tag{2}
\]

*Proof.* Consider the corner of a gate \(Y(v)\to X(a^+)\). At \(x=a\) the lower boundary jumps up to the height \(v\), and it stays there until \(x=r\), the right end of the horizontal sections just above \(v\). By regularity \(r\) is the same for all heights in a short interval above \(v\), and \(a<r\), as in the proof of [B, Lemma 1] with the axes exchanged. The term of this corner in \(\mathsf C[1]\) is \(\int\ell(q)\,dq\) at \((a,v^+)\), by [SB, (36c)]. Integrate \(-\partial_x\ell(q)=\int\mathcal D\,dp\) from [SB, (20)] over \(a<x<r\) on a section just above \(v\), with \(\ell=0\) at the right end, and let the height decrease to \(v\). Since \(0\le\mathcal D\le1/d\) and the order is constant between the lines through the gate coordinates, the limit exists and the term equals
\[
 \int_a^r\iint\mathcal D(x,l(x)^+,p,q)\,dp\,dq\,dx .
\]
By [PM, (2)], \(d\,\mathcal D\le1-(1-p)k\). Since \(\int dq/d=w(p)\),
\[
 \int\mathcal D(x,l(x)^+,p,q)\,dq\ \le\ w(p)-s\,k_-(p),
\]
and the right side is not negative. The intervals \((a,r)\) of different gates of this direction are disjoint. So we can integrate the right side over all \(x\), including the sections that enter through the outer side of the box. With \(\int w\,dp=\zeta(2)\) this gives \(\zeta(2)\) times the side on the \(X\) axis, minus the integral of \(s\,k_-\). Do the same for the gates of the other direction and add. \(\square\)

## 2. The entrance and the exit of a section

Fix a vertical section. Let \(\ell_+(q)=\ell(x,b(x)^-,q)\) be the trace of \(\ell\) at its exit and put
\[
 j=\int_0^1\ell_+(q)\,dq,\qquad \varrho=s+j,\qquad
 S=\int_0^1\big[1-(1-q)\,\ell_+(q)\big]\frac{dq}d,\qquad z=f(p)\ \text{ at the exit.}
\]
Here \(\varrho\) and \(S\) depend on \(p\). At the exit \(k=0\), so \(S\) is the trace of \(S_p\) there.

**Lemma 2.** For almost every section and almost every \(p\)
\[
 k_-(p)\ \ge\ \frac{S\,(1-z)}\varrho,\qquad\qquad
 \frac S\varrho\ \le\ \frac1{e^j-p}=\frac1{p\,(e^\varrho-1)} . \tag{3}
\]

*Proof.* **The first bound.** The regular derivative \(\partial_y\ell(q)\) is nonnegative by [SB, (36d)] with the axes exchanged, and the jumps of \(\ell\) in this direction are nonnegative by the discussion after it. Hence \(\ell(q)\le\ell_+(q)\) on the section. Thus \(\int\ell\,dq\le j\), whereas \(\int[1-(1-q)\ell]\,dq/d\ge S\). Now \(\int(1-p)\,dq/d=s\), and \(0\le\Delta\le f(p)\) in the notation of [PM, §1]. By [SB, (20) and (23)], almost everywhere on the section
\[
 \begin{aligned}
 -\partial_yk(p)&=\int\frac{1-(1-q)\ell}d\,dq-k(p)\int\Big[\frac{1-p}d+\ell\Big]dq\ \ge\ S-\varrho\,k(p),\\
 -\partial_yf(p)&=\int\Big[\frac{1-p}d+\ell\Big]\Delta\,dq\ \le\ \varrho\,f(p).
 \end{aligned}
\]
The functions \(k(p)\) and \(f(p)\) are absolutely continuous on the section, and \(S\) and \(\varrho\) do not depend on \(y\). Let \(h\) be the length of the section. With \(k=0\) at the exit and \(f=1\) at the entrance we get
\[
 k_-(p)\ \ge\ \frac S\varrho\,\big(1-e^{-\varrho h}\big),\qquad z\ \ge\ e^{-\varrho h}.
\]

**The second bound.** Put \(A=1-e^{-j}\) and \(\ell_0(q)=A/(1-Aq)\). Then \(\int\ell_0=j\), and \(\ell_0/(1+q\ell_0)=A\) for all \(q\). By [SB, §10.3] the function \(\ell(q)/(1+q\,\ell(q))\) is nonincreasing in \(q\), and so is \(\ell_+/(1+q\ell_+)\). For fixed \(q\) the map \(u\mapsto u/(1+qu)\) is increasing. So \(\ell_+-\ell_0\) has the sign of a nonincreasing function minus the constant \(A\). It changes sign at most once, from positive to negative, and its integral is zero. The weight \((1-q)/d\) is decreasing in \(q\). Subtract from it its value at the change of sign to see that
\[
 \int_0^1\big(\ell_+-\ell_0\big)\,\frac{1-q}d\,dq\ \ge\ 0 .
\]
If there is no change of sign, then \(\ell_+=\ell_0\) almost everywhere. Since \(1-(1-q)\ell_0=(1-A)/(1-Aq)\) and \(d=p+(1-p)q\), partial fractions give
\[
 S\ \le\ \int_0^1\frac{1-A}{(1-Aq)\,(p+(1-p)q)}\,dq=\frac{(1-A)\,(j+s)}{1-p+Ap}=\frac{\varrho}{e^j-p} .
\]
Finally \(p\,e^\varrho=e^j\). All the integrals are finite by [SB, (16) and (17)]. \(\square\)

## 3. The integral over the boundary

As in [RV, §6] put \(a_0=173/200\), \(\epsilon=3/2000\) and \(\bar\zeta=329/200\). Let \(0<\lambda_{\mathsf S},\lambda_{\mathsf C}<a_0\) be the slopes for the steps and for the corners. Let \(G_p(z)\) be either the function \(G_{t,p}(z)\) of [B, §3] for some \(0<t\le1\), or \(a_0z^2\). In this section and the next, \(G_p\) has only this meaning.

**Proposition 3.** Let \(\tau,\tau'>0\) be such that for all \(p,z\in[0,1]\)
\[
 \lambda_{\mathsf S}z-G_p(z)\ \le\ \tau,\qquad
 \lambda_{\mathsf S}z-G_p(z)\ \le\ \tau'\,(1-z), \tag{4}
\]
and put \(\vartheta=\lambda_{\mathsf C}^2/(4a_0)\). Then
\[
 \mathsf S\big[\lambda_{\mathsf S}z-G_p(z)\big]+\mathsf C\big[\lambda_{\mathsf C}z-a_0z^2\big]\ \le\ \Omega\,T,\qquad
 \Omega=\bar\zeta\,\vartheta+\frac{\tau\,\tau'}{2\,\vartheta}. \tag{5}
\]

*Proof.* Completing the square, \(\lambda_{\mathsf C}z-a_0z^2\le\vartheta\). So the second term of (5) is at most \(\vartheta\,\mathsf C[1]\), and we use (2). Consider the vertical sections. Those whose exit is on the outer side of the box contribute nothing to \(\mathsf S\), and in (2) they only have the term \(-\vartheta\,s\,k_-\le0\) besides the constant. The exits of the others form the horizontal steps. There the density of \(\mathsf S\) is \(S\,g\) with \(g=\lambda_{\mathsf S}z-G_p(z)\). By (3)
\[
 S\,g-\vartheta\,s\,k_-(p)\ \le\ \frac S\varrho\,\big[\varrho\,g-\vartheta\,s\,(1-z)\big]
 \ \le\ \frac{\tau\,\max\{0,\ \varrho-\vartheta s/\tau'\}}{p\,(e^\varrho-1)} . \tag{6}
\]
Since \(S\ge0\) by [PM, (2)], a nonpositive bracket gives a nonpositive contribution. For the last step it therefore suffices to consider a positive bracket. Then \(g>0\), and \(1-z\ge g/\tau'\) by (4). So the bracket is at most \(g\,(\varrho-\vartheta s/\tau')\), and \(g\le\tau\).

For \(x\ge0\) let
\[
 \Psi(x)=\sup_{h>0}\frac{\max\{0,h-x\}}{e^h-1}.
\]
On \(h>x>0\) the derivative vanishes at the unique \(h\) with \(h-x=1-e^{-h}\). Hence \(\Psi(x)=e^{-h}\) with \(x=h-1+e^{-h}\). For \(x=0\) this holds with \(h=0\) as a limit. The map \(h\mapsto h-1+e^{-h}\) is an increasing bijection of \([0,\infty)\), so
\[
 \int_0^\infty\Psi(x)\,dx=\int_0^\infty e^{-h}\,(1-e^{-h})\,dh=\frac12 .
\]
By (6) the integral over \(p\) for one section is at most
\[
 \tau\int_0^1\Psi\Big(\frac{\vartheta s}{\tau'}\Big)\frac{dp}p=\tau\int_0^\infty\Psi\Big(\frac{\vartheta s}{\tau'}\Big)ds=\frac{\tau\,\tau'}{2\,\vartheta} .
\]
The horizontal sections are treated in the same way with the axes exchanged. Integrate over all sections and use \(\zeta(2)<\bar\zeta\) in (2). \(\square\)

We have not used that the past and the future are independent in any sense, or that the corners and the steps have the same density.

## 4. The rows that open the gates

**Proposition 4.** With the notation of Proposition 3 consider
\[
 a=\varkappa\Big[a_0-\frac{\lambda_{\mathsf S}+\lambda_{\mathsf C}}2\Big],\qquad
 \sigma=\frac{\varkappa\,\Omega}2,\qquad L=\varkappa\,a_0 . \tag{7}
\]
Then (G+) holds in every regular corridor with both sides positive for the row \((m,a,\sigma,L)\) in these two cases.

1. \(G_p=G_{t,p}\) with \(0<t\le1\), and
\[
 m=\frac{2479/(10000\,t)+\epsilon}{1+\epsilon},\qquad \varkappa=\frac t{1+\epsilon}.
\]
2. \(G_p(z)=a_0z^2\), \(m\ge1/40\) and \(\varkappa=33/(100\,m\,a_0)\).

*Proof.* **The first case.** In [B, (7)] write \(-\mathsf S[G_{t,p}(z)]-a_0\,\mathsf C[z^2]\) as the left side of (5) minus \(\lambda_{\mathsf S}\mathsf S[z]+\lambda_{\mathsf C}\mathsf C[z]\). So
\[
 2\int\mathcal H[Z_t]\ \le\ 2a_0\mathcal B+a_0\zeta(2)E+\Omega\,T-\lambda_{\mathsf S}\,\mathsf S[z]-\lambda_{\mathsf C}\,\mathsf C[z] .
\]
We may apply (5) also to the reversed corridor \(P^\vee\) of [RV, §5], which is regular and has the same \(T\). Take the mean of both inequalities. By [RV, Lemma 6] and [B, (2)] the last two terms become \(-(\lambda_{\mathsf S}+\lambda_{\mathsf C})\,\mathcal B\), and \(\mathcal B,E,T\) are the same for both corridors. Insert the result in the mean of [B, (6)] for the two corridors, as in the proof of [RV, Proposition 7], and use \(\zeta(2)<2\).

**The second case.** Put \(A=33/(100\,m)=\varkappa a_0\). The proof of [B, Proposition 4], for the pair [B, (11)] and before \(z^2\) is bounded below by a linear function, gives
\[
 I\ \le\ mF+\frac A2\Big[2\mathcal B+\zeta(2)E-\mathsf S[z^2]-\mathsf C[z^2]\Big] .
\]
By (5) with \(G_p(z)=a_0z^2\),
\[
 -a_0\big(\mathsf S[z^2]+\mathsf C[z^2]\big)\ \le\ \Omega\,T-\lambda_{\mathsf S}\,\mathsf S[z]-\lambda_{\mathsf C}\,\mathsf C[z] .
\]
Insert this, take the mean with the inequality for \(P^\vee\), which has the same \(F\) and \(I\), and use \(\zeta(2)<2\). \(\square\)

In both cases \(a>0\), so [SB, Lemma 7] needs these rows only for regular corridors.

**How (4) is checked.** In the first case \(G_{t,p}\) is affine in \(p\), so it is enough to check \(p=0,1\). Let \(\tau\) be the larger of the two bounds for the maximum of \(\lambda_{\mathsf S}z-G_{t,i}(z)\), \(i=0,1\), obtained by the 28 bisections of [B, §4]. The second condition in (4) is \((\lambda_{\mathsf S}+\tau')z-G_{t,i}(z)\le\tau'\). It is checked with the same bisections for the slope \(\lambda_{\mathsf S}+\tau'<a_0\). In the second case take \(\tau=\lambda_{\mathsf S}^2/(4a_0)\) and check
\[
 (\lambda_{\mathsf S}+\tau')^2\ \le\ 4a_0\,\tau' . \tag{8}
\]

## 5. The two fields at a fixed point

From now on fix one of the 22 rows of [TP, §3], with \(m=1-\beta\), its constants on the 55 intervals and its cost \(\sigma\). Let \(X\) be its largest quotient at a node and \(Y\) the quotient for \(t\ge2^{20}\), in the third and fifth columns of the table there. As in [PM] put \(\bar p=1-p\), \(\bar q=1-q\) and \(d=1-\bar p\bar q\).

Let \(k(p),\ell(q)\ge0\) be measurable functions with \(\eta\ge0\). We call such a pair admissible. At a point of a corridor the fields of the future are an admissible pair, and they are the same for all the pure pairs of [PM, §2] and for all \(t\). For \(p,q\) in two of the intervals put
\[
 \begin{gathered}
 \tilde k=\min\{k(p),\lambda_p\},\qquad \tilde\ell=\min\{\ell(q),\lambda_q\},\\
 V_0=\max\big\{\varepsilon-\Pi_1,\ \varepsilon-\Pi_2,\ \varepsilon-\Pi(\tilde k,\tilde\ell)\big\},\qquad
 N_0(t)=\iint V_0\,d\nu\quad\text{with }\varepsilon=e^{-t(1/p-1)} .
 \end{gathered} \tag{9}
\]
Here \(\Pi_1,\Pi_2\) are the values [TP, (6)]. By [TP, Lemma 2], \(V_0\le V\).

**Lemma 5.** For every admissible pair, with \(k=k(p)\) and \(\ell=\ell(q)\),
\[
 \Pi(k,\ell)\ \ge\ \varepsilon-V_0+m\,\varepsilon\,d\,\big(k\ell-\tilde k\tilde\ell\big). \tag{10}
\]

*Proof.* This is the proof of [RV, Lemma 3] with \(V_0\) in place of \(V\). If \(k\le\lambda_p\) and \(\ell\le\lambda_q\), then (10) follows from (9). On the curve \(\eta=0\) that proof gives
\[
 \Pi\ \ge\ \Lambda_pk\,\Pi_1+\bar q\ell\,\Pi_2+m\,\varepsilon\,d\,k\ell,\qquad \Lambda_pk+\bar q\ell=1,
\]
and \(\Pi_1,\Pi_2\ge\varepsilon-V_0\). If \(k\le\lambda_p\) and \(\ell>\lambda_q\), fix \(k\) and move \(\ell\) from \(\lambda_q\) to the curve. If \(k>\lambda_p\), fix \(\ell\) and move \(k\) from \(\lambda_p\) to the curve, starting from one of the two cases already proved. In both steps \(\tilde k\) and \(\tilde\ell\) are constant, and so is \(V_0\). The other terms are affine in the coordinate that moves. The inequality holds at the ends, so it holds between them. \(\square\)

So it remains to bound \(N_0(t)\) for all admissible pairs. The function \(V\) of [TP] corresponds to choosing the worst \(\tilde k,\tilde\ell\) for each \(p\) and \(q\) separately, while in (9) \(\tilde k\) depends only on \(p\) and \(\tilde\ell\) only on \(q\).

## 6. The table that is already integrated

**The vertices.** Count both ends of each of the 55 intervals with the constants of that interval. This gives 110 indices \(a\) for \(p\) and 110 indices \(b\) for \(q\). Let \(w_a(p)\) be the linear function on the interval of \(a\) that is 1 at the end \(a\) and 0 at the other end, and let \(w_a=0\) outside this interval. For \(0\le h\le48\) let \(\varsigma_h(\varepsilon)\) be the continuous function on \([0,1]\) that is linear between multiples of \(1/48\), equal to 1 at \(h/48\) and to 0 at the other multiples.

At a shared cut use only one interval, consistently for each axis. These choices do not affect the integrals. For a vertex \(a,b\) take the four numbers [PM, (20)] after they have been rounded up to multiples of \(1/64000^2\), as in [PM, §7]. A hat denotes functions computed with these numbers and with the marks of the vertex. With the set \(\mathcal S\) of 24 segments of [TP, §2] put
\[
 \begin{aligned}
 \mathcal M_{abh}&=\frac h{48}-\min\Big\{\hat\Pi_1,\ \hat\Pi_2,\ \min_{\mathcal S}\hat\Pi\Big\}\quad\text{at }\varepsilon=\frac h{48},\\
 \mathcal M(p,q,\varepsilon)&=\sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\,\mathcal M_{abh}.
 \end{aligned} \tag{11}
\]
These minima are exact. The program of [TP] rounds them down, and rounds \(\mathcal M_{abh}\) up afterwards.

**Lemma 6.** We have \(0\le V\le\mathcal M\), and
\[
 \iint\mathcal M\,d\nu\ \le\ X\,E(t)\ \text{ at the 1682 nodes},\qquad
 \iint\mathcal M\,d\nu\ \le\ Y\,E(t)\ \text{ for }t\ge2^{20}. \tag{12}
\]

*Proof.* For a fixed vertex let \(\hat V(\varepsilon)\) be the maximum of \(\varepsilon-\hat\Pi_1\), \(\varepsilon-\hat\Pi_2\) and \(\varepsilon-\hat\Pi\) on \(\mathcal S\). As in [PM, §6] it is convex and nondecreasing in \(\varepsilon\), nonnegative, and zero at \(\varepsilon=0\). Rounding the four numbers up does not change this, since it only uses that they are nonnegative and that \(\hat\Pi_2\le\varepsilon\). So \(V\le\mathcal M\) by [PM, (21)] and by convexity in \(\varepsilon\). The piecewise linear interpolation \(\sum_h\varsigma_h\mathcal M_{abh}\) of \(\hat V\) has the same four properties.

The check of [TP, §3], described in [PM, §7], bounds the integral of the interpolation and not only that of \(V\). We go through its steps.

- For the grid in \(p\) it uses [PM, (22)]. This needs only that the function is convex and nondecreasing in \(\varepsilon\), so it holds for the interpolation. The other factors are nonnegative and do not involve \(V\).
- It then evaluates the interpolation at an upper bound for the exponential, with the values \(\mathcal M_{abh}\) rounded up. This can only increase the result.
- For the two strips of width \(2^{-46}\) it uses the bound 2 for the function. The program of Section 9 checks that \(\mathcal M_{abh}\le2\) for all vertices and \(1\le h\le48\), so \(\mathcal M\le2\).
- For \(t\ge2^{20}\) it uses [PM, (23)]. In the part \(t(1/p-1)\ge24\) one needs \(\mathcal M\le2\varepsilon\). This follows from \(\mathcal M\le2\) at \(\varepsilon=1\) by convexity. It also gives the bound \(4\varepsilon\) used at the end \(39/40\). In the other part the trapezoidal rule is applied to the interpolation composed with \(e^{-s}\), which is convex in \(s\).

Thus the same upper bounds for the numerators and lower bounds for the denominators apply to the interpolation. Rounding the quotients up as in [TP, §3] gives (12). \(\square\)

## 7. Two bounds with one field fixed

**Bernstein coefficients.** The lines at thirds of \([0,\lambda_p]\) and \([0,\lambda_q]\) divide the rectangle \(\mathcal Q\) into nine. On each of them \(\hat\Pi\) has degree at most two in \(k\) and in \(\ell\). Write it in the products of the bases \((1-u)^2,\ 2u(1-u),\ u^2\) of the two local coordinates. At a common side of two rectangles the coefficients agree. So on each axis we can number them from 0 to 6, where an even index is a line of the subdivision, and we get a matrix \((B_{ij})_{0\le i,j\le6}\) for each \(a,b,h\). The index \(i\) belongs to \(k\) and \(j\) to \(\ell\).

For seven numbers \(C=(C_0,\dots,C_6)\) let \(\mu(C)\) be the least value on \([0,1]\) of the three quadratic polynomials with Bernstein coefficients \((C_0,C_1,C_2)\), \((C_2,C_3,C_4)\) and \((C_4,C_5,C_6)\). Put
\[
 \begin{gathered}
 K_i=\min\{\hat\Pi_1,\hat\Pi_2,\mu(B_{i\,\cdot})\},\qquad L_j=\min\{\hat\Pi_1,\hat\Pi_2,\mu(B_{\cdot\,j})\},\\
 K_*=\min\{K_0,K_2,K_4,K_6,L_0,L_2,L_4,L_6\},\\
 D_{abh,i}=K_i-K_*,\qquad D'_{abh,j}=L_j-K_* .
 \end{gathered} \tag{13}
\]
For an even index the quadratic polynomials are the restrictions of \(\hat\Pi\) to the segments of \(\mathcal S\). Hence \(\mathcal M_{abh}=h/48-K_*\). For odd indices the differences can be negative. For \(h=0\) all of them are zero. Indeed \(\hat\Pi_1=\hat\Pi_2=0\) and \(\hat\Pi=\eta\,G_q\) at \(\varepsilon=0\). The coefficients of this product are nonnegative, because \(\eta\) is bilinear and nonnegative on \(\mathcal Q\) and \(G_q\) is linear and nonnegative on each third.

Given an admissible pair, let \(u_i(p)\) be the seven values at \(\tilde k\) of the basis functions in \(k\), with zeros for the indices outside the third that contains \(\tilde k\). Let \(v_j(q)\) be the corresponding values at \(\tilde\ell\). They are nonnegative and
\[
 \sum_iu_i(p)=\sum_jv_j(q)=1 .
\]

**Lemma 7.** For every admissible pair
\[
 \begin{aligned}
 \mathcal M-V_0&\ \ge\ \sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\sum_iu_i(p)\,D_{abh,i},\\
 \mathcal M-V_0&\ \ge\ \sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\sum_jv_j(q)\,D'_{abh,j}.
 \end{aligned} \tag{14}
\]

*Proof.* Fix \(p,q\) and the numbers \(\tilde k,\tilde\ell\). The rectangle \(\mathcal Q\) is the same for the whole cell of marks, and the interpolation in [PM, §6] holds for each fixed point of \(\mathcal Q\) separately. The three functions in (9) are convex in \(\varepsilon\). So \(V_0\) is at most the sum of \(w_aw_b\varsigma_h\) times
\[
 \frac h{48}-\min\{\hat\Pi_1,\hat\Pi_2,\hat\Pi(\tilde k,\tilde\ell)\}\quad\text{at }\varepsilon=\frac h{48} .
\]
At a vertex and at this \(\varepsilon\), \(\hat\Pi(\tilde k,\tilde\ell)=\sum_iu_i\sum_jv_jB_{ij}\ge\sum_iu_i\,\mu(B_{i\,\cdot})\). Hence the last minimum is at least \(\sum_iu_iK_i\), and in the same way at least \(\sum_jv_jL_j\). Subtract from (11), where \(\mathcal M_{abh}=h/48-K_*\). \(\square\)

The point is that \(u_i\) does not depend on \(q\), and \(v_j\) does not depend on \(p\).

## 8. Integrating the difference

Let \(p_a^+\) and \(q_b^+\) be the upper ends of the intervals of \(a\) and \(b\), let \(J_b\) be the length of the interval of \(b\), and put
\[
 C_{ab}=\frac{J_b}{2\,(p_a^++q_b^+-p_a^+q_b^+)} .
\]
Fix \(t\) and a measurable set \(R\) of marks \(p\), and let
\[
 W_{ah}=\int_Rw_a(p)\,\varsigma_h\big(e^{-t(1/p-1)}\big)\,dp . \tag{15}
\]

**Proposition 8.** For every admissible pair \(\iint(\mathcal M-V_0)\,d\nu\ge\max\{0,\mathcal G_k,\mathcal G_\ell\}\), where
\[
 \mathcal G_k=\sum_{a,h}W_{ah}\,\min_i\sum_bC_{ab}\,D_{abh,i},\qquad
 \mathcal G_\ell=\sum_b\min_j\sum_{a,h}W_{ah}\,C_{ab}\,D'_{abh,j}. \tag{16}
\]

*Proof.* We have \(\mathcal M-V_0\ge\mathcal M-V\ge0\). So we may restrict the integral to \(p\in R\) and replace \(1/d\) by its lower bound \(1/(p_a^++q_b^+-p_a^+q_b^+)\) on each cell. This bound is the same for the four vertices of the cell. We do this first and then use (14).

For \(\mathcal G_k\) integrate over \(q\), with \(\int w_b\,dq=J_b/2\). For each \(p\), \(a\) and \(h\) this leaves the mean, with the weights \(u_i(p)\), of the seven sums \(\sum_bC_{ab}D_{abh,i}\). It is at least their minimum. Then integrate over \(p\in R\). For \(\mathcal G_\ell\) fix \(q\) and integrate over \(p\in R\) first. For each \(b\) this leaves a mean with the weights \(v_j(q)\), which is at least the minimum over \(j\). Then integrate \(w_b\) over \(q\). \(\square\)

No positive parts are taken inside the sums in (16).

## 9. The finite calculation

For each of the 22 rows we compute a number \(g_0\ge0\) with
\[
 \iint(\mathcal M-V_0)\,d\nu\ \ge\ g_0\,E(t) \tag{17}
\]
for every admissible pair and for these values of \(t\): \(t=0\), the 1360 nodes with \(2^{-22}\le t<4096\), and all \(t\ge4096\). We also compute a number \(g_\infty\ge g_0\) such that (17) holds with \(g_\infty\) for \(t\ge4096\). The 1360 nodes are \(t=2^ij/40\) with \(-22\le i\le11\) and \(40\le j<80\). The program `entrance/prepare.py` computes the input with fractions from the constants of [TP], and `entrance/gain.cpp` does the rest with integers. We describe the calculation and the bounds for the errors.

**Input.** For each end \(a\) of an interval the input has the seven values of \(k\) with their index from 0 to 6, and the Bernstein coefficients of \(G\), \(\varphi\), \(\psi\) and \(\psi'=\gamma+\theta G\) on the thirds. The central coefficient of a quadratic polynomial is twice its value at the midpoint minus half the sum of its values at the ends. For an affine function it is the value at the midpoint. The input also has \(m\), \(\gamma\), \(\theta\) and the constant \(M_p\) of [TP, (4)], and for each vertex the four numbers [PM, (20)] rounded up. The values of \(k\) are exact with denominator \(6\cdot10^7\), the four numbers have denominator \(64000^2\), and \(m,\gamma,\theta\) are exact. The values of \(G,\varphi,\psi,\psi'\) and \(M_p\) are rounded down to multiples of \(10^{-9}\).

**The coefficients \(B_{ij}\).** By [PM, (8)], \(\hat\Pi\) is a polynomial of degree two in \(\varepsilon\) with coefficients
\[
 \begin{aligned}
 \varepsilon^0:&\quad \eta\,G_q,\\
 \varepsilon^1:&\quad \eta\,(G_p-\beta+\psi_p')+\Lambda_p(\varphi_p+\psi_p)+\Lambda_q\varphi_q-\hat\omega_q\psi_q,\\
 \varepsilon^2:&\quad -\eta\,\psi_p'-(\Lambda_p+\hat\omega_p)\,\psi_p .
 \end{aligned} \tag{18}
\]
The Bernstein coefficients of these products are found as follows. In a product with \(\eta\) both factors are affine along one axis. There an even index takes the product of the values, and an odd one takes half the sum of the two crossed products of the values at the neighbouring even indices. Along the other axis \(\eta\) is evaluated at the point with the given index. In the products of \(\Lambda_p\) and \(\Lambda_q\) with \(\varphi\) and \(\psi\) the two factors depend on different axes. For \(\hat\Pi_1\) and \(\hat\Pi_2\) use [TP, (6)].

**Errors.** Each of the three coefficients in \(\varepsilon\) is truncated to a multiple of \(10^{-9}\). On \(\mathcal Q\) we have \(0\le\eta\le1\), and \(\Lambda_p\), \(\Lambda_q\) and the four rounded numbers are in \([0,2]\). An input that is rounded down has an error less than one unit. So the errors in the three coefficients are at most 2, 11 and 6 units of \(10^{-9}\), including the truncation. The same bounds hold for \(\hat\Pi_1\) and \(\hat\Pi_2\), since \(\bar p,\bar q,\theta\le1\). For each \(\varepsilon=h/48\) the polynomial is evaluated and truncated to a multiple of \(10^{-8}\). The error is less than \(1.9+1<3\) units of \(10^{-8}\).

For three coefficients \(x,y,z\) in units of \(10^{-8}\), the minimum of the quadratic polynomial is \(\min(x,z)\) if \(y\ge\min(x,z)\), and otherwise
\[
 y+\frac{(x-y)(z-y)}{x+z-2y},
\]
which is rounded down. Taking a minimum does not increase a uniform error, and neither does changing Bernstein coefficients into values. So each \(K_i\), \(L_j\) and \(K_*\) has an error less than 4 units, and each difference in (13) an error less than 8. The program subtracts 12 units from every computed difference. The result is a lower bound for \(D_{abh,i}\) or \(D'_{abh,j}\). It is multiplied by \(C_{ab}\) and rounded down, also when it is negative. For \(h=0\) the differences are zero and are not computed. The program checks that the computed value of \(K_*\) is at least \(-10^8+10\) units. This gives \(\mathcal M_{abh}\le2\), which was used in Lemma 6.

**From the differences to \(g_0\).** Each weight \(W_{ah}\) in (15) is enclosed between two multiples of \(2^{-31}\). A factor that is nonnegative is multiplied by the lower bound of its weight and a negative one by the upper bound. The larger of 0, \(\mathcal G_k\) and \(\mathcal G_\ell\) is divided by an upper bound for \(E(t)\), and the quotient is rounded down to a multiple of \(10^{-8}\). For \(t>3\) the program omits \(\mathcal G_\ell\). There are three cases for the weights and for \(E(t)\).

1. *The value \(t=0\).* Here \(\varepsilon=1\) and \(R=[0,1]\). So \(W_{a,48}\) is half the length of the interval of \(a\) and the other weights are zero. We have \(E(0)=\zeta(2)<1.645\).

2. *The nodes \(2^{-22}\le t<4096\).* Put \(n=48\cdot32=1536\), \(z_i=\ln(n/i)\) and \(p_i=t/(t+z_i)\) for \(1\le i\le n\), and \(p_0=0\). For \(p_i\le p\le p_{i+1}\) we have \(i/n\le\varepsilon\le(i+1)/n\). For \(i\ge1\) take the interval from an upper bound for \(p_i\) to a lower bound for \(p_{i+1}\). Their union is \(R\). Cut these intervals at the ends of the 55 intervals. On each piece the integral of \(w_a\) is known exactly, and it is multiplied by the least or the greatest value of \(\varsigma_h\) on \([i/n,(i+1)/n]\).

   For the denominator, \(E(t)=\int_0^1\varepsilon\,w(p)\,dp\) with \(w(p)=-\ln p/(1-p)\), which is decreasing. For every \(i\ge0\), multiply the bound \((i+1)/n\) on \([p_i,p_{i+1}]\) by an upper bound on the integral of \(w\) over an enclosing interval. On each of the 55 intervals except the first use the value of \(w\) at the lower end. The first interval is \([0,1/64000]\), where \(\varepsilon\le1\) and the integral of \(w\) is at most \((1+\ln64000)/63999\le14/64000\). The program takes the least of this bound, \(1.645\) and \(1/t\). The last one holds because \(\nu\) has density at most 1 in \(\xi\) and \(q\).

3. *All \(t\ge4096\) at once.* Multiply the numerator and the denominator by \(t\) and use the variable \(z=t(1/p-1)\) with \(0\le z\le\ln n<8\). Then \(t\,dp=-p^2\,dz\) and \(499/500\le p\le1\). So only the last interval \([39/40,1]\) matters. There the weight \(w_a\) of the lower end is between 0 and \(2/25\), and that of the upper end is between \(23/25\) and 1. These bounds, those for \(p^2\) and those of case 2 for \(\varsigma_h\) on each \([z_{i+1},z_i]\) with \(1\le i<n\) enclose \(t\,W_{ah}\) for all these \(t\). The program uses \(\mathcal G_k\) and \(t\,E(t)\le1\). The result is \(g_\infty\).

The number \(g_0\) is the least of the 1362 lower bounds, from \(t=0\), the 1360 nodes and case 3.

**Logarithms and lengths.** To bound \(\ln x\) divide \(x\) by a power of two to get \(1\le x\le2\), and put \(v=(x-1)/(x+1)\). The sum of the terms \(2v^i/i\) for odd \(i\) from 1 to 39 is a lower bound, and the rest is at most \(2v^{41}/[41(1-v^2)]\). The numbers \(z_i\) are rounded outwards to multiples of \(1/(40\cdot2^{42})\). In these units all the nodes are integers. The points \(p_i\), the integrals of \(w_a\) and the lengths in \(z\) are rounded outwards to multiples of \(1/(64000\cdot2^{32})\). The upper bounds for \(w\) at the ends of the intervals and those for \(E(t)\) are rounded up to multiples of \(10^{-8}\).

**Integer sizes.** The program uses signed integers of 64 and 128 bits. These bounds show that nothing overflows. The program also checks the ranges that they use.

- The denominator of \(\eta\) is \(B=64000^2\,(6\cdot10^7)^2<1.5\cdot10^{25}\). The numerators of the coefficients (18) are less than \(100\,B\cdot10^9<2^{127}\) in absolute value. The factors formed with 64 bits before they are widened are at most \(2\cdot64000^2\cdot10^9<2^{63}\).
- In units of \(10^{-9}\) the coefficients in \(\varepsilon\) are at most \(32\cdot10^9\) in absolute value, which leaves room for the evaluation at \(h/48\). The values in units of \(10^{-8}\) are at most \(12\cdot10^8\), so the product in the formula for the minimum is at most \((24\cdot10^8)^2<2^{63}\).
- The products of \(C_{ab}\) and the differences for \(\mathcal G_\ell\) are less than \(10^8\) in absolute value, and the sum of the upper bounds for the weights is less than \(2\cdot2^{31}\).
- Before the weights are converted to units of \(2^{-31}\) they come from disjoint intervals of total length at most 1, or at most 8 in the variable \(z\), with the scale \(32\cdot64000\cdot2^{32}\). Twice the last bound still fits in 64 bits. In the units above \(t\le4096\cdot40\cdot2^{42}<2^{63}\), and its product with \(64000\cdot2^{32}\) is formed with 128 bits.
- The sums for \(\mathcal G_k\) are multiplied by \(10^8\) before the last division. The absolute value of the product is at most \(110\cdot8\cdot10^8\cdot20\cdot2^{31}\cdot10^8<2^{127}\).

**The results.** The output is in the file `entrance/gains.txt`, with one line for each row and SHA-256 digest

`d279696f1508c3dae1a46093cbc91f8abdd65a8715be0b6509b6b07bd53ff5d5`

The numbers after `tail`, `beta` and `gain` are \(10^8g_\infty\), \(100\beta\) and \(10^8g_0\). The number after `node` is the index of the case that gives \(g_0\), where 0 is \(t=0\) and 1 to 1360 are the positive nodes below 4096 in increasing order. Index 1361 denotes the tail. The flag `k` compares the computed lower bounds, taking zero for the omitted term when \(t>3\). It is 1 if the bound for \(\mathcal G_k\) is at least that for \(\mathcal G_\ell\), and 0 otherwise. The values of \(g_0\) and \(g_\infty\) are in the first table of Section 11.

## 10. The 22 rows that keep the gates

Put \(X'=X-g_0\) and \(Y'=Y-g_\infty\). Let \(\beta_*\) be the number of [MG, (3)], and let \(\lambda_*\) be the largest \(\lambda_i\) of the 55 intervals, as in [RV, §3].

**Proposition 9.** Let
\[
 \delta=1-\max\Big\{Y',\ X'+\frac{X'-\beta_*}{6560}\Big\},\qquad \mu=\frac{12\,\lambda_*}{6+23\,\lambda_*} . \tag{19}
\]
If \(\beta_*<X'\) and \(0<\delta<m\), then the row \((m',0,\sigma',0)\) with
\[
 m'=\frac{m-\delta(1-\mu)}{1+\delta\mu},\qquad \sigma'=\frac\sigma{1+\delta\mu} \tag{20}
\]
satisfies (G+) of [SB, §10.1], in all corridors.

*Proof.* **All values of \(t\).** Fix an admissible pair. By (12) and (17), \(N_0(t)\le X'E(t)\) at the 1682 nodes, including those with \(t\ge4096\), and \(N_0(t)\le Y'E(t)\) for \(t\ge2^{20}\). As in [MG, §1], \(\varepsilon-\Pi_2\ge\beta_*\varepsilon\), so \(V_0-\beta_*\varepsilon\) is nonnegative. For fixed marks and fixed \(\tilde k,\tilde\ell\) it is convex in \(\varepsilon\). It is zero at \(\varepsilon=0\), because \(\Pi_1=\Pi_2=0\) and \(\Pi(\tilde k,\tilde\ell)=\eta\,G_q\ge0\) there. These are the properties of \(V\) used in the proof of [MG, Lemma 1], where the interpolation in \(t\) is made with the same pair at both nodes. That proof with \(X',Y'\) in place of \(X,Y\) gives
\[
 N_0(t)\ \le\ (1-\delta)\,E(t)\qquad(t\ge0). \tag{21}
\]
The number \(\delta\) does not depend on the pair.

**The growth inequality.** We follow the proof of [RV, Proposition 5]. The case of a side equal to zero is trivial. At almost every point of \(\mathcal R\) the fields \(k(p)\) and \(\ell(q)\) are an admissible pair. For a pure pair of the first kind with \(t<\infty\), (10) and (21) give the lower bound
\[
 E(t)-N_0(t)+m\iint\varepsilon\,\big(k\ell-\tilde k\tilde\ell\big)\,dp\,dq\ \ge\ \delta\,E(t)+m\iint\varepsilon\,\big(k\ell-\hat k\hat\ell\big)\,dp\,dq
\]
for the integral of \(\Pi\) with respect to \(\nu\), where \(\hat k=\min(k,\lambda_*)\ge\tilde k\) and \(\hat\ell=\min(\ell,\lambda_*)\ge\tilde\ell\). For the second kind exchange the axes. The pair \((\ell,k)\) is also admissible, and (21) holds for it. For \(t=\infty\) use \(\Pi\ge0\) as before. This gives [RV, (12)] with the new \(\delta\), and the rest of that proof does not change. \(\square\)

## 11. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 101 rows in this order.

1. The 22 rows (20), in increasing order of \(\beta\).
2. The 35 rows of the first case of Proposition 4, with the values of \(t\), \(\lambda_{\mathsf S}\), \(\lambda_{\mathsf C}\) and \(\tau'\) in the second table below.
3. The 44 rows of the second case, with the values of \(m\), \(\lambda_{\mathsf S}\), \(\lambda_{\mathsf C}\) and \(\tau'\) in the third table.

The rows of items 2 and 3 keep their positive fourth coordinate \(L\).

**What the rows need.** The rows of item 1 depend on the analytic part of [PM], [TP], [MG] and [RV, §§3–4], on the finite check of [TP, §3] and on the finite calculation of Section 9. Those of item 2 depend on [B, §§1–4], [RV, §5] and the estimate (A) of [U, §§1–4] with the certificates of [S]. Those of item 3 depend on [B, §§1–6], with the reductions of [SB, §10] and the finite check of [B, §5] with its subdivision trees, and on [RV, §5]. Items 2 and 3 use the calculations at the gates in [SB, §§10.2–10.3] and the bound \(\zeta(2)<329/200\), verified in [PM, §8].

**The quotient.** The 102 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 90239,\ 153587,\ 201038,\ 240434,\ 275586,\ 308069,\ 338455,\ 367293,\ 394801,\ 421043,\ 447750,\\
 473289,\ 498253,\ 522542,\ 545883,\ 568564,\ 590437,\ 612086,\ 631643,\ 650954,\ 668967,\ 685678,\\
 730292,\ 732309,\ 734534,\ 736697,\ 738785,\ 740812,\ 742778,\ 744677,\ 746512,\ 748290,\ 750012,\\
 751684,\ 753305,\ 754881,\ 756470,\ 759266,\ 761840,\ 764231,\ 766527,\ 768810,\ 771061,\ 773314,\\
 775600,\ 777866,\ 780108,\ 782333,\ 784589,\ 786863,\ 789141,\ 791437,\ 793715,\ 795985,\ 798267,\\
 800537,\ 802772,\ 804986,\ 805701,\ 806585,\ 807461,\ 808325,\ 809182,\ 810027,\ 810857,\ 811677,\\
 812484,\ 813278,\ 814061,\ 814830,\ 815584,\ 816326,\ 817054,\ 817767,\ 818465,\ 819148,\ 819815,\\
 820466,\ 821101,\ 821719,\ 822320,\ 822903,\ 823468,\ 824015,\ 824543,\ 825051,\ 825540,\ 826008,\\
 826456,\ 826882,\ 827286,\ 827668,\ 828027,\ 828362,\ 828673,\ 828959,\ 829154,\ 829278,\ 829396,\\
 829693,\ 829994,\ 830301 .
 \end{gathered} \tag{22}
\]
The first is \(d_0\). Compute the quotient [PM, (25)] by the recursion of [PM, §8], with the same enclosures and rounding. The final value of \(\rho\) is now \(0.830301\). The endpoint \(e_0\) is a fraction that the programs print. It satisfies \(0.98822<e_0<0.98823\), so \(e_0<1\) as the lemma requires. The lower bound for the quotient, multiplied by \(10^{16}\) and rounded down, is \(4010393296125924\). This proves (1).

**The data.** The file `entrance/data.json` has the partition points and the parameters of the rows of items 2 and 3. Its SHA-256 digest is

`8c8996cc979f8e57fdd6403263a3cd862632fc63e987422be4a230389ac09448`

The field `KNOTS` has the values (22). The fields `TS` and `MS` have \(t\) for item 2 and \(m\) for item 3. The fields `STEP`, `CORNER` and `U8` have \(\lambda_{\mathsf S}\), \(\lambda_{\mathsf C}\) and \(\tau'\) for the 79 rows of items 2 and 3 together, in this order. The slopes, \(t\) and \(m\) are in units of \(10^{-6}\), and \(\tau'\) in units of \(10^{-8}\).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B entrance/verify.py
python3 -I -B entrance/independent/check.py
```

The first program computes the 101 rows and the quotient. It takes \(g_0\) and \(g_\infty\) from `entrance/gains.txt`. The second program is a separate evaluation of the rows and the quotient. Neither of them repeats the calculation of Section 9. The following commands do. They need a C++17 compiler with integers of 128 bits.

```sh
g++ -std=c++17 -O3 entrance/gain.cpp -o gain
python3 -I -B entrance/prepare.py | ./gain
```

The output must be the 22 lines of `entrance/gains.txt`. A separate check converts point samples to Bernstein coefficients and bounds both savings again. Its commands are in `entrance/independent/README.md`.

None of these programs repeats the finite check of [TP]. For this run `thirds/quadrature.py`. They do not repeat the checks of the subdivision trees of [B] or of the certificates of [S] and [U], and they do not check the proofs of Sections 1 to 8 and 10. See `entrance/README.md` for the inputs and for the earlier checks on which the result relies.

**The first 22 rows.** The columns \(\beta\), \(g_0\) and \(g_\infty\) of the next table are exact. The others are rounded, \(\delta\) down and \(m'\), \(\sigma'\) up. The evaluation uses the exact fractions. The numbers \(\sigma\), \(X\) and \(Y\) are in the table of [TP, §3], and \(\lambda_*\) is in the first table of [RV, §7]. The conditions of Proposition 9 are checked with fractions.

| \(100\beta\) | \(10^8g_0\) | \(10^8g_\infty\) | \(\delta\) | \(m'\) | \(\sigma'\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 702 | 3699 | 0.000532141599 | 0.969468966209 | 0.00014376610450 |
| 6 | 4849 | 11412 | 0.000494496572 | 0.939509330388 | 0.00055196023635 |
| 9 | 9179 | 11797 | 0.000467240779 | 0.909539859986 | 0.00125401084379 |
| 12 | 17923 | 21939 | 0.000503795799 | 0.879508294880 | 0.00226222021666 |
| 15 | 31917 | 36895 | 0.000605217351 | 0.849415246524 | 0.00359177085251 |
| 18 | 48496 | 51914 | 0.000717910222 | 0.819313891757 | 0.00525808755735 |
| 21 | 64963 | 68550 | 0.000827313950 | 0.789218374858 | 0.00727613413428 |
| 24 | 84343 | 92385 | 0.001103613095 | 0.758969869538 | 0.00967120167711 |
| 27 | 102996 | 131607 | 0.001253447428 | 0.728844612321 | 0.01243778995748 |
| 30 | 121792 | 163451 | 0.001476979843 | 0.698656195823 | 0.01560216941185 |
| 33 | 133654 | 197362 | 0.001546567187 | 0.668609831697 | 0.01918521634315 |
| 36 | 156788 | 234217 | 0.001732509150 | 0.638461208040 | 0.02320347201290 |
| 39 | 176633 | 258687 | 0.002100232801 | 0.608156964088 | 0.02770205919731 |
| 42 | 185865 | 287138 | 0.002190974556 | 0.578100817476 | 0.03264467494317 |
| 45 | 202631 | 325768 | 0.002364602513 | 0.547975490587 | 0.03805948888309 |
| 48 | 203027 | 366266 | 0.002388433023 | 0.517981159524 | 0.04396014476348 |
| 51 | 205207 | 427096 | 0.002463462566 | 0.487944161854 | 0.05035327016442 |
| 54 | 197677 | 492783 | 0.002585341377 | 0.457871522626 | 0.05727888069307 |
| 57 | 195236 | 496294 | 0.002631375750 | 0.427864374731 | 0.06465308787783 |
| 60 | 201047 | 501249 | 0.002737275169 | 0.397810404177 | 0.07250614313310 |
| 63 | 221289 | 490135 | 0.002966267493 | 0.367669707910 | 0.08081784770507 |
| 66 | 233716 | 457745 | 0.003107086850 | 0.337610962710 | 0.08957564189502 |

**The 35 rows with a scaled past.** In this table and the next, \(t\), \(m\), \(\lambda_{\mathsf S}\) and \(\lambda_{\mathsf C}\) are in units of \(10^{-6}\), \(\tau'\) in units of \(10^{-8}\) and \(\sigma\) in units of \(10^{-14}\). The numbers \(\tau\) and the conditions (4) are obtained as at the end of Section 4, and \(\sigma\) in (7) is rounded up. The order is down the left half and then the right half.

| \(t\) | \(\lambda_{\mathsf S}\) | \(\lambda_{\mathsf C}\) | \(\tau'\) | \(\sigma\) | \(t\) | \(\lambda_{\mathsf S}\) | \(\lambda_{\mathsf C}\) | \(\tau'\) | \(\sigma\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 813333 | 90989 | 204379 | 1082742 | 969628654286 | 1000000 | 45246 | 126113 | 366096 | 441187915440 |
| 826667 | 88017 | 199899 | 1031514 | 941941377041 | 1000000 | 43185 | 121362 | 336336 | 407881987535 |
| 840000 | 84730 | 194998 | 974364 | 909062267775 | 1000000 | 41252 | 116733 | 309371 | 376954228606 |
| 853333 | 81805 | 190490 | 925512 | 880353646214 | 1000000 | 39235 | 111955 | 282231 | 346132625831 |
| 866667 | 78863 | 185997 | 876943 | 851121557105 | 1000000 | 37264 | 107182 | 256712 | 316762992249 |
| 880000 | 76016 | 181622 | 830886 | 822723881857 | 1000000 | 35343 | 102454 | 232814 | 289006869351 |
| 893333 | 73200 | 177306 | 786011 | 794433475641 | 1000000 | 33469 | 97767 | 210449 | 262795427182 |
| 906667 | 70647 | 173288 | 746688 | 769126322842 | 1000000 | 31636 | 93081 | 189498 | 237919071475 |
| 920000 | 68098 | 169299 | 707837 | 743606493892 | 1000000 | 29742 | 88264 | 168833 | 213535533292 |
| 933333 | 65710 | 165498 | 672339 | 719792915783 | 1000000 | 27933 | 83497 | 150053 | 190858910371 |
| 946667 | 63370 | 161765 | 638021 | 696300381366 | 1000000 | 26092 | 78645 | 131924 | 169025640721 |
| 960000 | 61102 | 158121 | 605273 | 673411554976 | 1000000 | 24298 | 73808 | 115240 | 148646353994 |
| 973333 | 58945 | 154608 | 574725 | 651615180234 | 1000000 | 22554 | 69010 | 99973 | 129771966887 |
| 986667 | 56816 | 151104 | 544870 | 629721315952 | 1000000 | 20833 | 64198 | 85854 | 112155221220 |
| 1000000 | 54162 | 146338 | 506394 | 597260663734 | 1000000 | 19112 | 59352 | 72703 | 95698568063 |
| 1000000 | 51671 | 140783 | 465351 | 551986679608 | 1000000 | 17472 | 54601 | 61096 | 80898574633 |
| 1000000 | 49400 | 135660 | 429166 | 511841904104 | 1000000 | 15860 | 49893 | 50592 | 67452632148 |
| 1000000 | 47292 | 130838 | 396651 | 475495899002 | | | | | |

**The 44 rows with a quadratic function.** The units and the order are the same. Here \(\tau=\lambda_{\mathsf S}^2/(4a_0)\), and condition (8) is checked with fractions. As before, \(a\) and \(L\) follow from (7).

| \(m\) | \(\lambda_{\mathsf S}\) | \(\lambda_{\mathsf C}\) | \(\tau'\) | \(\sigma\) | \(m\) | \(\lambda_{\mathsf S}\) | \(\lambda_{\mathsf C}\) | \(\tau'\) | \(\sigma\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 156667 | 61453 | 60536 | 113206 | 283153948408 | 83333 | 20188 | 19722 | 11920 | 56624362027 |
| 153333 | 59439 | 58539 | 105778 | 270515192183 | 80000 | 18750 | 18305 | 10274 | 50835963255 |
| 150000 | 57225 | 56346 | 97912 | 256165699315 | 76667 | 17327 | 16914 | 8767 | 45286385929 |
| 146667 | 55210 | 54295 | 91027 | 243488116001 | 73333 | 15952 | 15570 | 7425 | 40116758453 |
| 143333 | 53042 | 52152 | 83908 | 229844544687 | 70000 | 14626 | 14274 | 6237 | 35319050663 |
| 140000 | 50862 | 50010 | 77051 | 216305732158 | 66667 | 13350 | 13026 | 5193 | 30885189309 |
| 136667 | 48758 | 47931 | 70718 | 203519491445 | 63333 | 12158 | 11851 | 4304 | 26932907904 |
| 133333 | 46833 | 45983 | 65169 | 192174472214 | 60000 | 10981 | 10703 | 3509 | 23186212281 |
| 130000 | 44714 | 43917 | 59330 | 179670964593 | 56667 | 9857 | 9606 | 2826 | 19775918947 |
| 126667 | 42839 | 42025 | 54397 | 169008378720 | 53333 | 8787 | 8562 | 2244 | 16692210254 |
| 123333 | 40859 | 40074 | 49426 | 157821611560 | 50000 | 7772 | 7573 | 1755 | 13928098125 |
| 120000 | 38883 | 38139 | 44708 | 146863384089 | 46667 | 6814 | 6638 | 1349 | 11468084650 |
| 116667 | 37092 | 36338 | 40641 | 137260804301 | 43333 | 5922 | 5766 | 1019 | 9323874936 |
| 113333 | 35215 | 34493 | 36591 | 127301625242 | 40000 | 5078 | 4944 | 749 | 7425878929 |
| 110000 | 33375 | 32685 | 32831 | 117757630075 | 36667 | 4294 | 4181 | 536 | 5794158947 |
| 106667 | 31574 | 30915 | 29352 | 108633746189 | 33333 | 3572 | 3477 | 371 | 4409560351 |
| 103333 | 29859 | 29216 | 26224 | 100195231890 | 30000 | 2991 | 2912 | 261 | 3438817496 |
| 100000 | 28135 | 27525 | 23259 | 91886367873 | 28333 | 2607 | 2537 | 198 | 2763987799 |
| 96667 | 26452 | 25874 | 20540 | 83987951446 | 26667 | 2316 | 2254 | 157 | 2320624719 |
| 93333 | 24859 | 24297 | 18123 | 76748744048 | 25000 | 1821 | 1772 | 97 | 1529862696 |
| 90000 | 23258 | 22728 | 15849 | 69640140864 | 25000 | 1105 | 1076 | 37 | 568860507 |
| 86667 | 21700 | 21203 | 13784 | 62931925448 | 25000 | 372 | 362 | 6 | 71709621 |

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the analytic part of [PM], [TP], [MG], [B] and [RV], on the computer-checked inequalities of [TP], [S], [U] and [B], and on the finite calculation of Section 9. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[RV] A. Perez-Valseca. [*Reversed corridors and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/reversal/reversal.pdf), release 2.14.0.

[MG] A. Perez-Valseca. [*Quadrature margins and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/margins/margins.pdf), release 2.14.0.

[TP] A. Perez-Valseca. [*Three-piece weights and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/thirds/thirds.pdf), release 2.14.0.

[PM] A. Perez-Valseca. [*Paired marks and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/paired/paired.pdf), release 2.14.0.

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/sharper-bounds/sharper-bounds.pdf), release 2.14.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/supplement/supplement.pdf), release 2.14.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/updates/updates.pdf), release 2.14.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.14.0/boundary/boundary.pdf), release 2.14.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
