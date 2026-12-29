# Boundary terms and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [M] in release 2.6.0 gives \(c\ge0.3961136913617790\). We prove
\[
  c\ \ge\ 0.3968372224337999\ >\ 0.39683 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.39683<c<0.44320\). The proof of (1) does not use the upper bound. All decimals in inequalities are exact.

**What changes.** The proof in [M] ends with two rows of the growth inequality (G+) that open the gates of a corridor. Their proofs bound the flow out of the region at each gate and discard a quadratic remainder. We keep this remainder. A linear lower bound for it lowers the coefficient of the opening in exchange for a small multiple of the length of the box. For the first of the two rows we also scale the measures that describe the past, which gives rows with larger \(m\). The second row is replaced by a family from one new pair in the quadratic test of [SB, §10]. For that pair we use that the test function is the sum of a function of \(p\) and a function of \(q\), which allows a correction with zero integral. In all, 29 rows take the place of two. We also use a slightly smaller constant in the bound for the mean of [M].

Sections 1 to 4 treat the first family and Sections 5 and 6 the second. Section 7 changes the constant of [M], and Section 8 evaluates the bound.

## 1. Two measures on the boundary

We use the notation of [SB, §§6–10] and [S, §1]. Integrals over the marks \(p,q\) are over \((0,1)\), and \(d=p+q-pq\). A corridor has mass \(C\), and \(F=\ln C\), \(I=D_{\mathrm{tot}}-F\). The number \(T\) is the sum of the two side lengths, \(\mathcal B\) the derivative of \(F\) when both walls move outwards at speed \(1/2\), and \(E\) the sum of the four extreme lengths on the outer sides. A row \((m,a,\sigma,L)\) satisfies (G+) if
\[
 I\le mF+a\mathcal B+\sigma T+LE .
\]
Until Section 7 all corridors are regular, both sides are positive and \(a>0\). This is what [SB, Lemma 7] requires of such rows.

The density is \(\mathcal D\), with \(S_p=\int\mathcal D\,dq\) and \(T_q=\int\mathcal D\,dp\). As in [S, §1] write \(f(p)\) and \(f'(q)\) for the two fields of the past, \(e_p=1-f(p)\), \(r_q=1-f'(q)\) and \(h=1-e_p-r_q\). In [SB, (22)] the field \(f'\) is called \(h\) and our \(h\) is called \(\Delta\). We have \(0\le h\le\min(f,f')\). Put
\[
 w(p)=\int\frac{dq}d=\frac{-\ln p}{1-p},\qquad \bar\zeta=\frac{329}{200}.
\]
Then \(S_p\le w(p)\) by [SB, (20) and Lemma 4]. Also \(\int(1-p)w=1\), \(\int w=\zeta(2)\) and \(\int pw=\zeta(2)-1\), and \(\zeta(2)<\bar\zeta\) by [M, §2].

A gate \(X(c_0)\to Y(v^+)\) gives a horizontal step at height \(v\) on the upper boundary, which ends at the corner \((c_0,v)\). For a function \(H(p,z)\) define
\[
 \mathsf S[H]=\sum\iint H(p,f(p))\,S_p\,dp\,dx,\qquad
 \mathsf C[H]=\sum\int H(p,f(p))\,k(p)\,dp .
\]
The first sum is over these steps, with traces from inside the region. The second is over their corners, with \(f(p)\) at \((c_0,v)\) and \(k(p)\) at \((c_0^+,v)\). Both sums also include the corresponding terms for the gates of the other direction, with the axes exchanged. They have \(H(q,f'(q))\) with \(T_q\) and \(\ell(q)\). The outer sides of the box are not included. We write \(\mathsf S[z]\) for the function \(H(p,z)=z\), and similarly for other expressions in \(p\) and \(z\). The first variation [SB, (36c)] is
\[
 \mathsf S[z]+\mathsf C[z]=2\mathcal B . \tag{2}
\]

**Lemma 1.** For every measurable \(\varphi\ge0\) of the mark alone,
\[
 \mathsf S[\varphi]\le T\int\varphi w,\qquad \mathsf C[\varphi]\le T\int\varphi w . \tag{3}
\]

*Proof.* The horizontal steps have total length at most the side on the \(X\) axis, and the vertical ones at most that on the \(Y\) axis. With \(S_p\le w(p)\), and the same for \(T_q\), this gives the first bound.

For the second, let \(b(x)\) be the upper end of the vertical section at \(x\). The gate \(X(c_0)\to Y(v^+)\) is undominated, so \(b(c_0^-)=v<b(c_0^+)\). Indeed the other gates still restricting the upper boundary just to the left have strictly greater heights. The lower boundary at \(c_0^+\) is strictly below \(v\). Otherwise a gate \(Y(v')\to X(c'^+)\) would have \(v'\ge v\) and \(c'\le c_0\). Regularity makes both inequalities strict, leaving no admissible section between \(c'\) and \(c_0\).

On almost every section just to the right of \(c_0\), integrate \(-\partial_yk=S_p\) of [SB, (20)] from \(v\) to the upper end, where \(k=0\). Taking the right trace gives
\[
 k(p)(c_0^+,v)\le[b(c_0^+)-v]\,w(p).
\]
Since \(b\) is monotone, the intervals \((v,b(c_0^+))\) of different gates are disjoint. Their total length is at most the side on the \(Y\) axis. For the other direction the sum is at most the side on the \(X\) axis. \(\square\)

## 2. Scaling the past in the local test

Put
\[
 a_0=\frac{173}{200},\qquad \epsilon=\frac3{2000},\qquad m_0=\frac{497}{2000},\qquad \delta=\frac3{5000}.
\]
For a polynomial \(Y(p,e)\) let \(\mathcal H[Y]=\int H_q\,dq+\int H_p\,dp\) be the sum of [S, (1)] with \(a=a_0\) and with \(Y\) in place of the polynomial there. Explicitly, with \(\langle\cdot\rangle=\int\cdot\,dp\), \(Y_q=Y(q,r_q)\) and \(Y'_q=\partial_eY(q,r_q)\),
\[
 \begin{aligned}
 H_q={}&\tfrac12(a_0+Y_q)\,T_q\langle b_qh^2\rangle+\tfrac12(a_0-Y_q)\langle b_pK_ph^2\rangle\\
  &+\tfrac12Y'_qV_q\langle\mathcal Dh^2\rangle+Y_q\langle\mathcal Dh(X-V_q)\rangle,
 \end{aligned} \tag{4}
\]
where \(V_q=\langle b_qh\rangle\) and
\[
 X(p)=\int\big(h(p,q)-h(z,q)\big)\Big[\frac1{p-z}-k(z)\Big]dz .
\]
Exchange the axes, and with them \(e\) and \(r\), to get \(H_p\). The polynomial \(Z(p,e)\) of [S, §1] interpolates linearly in \(p\) between two rows of Bernstein coefficients of degree five in \(e\), which are
\[
 10^{-5}\begin{pmatrix}0&26299&26299&26299&74073&74073\\0&22868&22868&50527&74073&74073\end{pmatrix}
\]
for \(p=0\) and \(p=1\). The estimate [U, (A)] says that
\[
 (1+\epsilon)\iint\mathcal Dh\ \le\ (m_0-\delta)\iint\mathcal D+\epsilon\iint\Big(\frac1d+k\ell\Big)h+\mathcal H[Z] . \tag{5}
\]

**Which pasts are allowed.** In [S, §1] the deficits are
\[
 e_p=\int\big(1-e^{-\tau(1/p-1)}\big)\,d\nu(\tau),\qquad r_q=\int\big(1-e^{-\tau(1/q-1)}\big)\,d\nu'(\tau),
\]
with positive measures on \([0,\infty]\) of masses \(\theta,1-\theta\), respectively, for \(0\le\theta\le1\). The proof of (5) in [S] and [U] uses only this representation, the masses and the formula for \(X\). It uses no equation for the past in the spatial variables. The sign \(X\ge0\) also follows from the formula, since \(k(z)\le1/(1-z)\) and \(h\) is nondecreasing in each mark. The derivative estimate \(p(1-p)|\partial_p h|\le1/\mathrm e\) used in [S, §2] follows by integrating \(u e^{-u}\le1/\mathrm e\) with \(u=\tau(1/p-1)\). The atom at infinity contributes zero to this derivative. The same representation gives the bounds on complex strips in [S], and the finite reduction there allows arbitrary decreasing lists in the two mass ranges. Thus (5) holds for every such past and every pair of future profiles of [SB, Lemma 7A].

Let \(0<t\le1\). Multiply \(\nu\) and \(\nu'\) by \(t\) and add to each an atom of mass \((1-t)/2\) at infinity. The new masses \(t\theta+(1-t)/2\) and \(t(1-\theta)+(1-t)/2\) still add up to one. The new quantities are
\[
 \frac{1-t}2+te_p,\qquad \frac{1-t}2+tr_q,\qquad th .
\]
Put \(Z_t(p,e)=Z\big(p,(1-t)/2+te\big)\). Then \(\mathcal H[Z]\) at the new past equals \(t^2\mathcal H[Z_t]\) at the original one. Indeed \(V_q\) and \(X\) are linear in \(h\), and the terms in (4) without a derivative are quadratic in \(h\). The other term is cubic, and its additional factor \(t\) is that of \(\partial_eZ_t=t\,\partial_eZ\).

Write (5) for the new past, divide by \(t\) and integrate over the region. By [SB, (21) and (24)] the integrals of \(\mathcal D\) and \(\mathcal Dh\) are \(F\) and \(I\). That of \((1/d+k\ell)h\) is \(F\), because its difference from \(\mathcal D\) is the divergence of \(ke_p\) and \(\ell r_q\), which have zero data at both ends of each section [S, §1]. With an integral sign for the region,
\[
 (1+\epsilon)\,I\ \le\ \Big[\frac{m_0-\delta}t+\epsilon\Big]F+t\int\mathcal H[Z_t] . \tag{6}
\]
Here \(m_0-\delta=2479/10000\).

## 3. Keeping the remainder at the gates

We repeat the calculation in the last part of [S, §1] with \(Z_t\) and the original past, and keep a term that was discarded there. The argument \((1-t)/2+te\) stays in \([0,1]\), so \(0\le Z_t\le0.74073<a_0\). The currents are \(a_0\) times those of [SB, §10.3] plus
\[
 \iint\mathcal D\,Z_t(p,e_p)h^2\ \text{ in the direction of }y,\qquad
 \iint\mathcal D\,Z_t(q,r_q)h^2\ \text{ in the direction of }x .
\]
Integrating on the rectangles and the line segments as in [SB, §10.3] gives
\[
 2\int\mathcal H[Z_t]+\text{interior jump terms}=\text{outflow}-\text{inflow}.
\]
Across a vertical line \(f'\) is continuous. Where \(k\) jumps by \([k]\), the change of \(\mathcal D\) is \(-b_p[k]\), so the jump density is \(b_p(a_0-Z_t(q,r_q))h^2[k]\ge0\). Where \(f\) jumps, only \(h^2\) changes in \(\mathcal D Z_t(q,r_q)h^2\), and it increases by [S, §1]. The same holds with the axes exchanged. The new inflow \(\iint\mathcal D Z_t(p,0)h^2\) on a lower side, and its transpose, are nonnegative and at most \(a_0\zeta(2)\) per unit length. They can be dropped.

It remains to bound the outflow. On a horizontal step the trace of \(K_p\) is zero. With \(z=f(p)\) and \(h\le z\), the density with respect to \(S_p\,dp\,dx\) is at most
\[
 a_0z(1-z)+Z_t(p,1-z)z^2=a_0z-G_{t,p}(z),\qquad G_{t,p}(z)=\big[a_0-Z_t(p,1-z)\big]z^2 .
\]
The added currents have bounded densities after integration over the marks, so they carry no line masses. At a corner only the line term of [SB, §10.3] contributes, with density \(a_0z(1-z)\) with respect to \(k(p)\,dp\). The outer sides cost at most \(a_0\zeta(2)E\), since \(G_{t,p}\ge0\) and \(z\le1\). With (2) and the notation of Section 1,
\[
 2\int\mathcal H[Z_t]\ \le\ 2a_0\mathcal B+a_0\zeta(2)E-\mathsf S[G_{t,p}(z)]-a_0\mathsf C[z^2] . \tag{7}
\]

**Proposition 2.** Let \(0<t\le1\) and \(0<\lambda<a_0\). For \(i=0,1\) let \(\tau_i\ge\max_{0\le z\le1}\big(\lambda z-G_{t,i}(z)\big)\). Then (G+) holds in regular corridors for the row
\[
 \begin{aligned}
 m&=\frac{2479/(10000\,t)+\epsilon}{1+\epsilon},&\qquad a&=\frac{t(a_0-\lambda)}{1+\epsilon},\\
 \sigma&=\frac{t}{2(1+\epsilon)}\Big[\tau_0+(\bar\zeta-1)\tau_1+\frac{\bar\zeta\lambda^2}{4a_0}\Big],&\qquad L&=\frac{ta_0}{1+\epsilon}.
 \end{aligned} \tag{8}
\]

*Proof.* The numbers \(\tau_i\) are nonnegative, as \(z=0\) shows. Since \(G_{t,p}\) is affine in \(p\),
\[
 G_{t,p}(z)\ge\lambda z-(1-p)\tau_0-p\tau_1,\qquad a_0z^2\ge\lambda z-\frac{\lambda^2}{4a_0}.
\]
Insert both in (7). By (2) the terms in \(\lambda z\) add up to \(-2\lambda\mathcal B\). By (3) and the integrals of \(w\) in Section 1,
\[
 2\int\mathcal H[Z_t]\ \le\ 2(a_0-\lambda)\mathcal B+a_0\zeta(2)E+T\Big[\tau_0+(\zeta(2)-1)\tau_1+\frac{\zeta(2)\lambda^2}{4a_0}\Big].
\]
Use this in (6), with \(\zeta(2)<\bar\zeta<2\). \(\square\)

## 4. The two maxima

Let \(g_i(y)=a_0-Z(i,1-y)\). Its Bernstein coefficients, in units of \(10^{-5}\), are
\[
 \begin{aligned}
 i=0:&\quad 12427,\ 12427,\ 60201,\ 60201,\ 60201,\ 86500,\\
 i=1:&\quad 12427,\ 12427,\ 35973,\ 63632,\ 63632,\ 86500.
 \end{aligned}
\]
They are positive and nondecreasing, so \(g_i>0\) and \(g_i'\ge0\) on \([0,1]\).

**Lemma 3.** For \(0<t\le1\) the function \(G_{t,i}\) is nondecreasing and strictly convex on \([0,1]\).

*Proof.* First let \(t=1\), so that \(G_{1,i}(z)=z^2g_i(z)\). If \(g_i\) has coefficients \(d_0,\dots,d_5\), the coefficients of the second derivative are the second differences of the list \(0,0,2d_0,6d_1,12d_2,20d_3,30d_4,42d_5\). In units of \(10^{-5}\) they are
\[
 \begin{aligned}
 i=0:&\quad 24854,\ 24854,\ 598142,\ -166242,\ 120402,\ 1224960,\\
 i=1:&\quad 24854,\ 24854,\ 307406,\ 483850,\ -204644,\ 1087720.
 \end{aligned} \tag{9}
\]
Each row has a negative entry, so subdivide at \(1/2\). Replace a row repeatedly by the averages of its adjacent entries until one entry is left. The first entries of the lists obtained are the coefficients on \([0,1/2]\), and the last entries in reverse order are those on \([1/2,1]\). All of them are positive. Hence \((y^2g_i)''>0\) on \([0,1]\).

For general \(t\) put \(y=(1-t)/2+tz\) and \(v=tz\). Then \(0\le v\le y\le1\), \(G_{t,i}(z)=z^2g_i(y)\) and
\[
 G_{t,i}''(z)=2g_i(y)+4vg_i'(y)+v^2g_i''(y).
\]
If \(g_i''(y)\ge0\), this is positive. Otherwise the right side is concave in \(v\) on \([0,y]\), so it is at least the smaller of its values at \(v=0\) and \(v=y\). The first is \(2g_i(y)>0\), and the second is \((y^2g_i)''>0\). Finally \(G_{t,i}'(z)=2zg_i(y)+tz^2g_i'(y)\ge0\). \(\square\)

**The bounds \(\tau_i\).** Start with \([l,r]=[0,1]\) and check \(G_{t,i}'(0)<\lambda<G_{t,i}'(1)\). Then bisect 28 times. The midpoint replaces \(l\) if the derivative there is less than \(\lambda\), and \(r\) otherwise. By Lemma 3 the function \(\lambda z-G_{t,i}(z)\) has its maximum in the last interval, and we can take
\[
 \tau_i=\lambda r-G_{t,i}(l).
\]
All these numbers are rational and are computed exactly. We round \(\sigma\) in (8) up to a multiple of \(10^{-14}\).

## 5. An additive quadratic test

Let \(\mathcal W=b_p(S_p+K_p)+b_q(T_q+K'_q)\) as in [SB, (36e)]. For a pair \((m,a)\) consider the test
\[
 m\iint\mathcal D\ \ge\ \iint\Big(\mathcal D\xi-\frac a2\mathcal W\xi^2\Big)\qquad\text{if }\ \xi(p,q)=\phi(p)+\psi(q),\quad 0\le\xi\le1, \tag{10}
\]
with \(\phi,\psi\) bounded and measurable. It is required for all profiles \(k_s,\ell_t\) of [SB, (36g)]. This is [SB, (36i)] restricted to sums of a function of \(p\) and a function of \(q\). We do not claim it for other \(\xi\).

**Why sums suffice.** At a point of the region, the function in [SB, (36f)] is our \(h=f(p)+f'(q)-1\), which is such a sum. The reduction in [SB, §10.5] keeps \(h\) fixed and only changes the profiles \(k,\ell\) of the future. So (10) for all \(k_s,\ell_t\) gives [SB, (36f)] for the pair \((m,a)\). The class of these \(\xi\) is preserved when the axes are exchanged and when \(\xi\) is multiplied by a constant in \([0,1]\).

We prove (10) for
\[
 (m_*,a_*)=(1/40,\ 66/5). \tag{11}
\]

**The analytic part.** The reduction to bounded parameters in [SB, §10.7] only assumes \(m,a>0\) and \(2ma\ge33/50\). Here \(2m_*a_*=33/50\). Its estimates hold for every \(\xi\) with values in \([0,1]\). Where it adds pairs of densities or increases the second density, all terms are evaluated at the same \(\xi\). So it also applies to the restricted test, with the same domains and the same analytic omissions. On the face \(t=\infty\) the coefficient \(a_*\) is replaced by \(49a_*/50=1617/125\). The omission for \(s\gamma\ge4\) there uses \((49/50)\ln 5>50/33\) as in [SB, §10.7].

**A correction with zero integral.** For \(\xi=\phi(p)+\psi(q)\), Fubini's theorem gives
\[
 \iint(2p-1)(2q-1)\,\xi(p,q)\,dp\,dq=0, \tag{12}
\]
since \(\int(2p-1)\,dp=0\). Let \(\kappa\) be a constant that may depend on the cutoffs but not on \(p,q\). By (12) the right side of (10) does not change if \(\mathcal D\xi\) is replaced by \([\mathcal D-\kappa(2p-1)(2q-1)]\,\xi\). The term \(m\iint\mathcal D\) stays as it is. After this change we bound the integrand by its maximum over \(0\le\xi\le1\) at each point. This is an upper bound for every \(\xi\) in (10).

**The finite part.** The data are in `boundary/data.json`, with SHA-256 digest

`ec71d97f783f735526ce8de27dead157d2595bbb0c180b3badd1743539ac8383`

The file has exactly five fields. The field `rows` is `[[1,40,66,5]]` and `face_factor` is `[49,50]`. The strings `face` and `box` are subdivision trees of the two domains of [SB, §10.7], read by the rules of [SB, §10.9]. In particular the letter of a numerical leaf gives the number of intervals on each mark axis, and every analytic leaf is tested over the entire leaf. The string `corr` has one digit \(j\in\{0,1,2,3,4\}\) for each numerical leaf, in the order in which the leaves are read, first those of `face` and then those of `box`. On that leaf we take \(\kappa=j/4\) for all parameters and all marks. A missing or an additional digit is an error.

Consider a cell \([p_0,p_1]\times[q_0,q_1]\) of marks, with the bounds \(\varrho^-\le d\mathcal D\le\varrho^+\) and \(\omega^-\le d\mathcal W\) of [SB, §10.8]. The masses of the cells are for the measure \(dp\,dq/d\), so we need a lower bound \(\chi^-\) for \(\kappa d(2p-1)(2q-1)\). The product \((2p-1)(2q-1)\) is bilinear and has its least value on the cell at a vertex. If this value is negative, multiply it by the greatest value of \(d\) on the cell, and otherwise by the least. These are the values at \((p_1,q_1)\) and at \((p_0,q_0)\), since \(d\) is nondecreasing in both marks. Then multiply by \(\kappa\). With \(a=a_*\) in the box and \(a=49a_*/50\) on the face, the cost is
\[
 \min_{r\in\{\varrho^-,\varrho^+\}}\Big[m_*r-\max_{0\le\xi\le1}\Big((r-\chi^-)\xi-\frac a2\omega^-\xi^2\Big)\Big].
\]
The expression minimized here is concave in \(r\) as an infimum of affine functions, so the two endpoints suffice. Put \(z=\max(0,r-\chi^-)\). The inner maximum is \(z-a\omega^-/2\) if \(z\ge a\omega^-\), also when \(\omega^-=0\), and \(z^2/(2a\omega^-)\) otherwise.

The cost is rounded down. It is multiplied by a lower bound for the mass of the cell if it is nonnegative, and by an upper bound if it is negative. The sum over the cells must be positive on every numerical leaf. It is, and the totals are as follows.

| Domain | Numerical leaves | Analytic leaves | Mark cells | Margin |
|---|---:|---:|---:|---:|
| Face | 2705 | 74 | 33678272 | 342 |
| Box | 14296 | 225 | 218736192 | 338 |

As in [SB], the margin is the least quotient of the lower sum by the upper sum for \(\iint\mathcal D\), rounded down in units of \(1/Q\) with \(Q=2^{25}\). The digits \(0,1,2,3,4\) occur 2098, 145, 113, 159 and 190 times on the face, and 3518, 1032, 1141, 2109 and 6496 times in the box. This proves (10) for the pair (11).

**Integer sizes.** We keep the arithmetic and the rounding of [SB, §10.9]. The marks are multiples of \(1/P\) with \(P=2^{26}\). In the bound \(\chi^-\) the numerator of the bilinear factor has absolute value at most \(P^2\), and that of \(d\) is between 0 and \(P^2\). Their product with \(j\) is formed with sign in 128 bits. The floor of its quotient by \(4P^4/Q=2^{81}\) represents \(\chi^-\) in units of \(1/Q\). The integer that represents \(z\) is at most \(2Q\). The numerator of the quadratic branch, including upward rounding, is therefore at most
\[
 125\,(2Q)^2+2\cdot1617\cdot12672\,Q<2^{64}.
\]
The other bounds of [SB, §10.9] do not change, and the signed sums still use 128 bits.

## 6. Scaling the additive test

**Proposition 4.** Let (10) hold for \((m_*,a_*)\) and all profiles \(k_s,\ell_t\), let \(m\ge m_*>0\), \(a_*>0\) and \(0\le2x<1\), and put \(A=m_*a_*/m\). Then (G+) holds in regular corridors for the row
\[
 \big(m,\ A(1-2x),\ \bar\zeta Ax^2,\ A\big). \tag{13}
\]

*Proof.* If \(\xi\) is as in (10), so is \((m_*/m)\xi\). Apply (10) to this function and multiply by \(m/m_*\). This gives (10) for the pair \((m,A)\), for the same profiles. At a fixed point of the corridor take \(\xi=h=f(p)+f'(q)-1\), keeping the past and \(\alpha\) fixed. We now have the inequality for every \(s,t\), with no \(\kappa\) left in it. Since \(h\) is nonnegative and nondecreasing in each mark, we may average first over \(s\) and then over \(t\) by [SB, §10.5]. This gives [SB, (36f)] for the actual fields, with \(A\) in place of \(a\). Integrating it over the region, with [SB, (21) and (24)],
\[
 I\le mF+\frac A2\int\mathcal Wh^2 ,
\]
where the integral is over the region and both marks. In [SB, §10.3] the outflow has density \(z(1-z)\) with respect to both measures of Section 1. The step from \(z(1-z)\) to \(z\) is not needed. Without it, (2) gives
\[
 \int\mathcal Wh^2\ \le\ 2\mathcal B+\zeta(2)E-\mathsf S[z^2]-\mathsf C[z^2] .
\]
Use \(z^2\ge2xz-x^2\) in both functionals. By (2) and (3) their sum is at least \(4x\mathcal B-2x^2\zeta(2)T\). So
\[
 I\le mF+A(1-2x)\mathcal B+\zeta(2)Ax^2T+\tfrac12\zeta(2)AE ,
\]
and \(\zeta(2)<\bar\zeta<2\). \(\square\)

For the pair (11) we have \(A=33/(100m)\). In (8) and (13) the coefficient \(L\) may differ from \(a\). In [SB, Lemma 7] each row has its own \(L\ge0\). It enters only through \(J\), independent of the number \(N\) of copies, and \(J/N\) tends to zero. The term in \(\sigma\) is covered separately by \(NT H^{\prime}\) for the dilated box of semiperimeter \(NT/\rho\), so both \(a\) and \(\sigma\) may be positive.

## 7. The mean mark with a smaller constant

**Proposition 5.** In every corridor with both sides positive, integrating over the region and both marks, we have
\[
 \int\Big(\frac{p+q}2-\mu\Big)\mathcal D\le\theta(F-I),\qquad \mu=\frac{246}{625}=0.3936,\quad \theta=\frac{11}{10}.
\]
*Proof.* The identity in [M, (4)] holds for any \(\mu\). We improve the value \(79/200\) in [M, Proposition 1]. At \(t=0\) the necessary lower limit for this method is \(N(0)/E(0)=1-1/\zeta(2)<1-1/1.645<0.3936\). For positive \(\mu\) the only numerical condition on it in the proof is \(N(t)\le\mu E(t)\) of [M, (5)], which we check again in the three ranges of \(t\).

1. For \(t\le1/10000\) the condition in [M, §2] is
\[
 (1-\mu)\,1.645+\mu\Big(\frac{11}{9999}+\frac{50}{10000}\Big)<1 .
\]
2. For \(t\ge100\) use \(\ln11<5/2\) and \(\ln(11/6)>3/5\). The first follows by summing the exponential series at \(5/2\) through degree five. The second follows from \(2(b+b^3/3)>3/5\) with \(b=5/17\) in the series of [M, §3]. The condition is
\[
 \frac34-\Big(\frac35\Big)^2\Big(\frac35+\frac12\Big)+\Big(\frac1{10}\Big)^2\Big(\frac52+\frac12\Big)<\mu\Big(1-\frac2{100}\Big).
\]
The two sides are \(0.384\) and \(0.385728\).
3. For the other \(t\) the finite check of [M, §3] does not involve \(\mu\) until the last comparison. Its largest quotient is at most \(0.392640697<\mu\). The second program of [M] gives \(0.392373761\) on another grid. \(\square\)

The proof of [M, Proposition 3] uses \(\mu\) only through [M, (2)]. So the rows \((1-\beta,0,\sigma,0)\) with \(\beta=2(1-\mu)z/(1+(16/5)z)\) and \(\sigma\) as in [M, (9)] hold for the new \(\mu\). They hold for all corridors.

## 8. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Neither the row of [U, §1] nor the rows of [SB, (36a)] enter directly. Apply [SB, Lemma 7] with 65 rows in this order.

1. The 17 rows of [M, §4] with the new \(\mu\), for \(j=1,\dots,17\). Now
\[
 \beta_j=\frac j{100},\qquad z_j=\frac{\beta_j}{2(1-\mu)-(1+2\theta)\beta_j}=\frac{25j}{3032-80j},\qquad 0<z_j\le\frac{425}{1672}. \tag{14}
\]
As in [M, §4] sum the series up to \(i=18\) and round \(\sigma_j\) up to a multiple of \(10^{-14}\).
2. The first 19 of the 22 rows of [T, (12)], in the order of the table in [T, §4]. For row 25 we use \(\nu=16,12,10,8\) and omit \(6,5,4\).
3. The 14 rows (8) with the values of \(t\) and \(\lambda\) in the second table below.
4. The 15 rows (13) for the pair (11), with the values of \(m\) and \(x\) in the third table.

The values \(\sigma_j\) for item 1 are as follows.

| \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 1742439382 | 7 | 100564109724 | 13 | 421829161148 |
| 2 | 7149710068 | 8 | 135360362533 | 14 | 507500723019 |
| 3 | 16513181032 | 9 | 176711670683 | 15 | 605198440198 |
| 4 | 30155914469 | 10 | 225257199848 | 16 | 716376417641 |
| 5 | 48437090196 | 11 | 281721856995 | 17 | 842732330115 |
| 6 | 71757191519 | 12 | 346931137526 | | |

For item 3 the order is down the left half and then the right half.

| \(100t\) | \(10^5\lambda\) | \(10^{14}\sigma\) | \(100t\) | \(10^5\lambda\) | \(10^{14}\sigma\) |
|---:|---:|---:|---:|---:|---:|
| 72 | 9771 | 668322207475 | 100 | 4237 | 265020222636 |
| 76 | 8978 | 622687527766 | 100 | 3681 | 206747573619 |
| 80 | 7994 | 548520182046 | 100 | 3145 | 156111647423 |
| 84 | 7101 | 481383491197 | 100 | 2637 | 113519496761 |
| 88 | 6297 | 421372092180 | 100 | 2159 | 78644407000 |
| 92 | 5573 | 367622583890 | 100 | 1713 | 51074941066 |
| 96 | 4922 | 319442255938 | 100 | 1293 | 29942849628 |

For item 4 the order is down each part of the table in turn. The values of \(\sigma\) are the exact fractions in (13).

| \(1000m\) | \(10^5x\) | \(1000m\) | \(10^5x\) | \(1000m\) | \(10^5x\) |
|---:|---:|---:|---:|---:|---:|
| 160 | 2297 | 110 | 1244 | 60 | 408 |
| 150 | 2141 | 100 | 1048 | 50 | 289 |
| 140 | 1902 | 90 | 865 | 40 | 188 |
| 130 | 1672 | 80 | 697 | 30 | 117 |
| 120 | 1452 | 70 | 544 | 25 | 45 |

The 66 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 54706,\ 96306,\ 126658,\ 152796,\ 176768,\ 199526,\ 221617,\ 243406,\\
 265160,\ 287093,\ 309390,\ 332222,\ 355752,\ 380148,\ 405584,\ 432247,\\
 460345,\ 473370,\ 481213,\ 520271,\ 552094,\ 571334,\ 584755,\ 598953,\\
 611016,\ 616241,\ 626996,\ 640852,\ 653256,\ 662689,\ 670564,\ 679709,\\
 680847,\ 687775,\ 702759,\ 704695,\ 709515,\ 712598,\ 719967,\ 726715,\\
 732820,\ 738349,\ 743364,\ 747970,\ 754513,\ 761175,\ 767909,\ 774693,\\
 781532,\ 788472,\ 795619,\ 796334,\ 798890,\ 801374,\ 803758,\ 806033,\\
 808190,\ 810220,\ 812110,\ 813850,\ 815427,\ 816828,\ 818038,\ 819043,\\
 819629,\ 820644 .
 \end{gathered} \tag{15}
\]
The first is \(d_0\). Start with \(u=W=d_0\), \(I_W=d_0^2/3\) and \(H=0\). For the row used between consecutive values \(l<r\), put \(R=(r/l)^m\). With \(W\) at the start of the interval,
\[
 \begin{aligned}
  \Delta u&=(1+a)(r-l), &\qquad \Delta I_W&=(1+a)Wl\,\frac{(r/l)^2R-1}{2+m},\\
  \Delta H&=\frac{\sigma W(R-1)}{ml\ln2}, &\qquad W_{\mathrm{new}}&=W(r/l)R .
 \end{aligned}
\]
The final value of \(u\) is
\[
 e_0=\frac{720490720588975737}{729092000000000000}<1 ,
\]
as the lemma requires. If \(W\) is the final value and \(\rho=0.820644\), then [SB, (36)] is
\[
 c\ \ge\ \frac{I_W+(1-e_0)W}{H+W/\rho}. \tag{16}
\]
We use lower bounds in the numerator and upper bounds in the denominator, with the enclosures of the powers and the rounding of [P, §4]. The resulting lower bound for (16), multiplied by \(10^{16}\) and rounded down, is \(3968372224337999\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library. The first and third also need a C++17 compiler, and the first uses `__int128`.

```sh
python3 -I -B boundary/trees.py
python3 -I -B boundary/verify.py
python3 -I -B boundary/independent/trees.py
python3 -I -B boundary/independent/check.py
```

The first program does the finite part of Section 5 with integers. It checks the digest of the data and compiles `boundary/check.cpp`, which is the checker of [SB, §10.9] with the pair (11) and the bound \(\chi^-\). The second computes the rows of Section 8, the endpoint \(e_0\) and the final quotient, and checks the coefficients in Section 4. It repeats the checks of [M, §§2–3] with the new \(\mu\), using `mean/quadrature.py`. For the rows of [T] and the powers it uses the functions of `logarithm/verify.py`.

The third program repeats the finite part of Section 5. It uses the reader, the meshes and the fields of the separate checker of [SB], and a new program `boundary/independent/additive.cpp` for the correction and the test of the cells. It works with binary64 numbers and rounds against the inequality to be proved. The rounding is explained in `boundary/independent/README.md`. The numbers of leaves, digits and cells agree. Its margins are 429 on the face and 340 in the box.

The fourth program obtains the \(\tau_i\) in another way. It restricts \(g_i\) to \([(1-t)/2,(1+t)/2]\) by the algorithm of de Casteljau and multiplies by \(z^2\) in degree seven. On the two halves of \([0,1]\) it checks that the coefficients are nondecreasing and convex. It then bisects using the slopes at the ends of the Bernstein segments. For the mean mark it checks the two tails with the new \(\mu\) and uses the quotient \(0.392373761\) of [M] in between. It integrates \(K\) of [SB, Lemma 7] directly, with the functions of `logarithm/independent/check.py` for the 19 rows of [T] and the powers. It confirms the numerators in the first two tables and \(e_0\). Its sharper enclosures give \(39683722243380076317\) for the lower bound in (16) multiplied by \(10^{20}\) and rounded down.

No program checks the proofs of Sections 1 to 7 beyond the finite computations named above. See `boundary/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [SB], [S], [U], [T] and [M]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.6.0/sharper-bounds/sharper-bounds.pdf), release 2.6.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.6.0/supplement/supplement.pdf), release 2.6.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.6.0/updates/updates.pdf), release 2.6.0.

[P] A. Perez-Valseca. [*Entry profiles and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.6.0/profiles/profiles.pdf), release 2.6.0.

[T] A. Perez-Valseca. [*A truncated logarithm and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.6.0/logarithm/logarithm.pdf), release 2.6.0.

[M] A. Perez-Valseca. [*The mean mark and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.6.0/mean/mean.pdf), release 2.6.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
