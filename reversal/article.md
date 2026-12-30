# Reversed corridors and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

30 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** This note continues [MG], which gives \(c\ge0.4008016101093405\) in release 2.13.0. We prove
\[
  c\ \ge\ 0.4008722360605174\ >\ 0.40087 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.40087<c<0.44320\). The proof of (1) does not use the upper bound. It deduces the bound from the rows with intermediate steps of the unrefereed manuscript [H], through [SB, §§2–3 and Lemma 7]. All decimals in inequalities are exact.

**What changes.** There are two improvements, and both keep the finite checks of the earlier notes.

1. For the 22 rows of [TP], the note [MG] turns the room left by the finite check into a factor \(1-\delta\) and then into smaller parameters. Section 1 bounds the function \(V\) separately on each pair of intervals, which gives a larger \(\delta\) in Section 2. Section 3 keeps a term with the product of the two fields of the future, and Section 4 uses it to make better use of \(\delta\).
2. The rows of [B] that scale the past use one slope for both boundary terms, those at the steps and those at the corners. Reversing a corridor exchanges the two terms. Section 5 proves this, and Section 6 deduces rows with two different slopes.

Section 7 evaluates (1) with 101 rows and a finer partition. These are 22 rows of the first kind, 35 of the second, and 44 of the family [B, (13)], whose proof does not change.

We use the notation of [PM], [TP] and [MG] in Sections 1 to 4, and that of [B] in Sections 5 and 6. The function \(E(t)\) of [PM, §3] is not the sum of lengths \(E\) in the condition (G+) of [SB, §10.1], and we always write its argument.

## 1. One bound for each pair of intervals

Fix one of the 22 values \(\beta\) of [TP, §3]. Then \(m=1-\beta\), and \(\sigma\) is the cost in the table there. As in [MG], let \(X\) be the largest quotient at a node and \(Y\) the quotient for \(t\ge2^{20}\), in the third and fifth columns of that table. So \(N(t)\le X\,E(t)\) at the 1682 nodes of [PM, §4] and \(N(t)\le Y\,E(t)\) for \(t\ge2^{20}\).

The constants of [TP] are fixed on each of 55 intervals. We number the intervals and write \(\alpha_i,\lambda_i,\gamma_i,\theta_i\) for the constants on the interval \(i\), and \(M_i\) for the value [TP, (4)]. Let \(p\) be in the interval \(i\), with upper end \(p_+\), and \(q\) in the interval \(j\), with ends \(q_-<q_+\). Put
\[
 \begin{aligned}
 z_i&=\min\{m,\ \alpha_i-\beta+\gamma_i+\theta_i\alpha_i\},\qquad
 w_{ij}=\frac{(1-q_+)\,q_-}{q_-+2(1-q_-)\,p_+},\\
 H_{ij}&=z_i+(1-q_-)\big[(m-z_i)\lambda_j+M_j\big]-w_{ij}\,(\gamma_j\lambda_j+\theta_jM_j),\\
 D_{ij}&=\max\{0,\ X-1+H_{ij}\}.
 \end{aligned} \tag{2}
\]

**Lemma 1.** For these marks and \(0\le\varepsilon\le1\) we have \(V(p,q,\varepsilon)\ge(X-D_{ij})\,\varepsilon\).

*Proof.* At \(\varepsilon=0\) both sides are zero. Let \(\varepsilon>0\). By the definition of \(V\) in [TP, §2] it is enough to find one of the values in its minimum that is at most \(H_{ij}\,\varepsilon\), since \(X-D_{ij}\le1-H_{ij}\).

The point \(k=0\), \(\ell=\lambda_j\) is in \(\mathcal S\). There \(G_q=0\), \(G_p=\alpha_i\), \(\varphi_p=\psi_p=0\), \(\eta=1-\bar q\lambda_j\ge0\) and \(\Lambda_q=\bar q\). By [PM, (8)], with \(\zeta_i=\alpha_i-\beta+\gamma_i+\theta_i\alpha_i\) and without the term in \(\varepsilon^2\), which is not positive,
\[
 \frac{\Pi}{\varepsilon}\ \le\ (1-\bar q\lambda_j)\,\zeta_i+\bar q\,(m\lambda_j+M_j)-\omega_q(\gamma_j\lambda_j+\theta_jM_j). \tag{3}
\]
If \(\zeta_i\le m\), then \(z_i=\zeta_i\). If \(\zeta_i>m\), use the value \(\Pi_2\) of [TP, (6)] instead. Since \(\omega_q=\bar q\kappa_q\) and \(\bar q\lambda_j\le1\),
\[
 \frac{\Pi_2}\varepsilon=m-\gamma_j\kappa_q+M_j(\bar q-\theta_j\omega_q)\ \le\ m+\bar qM_j-\omega_q(\gamma_j\lambda_j+\theta_jM_j),
\]
which is the right side of (3) with \(z_i=m\) in place of \(\zeta_i\). So in both cases one of the values, divided by \(\varepsilon\), is at most
\[
 z_i+\bar q\,\big[(m-z_i)\lambda_j+M_j\big]-\omega_q(\gamma_j\lambda_j+\theta_jM_j).
\]
The bracket is nonnegative and \(\bar q\le1-q_-\). Also \(\omega_q\ge w_{ij}\), because \(q/(q+2\bar qp)\) is nondecreasing in \(q\) and nonincreasing in \(p\). This gives \(H_{ij}\). \(\square\)

**The integral of \(D_{ij}\).** We have \(p/d=p/(p+\bar pq)\), which is nondecreasing in \(p\) and nonincreasing in \(q\). Put
\[
 D=\max_i\,\sum_j\,(q_+-q_-)\,r_{ij},\qquad
 r_{ij}\ \ge\ D_{ij}\,\frac{p_+}{p_++(1-p_+)\,q_-}, \tag{4}
\]
where \(q_\pm\) are the ends of the interval \(j\), \(p_+\) is the upper end of \(i\), and \(r_{ij}\) is the right side rounded up to a multiple of \(10^{-12}\). Then \(\int_0^1D_{ij}\,(p/d)\,dq\le D\) for every \(p\) in the interval \(i\), with \(j\) the interval of \(q\).

## 2. A larger margin

Let \(\beta_*=\beta-\max_j(1-q_-)M_j\) be the number of [MG, (3)].

**Lemma 2.** For all \(t\ge0\)
\[
 N(t)\ \le\ (1-\delta)\,E(t),\qquad
 \delta=1-\max\Big\{Y,\ X+\frac{X-\beta_*}{27999},\ X+\frac D{6560}\Big\}. \tag{5}
\]

*Proof.* For \(t\ge2^{20}\) and for \(0\le t\le2^{-22}\) this is in the proof of [MG, Lemma 1], with the number \(1/27999\) that appears there for small \(t\). Let \(t_0<t_1\) be consecutive positive nodes and \(t=\vartheta_0t_0+\vartheta_1t_1\) with \(\vartheta_0,\vartheta_1\ge0\) and \(\vartheta_0+\vartheta_1=1\). Write \(\varepsilon_t=e^{-t\xi}\) with \(\xi=1/p-1\).

**The error in terms of one integral.** By [PM, Lemma 4], as extended in [TP, §2], and by Lemma 1, for fixed marks the function \(V-(X-D_{ij})\varepsilon\) is convex in \(\varepsilon\), nonnegative, and zero at \(\varepsilon=0\). So it is nondecreasing. Since \(\varepsilon_t\) is convex in \(t\), the composition is convex in \(t\) and is at most its linear interpolation between \(t_0\) and \(t_1\). Integrate over the marks and use \(N(t_i)\le X\,E(t_i)\) for \(i=0,1\). This gives
\[
 \begin{aligned}
 N(t)-X\,E(t)\ &\le\ \iint D_{ij}\,\big[\vartheta_0\varepsilon_{t_0}+\vartheta_1\varepsilon_{t_1}-\varepsilon_t\big]\,d\nu\\
 &\le\ D\,\big[\vartheta_0\Phi(t_0)+\vartheta_1\Phi(t_1)-\Phi(t)\big],\qquad \Phi(t)=\int_0^\infty\frac{e^{-t\xi}}{1+\xi}\,d\xi .
 \end{aligned} \tag{6}
\]
The bracket in the first integral is nonnegative. The second step uses (4) and \(d\nu=(p/d)\,dq\,d\xi/(1+\xi)\), which holds since \(d=p\,(1+q\xi)\).

**The error for \(\Phi\).** By Tonelli's theorem \(t\,\Phi(t)=\int_0^\infty(1-e^{-ty})(1+y)^{-2}dy\), which is concave in \(t\). So \(t\,\Phi(t)\ge\vartheta_0t_0\Phi(t_0)+\vartheta_1t_1\Phi(t_1)\). With \(t-t_0=\vartheta_1(t_1-t_0)\) and \(t_1-t=\vartheta_0(t_1-t_0)\),
\[
 \vartheta_0\Phi(t_0)+\vartheta_1\Phi(t_1)-\Phi(t)\ \le\ \vartheta_0\vartheta_1\,\frac{t_1-t_0}t\,\big[\Phi(t_0)-\Phi(t_1)\big]. \tag{7}
\]

**Comparison with \(E(t)\).** Let \(y_0,y_1\) be independent exponential variables of mean one. By convolution the density of \(y_0/t_0+y_1/t_1\) at \(\xi\) is \(t_0t_1(e^{-t_0\xi}-e^{-t_1\xi})/(t_1-t_0)\). We have \(t_0\le t_1\le\frac{41}{40}t\), so \(y_0/t_0+y_1/t_1\ge\frac{40}{41}(y_0+y_1)/t\). The density of \(y_0+y_1\) is \(ye^{-y}\). Hence
\[
 \begin{aligned}
 \frac{t_0t_1\,[\Phi(t_0)-\Phi(t_1)]}{t_1-t_0}
 &=\mathbb E\,\frac1{1+y_0/t_0+y_1/t_1}
 \ \le\ \int_0^\infty\frac{y\,e^{-y}}{1+\frac{40}{41}\,y/t}\,dy\\
 &=\int_0^\infty\frac{e^{-y}\,dy}{\big(1+\frac{40}{41}\,y/t\big)^2}
 =t\int_0^\infty\frac{e^{-t\xi}\,d\xi}{\big(1+\frac{40}{41}\,\xi\big)^2}\ \le\ t\,E(t).
 \end{aligned} \tag{8}
\]
The second line begins with an integration by parts. For its last step, compare coefficients and use Jensen's inequality,
\[
 \Big(1+\frac{40}{41}\,\xi\Big)^{-2}\ \le\ \frac1{(1+\xi)(1+\xi/2)}\ \le\ \int_0^1\frac{dq}{(1+\xi)(1+q\xi)},
\]
and note that \(E(t)\) is the integral of \(e^{-t\xi}\) times the last expression.

By (6), (7) and (8), \(N(t)-X\,E(t)\) is at most
\[
 D\,\vartheta_0\vartheta_1\,\frac{(t_1-t_0)^2}{t_0t_1}\,E(t)\ \le\ \frac D{6560}\,E(t),
\]
since \(\vartheta_0\vartheta_1\le1/4\) and \(1<t_1/t_0\le41/40\), as in the proof of [MG, Lemma 1]. \(\square\)

## 3. The product of the two fields

Put \(\lambda_*=\max_i\lambda_i\), which is at most 1 by [PM, (6)]. Truncate the two fields at \(\lambda_*\), with \(\hat k=\min(k,\lambda_*)\) and \(\hat\ell=\min(\ell,\lambda_*)\).

**Lemma 3.** For \(0\le\varepsilon\le1\) and \((k,\ell)\in\mathcal K\)
\[
 \Pi\ \ge\ \varepsilon-V+m\,\varepsilon\,d\,\big(k\ell-\hat k\hat\ell\big). \tag{9}
\]

*Proof.* If \(\varepsilon=0\), then \(\Pi=\eta\,G_q\ge0\) and \(V=0\). Let \(\varepsilon>0\).

**The curve \(\eta=0\).** By the proof of [PM, Lemma 3], with \(M_p\) as in [TP, §2], the terms of \(\Pi\) with \(\varphi_p\) and \(\psi_p\) are at least \(\Lambda_pk\,\Pi_1\). In the terms with \(\varphi_q\) and \(\psi_q\) write \(\Lambda_q=\bar q+dk\). As \(\omega_q=\bar q\kappa_q\), they are
\[
 \varepsilon\,\bar q\,\big[\varphi_q(\ell)-\kappa_q\psi_q(\ell)\big]+\varepsilon\,dk\,\varphi_q(\ell)\ \ge\ \bar q\ell\,\Pi_2+m\,\varepsilon\,d\,k\ell .
\]
The first part uses \(\Gamma_q(\ell)\ge\bar q\ell M_q\), as there, and the second \(\varphi_q(\ell)\ge m\ell\). On this curve \(\Lambda_pk+\bar q\ell=1\) by [PM, (2)], and \(\Pi_1,\Pi_2\ge\varepsilon-V\). So \(\Pi\ge\varepsilon-V+m\varepsilon d\,k\ell\).

**The other points.** Let \(p\) be in the interval \(i\) and \(q\) in the interval \(j\). We prove (9) with \(\min(k,\lambda_i)\min(\ell,\lambda_j)\) in place of \(\hat k\hat\ell\), which is stronger. On \(\mathcal Q=[0,\lambda_i]\times[0,\lambda_j]\) the last term is then zero and [TP, Lemma 2] applies. For \(0<p,q<1\), \(\eta=1-\bar pk-\bar q\ell-dk\ell\) is affine with strictly negative slope in either coordinate separately. Thus each ray from a point of \(\mathcal K\) in either positive coordinate direction meets \(\eta=0\). If \(k\le\lambda_i\) and \(\ell>\lambda_j\), fix \(k\). From \(\ell=\lambda_j\) to the curve \(\eta=0\), both \(\Pi\) and the last term are affine in \(\ell\), and \(V\) does not depend on \(\ell\). The inequality holds at both ends, so it holds between them. If \(k>\lambda_i\), fix \(\ell\) and argue in the same way in \(k\), from \(k=\lambda_i\) to the curve. At \(k=\lambda_i\) the inequality has just been proved, and this point is in \(\mathcal K\) because \(\eta\) is nonincreasing in \(k\). \(\square\)

## 4. The 22 rows

The next lemma uses a property of the actual fields of the future, in addition to \(\eta\ge0\).

**Lemma 4.** At almost every point of \(\mathcal R\)
\[
 \int_0^1(1-q)\,\ell(q)\,dq\ \ge\ \Big(\frac12-\frac{\lambda_*}{12}\Big)\int_0^1\hat\ell(q)\,dq,
\]
and the same holds for \(k(p)\) and \(\hat k(p)\).

*Proof.* By [SB, (16)] and the proof of [SB, (36d)], the function \(v(q)=\ell(q)/(1+q\,\ell(q))\) is nonincreasing. This comparison holds in all corridors. It uses only the section equation in the proof of [SB, Lemma 4], the sign \(1-u-v\ge0\) from that lemma and the zero exit value, with axes exchanged for \(v\). Let \(q'<q\) with \(\ell(q)>0\). Then \(\ell(q')>0\). As \(1/v(q)=1/\ell(q)+q\), we get \(1/\ell(q')\le1/\ell(q)+q-q'\). Truncation replaces \(1/\ell\) by \(\max(1/\ell,1/\lambda_*)\), so also \(1/\hat\ell(q')\le1/\hat\ell(q)+q-q'\). Multiply by \(\hat\ell(q)\le\lambda_*\),
\[
 \frac{\hat\ell(q)}{\hat\ell(q')}\ \le\ 1+\lambda_*(q-q')\ \le\ e^{\lambda_*(q-q')}.
\]
Hence \(e^{-\lambda_*q}\,\hat\ell(q)\) is nonincreasing, and so is \(1-q\). By Chebyshev's inequality for the probability measure on \([0,1]\) proportional to \(e^{\lambda_*q}dq\),
\[
 \int_0^1(1-q)\,\ell\,dq\ \ge\ \int_0^1(1-q)\,\hat\ell\,dq\ \ge\ \Big[\frac1{\lambda_*}-\frac1{e^{\lambda_*}-1}\Big]\int_0^1\hat\ell\,dq .
\]
The bracket is the mean of \(1-q\) for this measure. It is at least \(1/2-\lambda_*/12\) because, for every \(x>0\),
\[
 \Big(1-\frac x2+\frac{x^2}{12}\Big)(e^x-1)-x=\sum_{n\ge3}\frac{(n-3)(n-4)}{12\,n!}\,x^n\ \ge\ 0 .
\]
The proof for \(k\) is the same. \(\square\)

**Proposition 5.** Let \(\beta\) be one of the 22 values, with \(m\), \(\sigma\), \(\delta\) and \(\lambda_*\) as above, and put
\[
 \mu=\frac{12\,\lambda_*}{6+23\,\lambda_*} . \tag{10}
\]
If \(0<\delta<m\), then the row \((m',0,\sigma',0)\) with
\[
 m'=\frac{m-\delta(1-\mu)}{1+\delta\mu},\qquad \sigma'=\frac\sigma{1+\delta\mu} \tag{11}
\]
satisfies (G+) of [SB, §10.1], in all corridors.

*Proof.* If one side of the box is zero, then \(I=F=0\) and the inequality holds. Otherwise an integral sign without limits stands for the integral over \(\mathcal R\) and over \(p,q\), as in [PM, §1]. Put
\[
 \mathcal J_0=\int\frac\Delta d,\qquad
 \mathcal J_1=\int\big(\bar pk+\bar q\ell\big)\frac\Delta d,\qquad
 \mathcal J_2=\int\big(k\ell-\hat k\hat\ell\big)\Delta .
\]
They are nonnegative, and finite since \(\bar pk\), \(\bar q\ell\) and \(d\,k\ell\) are at most 1 by [PM, (2)].

**The first inequality.** We follow the proof of [MG, (8)]. The left side of [PM, (11)] is the integral of \(1/d\) times an expression that is affine in the fields of the past. At almost every point it is an average of its values at pure pairs, with the same \(k,\ell\) for all pairs. For a pair of the first kind with \(t<\infty\) it is \(\Pi\) and \(\Delta=\varepsilon\). By (9) and (5) its integral with respect to \(d\nu=dp\,dq/d\) is at least
\[
 E(t)-N(t)+m\iint\varepsilon\,\big(k\ell-\hat k\hat\ell\big)\,dp\,dq\ \ge\ \delta\iint\Delta\,\frac{dp\,dq}d+m\iint\big(k\ell-\hat k\hat\ell\big)\Delta\,dp\,dq .
\]
For the pairs of the second kind exchange the axes. The number \(\lambda_*\) is the same for both. If \(t=\infty\), then \(\Delta=0\) and \(\Pi\ge0\). Both sides are affine in the fields of the past, so we can average and integrate over \(\mathcal R\). With the cost estimate of [PM, §2] and [TP, (5)],
\[
 mF-I+\sigma T\ \ge\ \delta\,\mathcal J_0+m\,\mathcal J_2 . \tag{12}
\]

**The product after truncation.** For a pair of the first kind \(\Delta=\varepsilon\) does not depend on \(q\). By \(\hat k\le\lambda_*\), Lemma 4 and \(d\le1\),
\[
 \iint\hat k\hat\ell\,\Delta\,dp\,dq\ \le\ \lambda_*\int\varepsilon\,dp\int\hat\ell\,dq\ \le\ \varrho\iint\bar q\ell\,\Delta\,\frac{dp\,dq}d,\qquad
 \varrho=\frac{\lambda_*}{1/2-\lambda_*/12}=\frac{12\,\lambda_*}{6-\lambda_*}.
\]
For the second kind the same bound holds with \(\bar pk\). Average and integrate to get \(\int\hat k\hat\ell\,\Delta\le\varrho\,\mathcal J_1\).

**A lower bound for \(\mathcal J_0\).** By [MG, §2], \(F=\int(1+d\,k\ell)\Delta/d\) and \(F-I=\int(\Lambda_pk+\Lambda_q\ell)\Delta/d\). So
\[
 F=\mathcal J_0+\int k\ell\,\Delta,\qquad F-I=\mathcal J_1+2\int k\ell\,\Delta .
\]
Eliminating the integral of \(k\ell\,\Delta\) gives \(\mathcal J_1=2\mathcal J_0-F-I\). Therefore
\[
 F-\mathcal J_0=\int k\ell\,\Delta\ \le\ \varrho\,\mathcal J_1+\mathcal J_2=\varrho\,(2\mathcal J_0-F-I)+\mathcal J_2 .
\]
Here \(\mu=\varrho/(1+2\varrho)\), so
\[
 \mathcal J_0\ \ge\ (1-\mu)F+\mu I-\frac{\mathcal J_2}{1+2\varrho}. \tag{13}
\]
Insert this in (12). The coefficient \(m-\delta/(1+2\varrho)\) of \(\mathcal J_2\) is positive because \(\delta<m\), and we drop this term. What remains is \((1+\delta\mu)I\le[m-\delta(1-\mu)]F+\sigma T\). \(\square\)

By (10), \(\mu\le12/29\). With \(\mu=1/2\) formula (11) would be [MG, (7)]. The programs check \(0<\delta<m\) for the 22 rows with fractions.

## 5. Reversing a corridor

In this section and the next we use the notation of [B, §§1–3]. In particular \(z\) stands for the values of the fields of the past on the boundary, and \(\mathsf S\) and \(\mathsf C\) are the sums over the steps and over the corners. The subscript specifies the corridor whose past fields supply \(z\). In particular, both right sides of (14) use the past of \(P^\vee\).

Let \(P\) be a regular corridor in a box with sides \(A,B>0\). Replace \((x,y)\) by \((A-x,B-y)\) and traverse the paths backwards. This gives a family of paths in the same box, which we call \(P^\vee\).

**Lemma 6.** The family \(P^\vee\) is a regular corridor with the same \(F\), \(I\), \(T\), \(E\) and \(\mathcal B\) as \(P\), and
\[
 \mathsf S_P[z]=\mathsf C_{P^\vee}[z],\qquad \mathsf C_P[z]=\mathsf S_{P^\vee}[z] . \tag{14}
\]

*Proof.* **The gates.** The gate \(X(c_0)\to Y(v^+)\) requires the \(X\)-segment that ends at \(c_0\) to be complete before the \(Y\)-segment that begins at \(v\). After the change of coordinates the first one begins at \(A-c_0\) and the second one ends at \(B-v\), and the order between them is reversed. So the gate becomes
\[
 Y(B-v)\ \to\ X\big((A-c_0)^+\big). \tag{15}
\]
The same holds with the axes exchanged. Hence \(P^\vee\) is a corridor, and its gates correspond to those of \(P\). A dominated gate goes to a dominated gate, interior coordinates stay interior, and different coordinates on an axis stay different. So \(P^\vee\) is regular.

**The mass.** In [SB, §4] give corresponding segments the same duration. The chains of the order of \(P^\vee\) are those of \(P\) in the opposite direction and have the same sums, so the completion times agree. The measure is a product and does not change either. Hence \(C(P^\vee)=C(P)\). This also holds for all dilations of the two corridors, which correspond to each other. So \(F\) and \(D_{\mathrm{tot}}\) agree, and \(I\) too. The initial lengths on the two outer sides are exchanged with the final ones, so \(E\) does not change. When a corridor is opened, the source of each gate moves back and its target moves forward by the same length. By (15) the same is true for the reversed gate, so opening commutes with reversal and \(\mathcal B\) agrees.

**The two sums.** By [SB, (36c)], the contribution of the gate \(X(c_0)\to Y(v^+)\) to \(\mathsf S_P[z]\) is the one-sided rate of \(F\) per unit increase of its target \(v\). Its contribution to \(\mathsf C_P[z]\) is the rate per unit decrease of its source \(c_0\). In (15) an increase of \(v\) is a decrease of the source \(B-v\), and a decrease of \(c_0\) is an increase of the target \(A-c_0\). For small changes of one gate both corridors remain regular and have the same mass. So the two rates of each gate are those of the reversed gate in the other order. Add over all gates of both directions. \(\square\)

Formula (14) concerns only the sums that are linear in \(z\). It says nothing about the fields themselves or about the sums of \(z^2\).

## 6. Rows with two slopes

As in [B], put \(a_0=173/200\), \(\epsilon=3/2000\) and \(\bar\zeta=329/200\), and let \(G_{t,0},G_{t,1}\) be the functions \(G_{t,p}\) of [B, §3] for \(p=0,1\). In this section \(t\) is the factor that scales the past.

**Proposition 7.** Let \(0<t\le1\) and \(0<\lambda_{\mathsf S},\lambda_{\mathsf C}<a_0\). For \(i=0,1\) let \(\tau_i\ge\max_{0\le z\le1}\big(\lambda_{\mathsf S}z-G_{t,i}(z)\big)\). Then (G+) holds in every regular corridor with both sides positive for the row \((m,a,\sigma,L)\) given by
\[
 \begin{aligned}
 m&=\frac{2479/(10000\,t)+\epsilon}{1+\epsilon},&\qquad
 a&=\frac t{1+\epsilon}\Big[a_0-\frac{\lambda_{\mathsf S}+\lambda_{\mathsf C}}2\Big],\\
 \sigma&=\frac t{2(1+\epsilon)}\Big[\tau_0+(\bar\zeta-1)\tau_1+\frac{\bar\zeta\lambda_{\mathsf C}^2}{4a_0}\Big],&\qquad
 L&=\frac{ta_0}{1+\epsilon}.
 \end{aligned} \tag{16}
\]

*Proof.* The numbers \(\tau_i\) are nonnegative, as \(z=0\) shows. Since \(G_{t,p}\) is affine in \(p\),
\[
 G_{t,p}(z)\ \ge\ \lambda_{\mathsf S}z-(1-p)\tau_0-p\,\tau_1,\qquad
 a_0z^2\ \ge\ \lambda_{\mathsf C}z-\frac{\lambda_{\mathsf C}^2}{4a_0}.
\]
Insert the first in the sum over the steps in [B, (7)] and the second in the sum over the corners. By [B, Lemma 1] and the integrals of \(w\) in [B, §1],
\[
 2\int\mathcal H[Z_t]\ \le\ 2a_0\mathcal B+a_0\zeta(2)E-\lambda_{\mathsf S}\,\mathsf S_P[z]-\lambda_{\mathsf C}\,\mathsf C_P[z]
 +T\Big[\tau_0+(\zeta(2)-1)\tau_1+\frac{\zeta(2)\lambda_{\mathsf C}^2}{4a_0}\Big]. \tag{17}
\]
Take the mean of this inequality and the one for \(P^\vee\). By Lemma 6 the quantities \(\mathcal B\), \(E\) and \(T\) are the same, and by (14) and [B, (2)]
\[
 \tfrac12\big(\lambda_{\mathsf S}\mathsf S_P[z]+\lambda_{\mathsf C}\mathsf C_P[z]\big)+\tfrac12\big(\lambda_{\mathsf S}\mathsf S_{P^\vee}[z]+\lambda_{\mathsf C}\mathsf C_{P^\vee}[z]\big)
 =\frac{\lambda_{\mathsf S}+\lambda_{\mathsf C}}2\big(\mathsf S_P[z]+\mathsf C_P[z]\big)=(\lambda_{\mathsf S}+\lambda_{\mathsf C})\,\mathcal B .
\]
Take also the mean of [B, (6)] for \(P\) and \(P^\vee\), which have the same \(F\) and \(I\). Use the mean of (17) in it, with \(\zeta(2)<\bar\zeta<2\). \(\square\)

If \(\lambda_{\mathsf S}=\lambda_{\mathsf C}\), this is [B, Proposition 2]. Since \(a>0\), [SB, Lemma 7] needs these rows only for regular corridors.

## 7. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 101 rows in this order.

1. The 22 rows (11), in increasing order of \(\beta\).
2. The 35 rows (16) with the values of \(t\), \(\lambda_{\mathsf S}\) and \(\lambda_{\mathsf C}\) in the second table below.
3. The 44 rows [B, (13)] for the pair [B, (11)], with the values of \(m\) and \(x\) in the third table. They satisfy \(m\ge1/40\) and \(0\le2x<1\), as [B, Proposition 4] requires.

The rows of items 2 and 3 keep their positive fourth coordinate \(L\).

**What the rows need.** The rows of item 1 depend on the analytic part of [PM] and [TP], on the finite check of [TP, §3] and on [MG, §§1–2]. Those of item 2 depend on [B, §§1–4] and on the estimate (A) of [U, §§1–4] with the certificates of [S]. Those of item 3 depend on the reductions of [SB, §10] and on the finite check of [B, §5] with its subdivision trees. Items 2 and 3 use the calculations at the gates in [SB, §§10.2–10.3] and the bound \(\zeta(2)<329/200\), verified in [PM, §8].

**The quotient.** The 102 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 90231,\ 153574,\ 201020,\ 240413,\ 275562,\ 308042,\ 338426,\ 367261,\ 394767,\ 421007,\ 447712,\\
 473248,\ 498210,\ 522497,\ 545837,\ 568515,\ 590386,\ 612034,\ 631589,\ 650898,\ 668909,\ 685618,\\
 733170,\ 734116,\ 736215,\ 738271,\ 740264,\ 742194,\ 744063,\ 745875,\ 747631,\ 749335,\ 750988,\\
 752590,\ 754144,\ 755656,\ 757202,\ 760693,\ 763778,\ 766425,\ 768803,\ 771062,\ 773289,\ 775519,\\
 777761,\ 780012,\ 782269,\ 784529,\ 786794,\ 789067,\ 791347,\ 793626,\ 795879,\ 798060,\ 800111,\\
 802000,\ 803765,\ 805474,\ 806048,\ 806910,\ 807767,\ 808614,\ 809450,\ 810277,\ 811092,\ 811896,\\
 812689,\ 813471,\ 814240,\ 814997,\ 815741,\ 816472,\ 817189,\ 817893,\ 818582,\ 819258,\ 819918,\\
 820562,\ 821191,\ 821803,\ 822399,\ 822978,\ 823540,\ 824083,\ 824607,\ 825113,\ 825599,\ 826065,\\
 826511,\ 826935,\ 827338,\ 827719,\ 828076,\ 828411,\ 828721,\ 829007,\ 829202,\ 829326,\ 829443,\\
 829745,\ 830047,\ 830348 .
 \end{gathered} \tag{18}
\]
The first is \(d_0\). Compute the quotient [PM, (25)] by the recursion of [PM, §8], with the same enclosures and rounding. The final value of \(\rho\) is now \(0.830348\). The endpoint \(e_0\) is a fraction that the programs print. It satisfies \(0.98823<e_0<0.98824\), so \(e_0<1\) as the lemma requires. The lower bound for the quotient, multiplied by \(10^{16}\) and rounded down, is \(4008722360605174\). This proves (1).

**The first 22 rows.** The columns \(\beta\), \(\lambda_*\) of the next table are exact. The others are rounded, \(\delta\) down and \(D\), \(m'\), \(\sigma'\) up. The evaluation uses the exact fractions. Compared with the rows of [MG, §3], \(m'\) is smaller and \(\sigma'\) slightly larger.

| \(100\beta\) | \(\lambda_*\) | \(D\) | \(\delta\) | \(m'\) | \(\sigma'\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 0.0392185 | 0.072549797 | 0.000638356543 | 0.969362976995 | 0.00014376506334 |
| 6 | 0.0847519 | 0.057339221 | 0.000556091473 | 0.939448216523 | 0.00055195588700 |
| 9 | 0.1238929 | 0.081024671 | 0.000482570693 | 0.909524764268 | 0.00125400761446 |
| 12 | 0.1610827 | 0.088323351 | 0.000428910719 | 0.879581376537 | 0.00226225395565 |
| 15 | 0.1970937 | 0.107233424 | 0.000387794171 | 0.849625299806 | 0.00359194618894 |
| 18 | 0.2312447 | 0.125429434 | 0.000332281542 | 0.819682407841 | 0.00525858463130 |
| 21 | 0.2631469 | 0.148562720 | 0.000274764548 | 0.789740371878 | 0.00727718742263 |
| 24 | 0.2935494 | 0.165753667 | 0.000355148672 | 0.759668429903 | 0.00967320110398 |
| 27 | 0.3227111 | 0.180537199 | 0.000316477458 | 0.729708202367 | 0.01244115194159 |
| 30 | 0.3507847 | 0.196652509 | 0.000348145483 | 0.699683138967 | 0.01560743877360 |
| 33 | 0.3675604 | 0.211336552 | 0.000293876062 | 0.669735741618 | 0.01919254960169 |
| 36 | 0.3797215 | 0.223461597 | 0.000243237732 | 0.639783859931 | 0.02321415842409 |
| 39 | 0.3896912 | 0.233911155 | 0.000407202811 | 0.609642474658 | 0.02771671493149 |
| 42 | 0.3996031 | 0.244569422 | 0.000400255076 | 0.579652854443 | 0.03266312562623 |
| 45 | 0.4077726 | 0.252553930 | 0.000401090925 | 0.549656382164 | 0.03808326378256 |
| 48 | 0.4172566 | 0.259580431 | 0.000415805812 | 0.519648314555 | 0.04398797983158 |
| 51 | 0.4244759 | 0.263843990 | 0.000464051879 | 0.489612483720 | 0.05038579847247 |
| 54 | 0.4343382 | 0.265952993 | 0.000656638385 | 0.459459058505 | 0.05731488328382 |
| 57 | 0.4463684 | 0.266160276 | 0.000722865787 | 0.429412953318 | 0.06469370990804 |
| 60 | 0.4574364 | 0.267617907 | 0.000766522587 | 0.399386443355 | 0.07255360785844 |
| 63 | 0.4842148 | 0.267745696 | 0.000789272107 | 0.369379492303 | 0.08087748728824 |
| 66 | 0.5265539 | 0.268364571 | 0.000801672766 | 0.339383098614 | 0.08964767055065 |

**The 35 rows with two slopes.** The bounds \(\tau_i\) are computed by the 28 bisections of [B, §4] with \(\lambda_{\mathsf S}\) in place of \(\lambda\), and \(\sigma\) is rounded up to a multiple of \(10^{-14}\). The order is down the left half and then the right half.

| \(10^6t\) | \(10^6\lambda_{\mathsf S}\) | \(10^6\lambda_{\mathsf C}\) | \(10^{14}\sigma\) | \(10^6t\) | \(10^6\lambda_{\mathsf S}\) | \(10^6\lambda_{\mathsf C}\) | \(10^{14}\sigma\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 813333 | 42867 | 159583 | 640532359981 | 1000000 | 17194 | 101302 | 287999062948 |
| 826667 | 41170 | 157161 | 627859041207 | 1000000 | 16401 | 97623 | 266883398981 |
| 840000 | 39190 | 153858 | 607557090799 | 1000000 | 15621 | 93924 | 246519092110 |
| 853333 | 37295 | 150638 | 587878193904 | 1000000 | 14849 | 90179 | 226780161195 |
| 866667 | 35489 | 147516 | 568955058390 | 1000000 | 14086 | 86392 | 207710461833 |
| 880000 | 33768 | 144488 | 550750496744 | 1000000 | 13334 | 82576 | 189389675122 |
| 893333 | 32130 | 141552 | 533253095473 | 1000000 | 12595 | 78738 | 171864278200 |
| 906667 | 30573 | 138705 | 516444175392 | 1000000 | 11867 | 74876 | 155127970059 |
| 920000 | 29096 | 135944 | 500307971857 | 1000000 | 11149 | 70985 | 139170624301 |
| 933333 | 27695 | 133266 | 484812261246 | 1000000 | 10441 | 67058 | 123983376665 |
| 946667 | 26367 | 130664 | 469906651290 | 1000000 | 9741 | 63095 | 109577618445 |
| 960000 | 25111 | 128139 | 455597366920 | 1000000 | 9054 | 59124 | 96064541535 |
| 973333 | 23926 | 125689 | 441873920080 | 1000000 | 8390 | 55209 | 83637818467 |
| 986667 | 22789 | 123234 | 428147613140 | 1000000 | 7766 | 51458 | 72560854447 |
| 1000000 | 21294 | 119103 | 402606824258 | 1000000 | 7196 | 47969 | 62981482577 |
| 1000000 | 20004 | 113711 | 365680552174 | 1000000 | 6676 | 44742 | 54735755154 |
| 1000000 | 18931 | 109082 | 335526526147 | 1000000 | 6188 | 41670 | 47433838029 |
| 1000000 | 18021 | 105051 | 310412639257 |  | | | |

**The 44 rows of the third kind.** The order is down each part of the table in turn. The values of \(a\) and \(\sigma\) are the exact fractions in [B, (13)].

| \(10^6m\) | \(10^6x\) | \(10^6m\) | \(10^6x\) | \(10^6m\) | \(10^6x\) | \(10^6m\) | \(10^6x\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 156667 | 22937 | 120000 | 14526 | 83333 | 7520 | 46667 | 2534 |
| 153333 | 22251 | 116667 | 13819 | 80000 | 6976 | 43333 | 2199 |
| 150000 | 21432 | 113333 | 13124 | 76667 | 6449 | 40000 | 1886 |
| 146667 | 20620 | 110000 | 12443 | 73333 | 5938 | 36667 | 1595 |
| 143333 | 19819 | 106667 | 11776 | 70000 | 5446 | 33333 | 1327 |
| 140000 | 19028 | 103333 | 11123 | 66667 | 4972 | 30000 | 1112 |
| 136667 | 18249 | 100000 | 10484 | 63333 | 4517 | 28333 | 969 |
| 133333 | 17481 | 96667 | 9861 | 60000 | 4080 | 26667 | 861 |
| 130000 | 16724 | 93333 | 9252 | 56667 | 3664 | 25000 | 673 |
| 126667 | 15979 | 90000 | 8659 | 53333 | 3267 | 25000 | 404 |
| 123333 | 15246 | 86667 | 8081 | 50000 | 2890 | 25000 | 135 |

**The data.** The file `reversal/data.json` has the partition points and the parameters of the rows of items 2 and 3, in units of \(10^{-6}\). Its SHA-256 digest is

`76c20225bfaa7cc3beab62154e0a44772a076fd38e994e690a70020fb2f22139`

The field `KNOTS` has the values (18). The fields `TS`, `STEP` and `CORNER` have \(t\), \(\lambda_{\mathsf S}\) and \(\lambda_{\mathsf C}\), and `MS` and `XS` have \(m\) and \(x\).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B reversal/verify.py
python3 -I -B reversal/independent/check.py
```

The first program takes the 22 rows from `reversal/profiles.py`, which computes (2), (4), (5) and (11) with fractions from the constants and the table of [TP]. It computes the other rows with fractions too, repeats the calculations of [B, §4] for \(\tau_i\), and evaluates the quotient with the functions of `thirds/verify.py`.

The second program reads \(\sigma\), \(X\) and \(Y\) from the table in `thirds/article.md` and takes the constants of the intervals from `thirds/independent/quadrature.py`. It computes the 101 rows again with fractions. For \(\tau_i\) it uses that \(\lambda_{\mathsf S}z-G_{t,i}(z)\) is concave by [B, Lemma 3], and takes the value at the intersection of two rational tangents. This gives slightly smaller values of \(\sigma\) in the 35 rows of item 2, and the other rows are the same. It integrates \(K\) of [SB, Lemma 7] directly, as in `margins/independent/check.py`, with its own enclosures for the powers. It confirms \(e_0\) and the bound (1).

Neither program repeats the finite check of [TP]. For this run `thirds/quadrature.py`. They do not repeat the checks of the subdivision trees of [B] or of the certificates of [S] and [U], and they do not check the proofs of Sections 1 to 6. See `reversal/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the analytic part of [PM], [TP], [MG] and [B] and on the computer-checked inequalities of [TP], [S], [U] and [B]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[MG] A. Perez-Valseca. [*Quadrature margins and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.13.0/margins/margins.pdf), release 2.13.0.

[TP] A. Perez-Valseca. [*Three-piece weights and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.13.0/thirds/thirds.pdf), release 2.13.0.

[PM] A. Perez-Valseca. [*Paired marks and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.13.0/paired/paired.pdf), release 2.13.0.

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.13.0/sharper-bounds/sharper-bounds.pdf), release 2.13.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.13.0/supplement/supplement.pdf), release 2.13.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.13.0/updates/updates.pdf), release 2.13.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.13.0/boundary/boundary.pdf), release 2.13.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
