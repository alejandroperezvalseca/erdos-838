# Ordered profiles and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

30 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** This note continues [ED], which gives \(c\ge0.4010393296125924\) in release 2.15.0. We prove
\[
  c\ \ge\ 0.4011813339411000\ >\ 0.40118 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.40118<c<0.44320\). The proof of (1) does not use the upper bound. It deduces the bound from the rows with intermediate steps of the unrefereed manuscript [H], through [SB, §§2–3 and Lemma 7]. All decimals in inequalities are exact.

**What changes.** The 79 rows of [ED] that open the gates stay the same. The 22 rows that keep the gates are replaced by 20 new ones, so there are 99 rows. Three changes improve them.

1. *Order.* In [ED] each field of the future was bounded at each mark separately. But the fields at a point of a corridor satisfy a monotonicity condition in the mark. Section 6 uses it. A finite recursion bounds the integral over all fields that satisfy it.
2. *Curve.* On the curve \(\eta=0\) the bound of [ED] used the worst of two values. Sections 3 and 4 use instead the actual weight of each value and an additional term, both controlled by a single field.
3. *Weights.* In five rows the weights of [TP] are replaced by weights with two independent profiles (Section 1). The finite check of [TP] is not repeated for them. Section 5 compares the new weights with the old ones, and the comparison can have either sign.

Section 7 describes the finite calculations, Section 8 gives the rows and Section 9 evaluates (1).

We use the notation of [PM], [TP] and [ED]. In particular \(p,q\in(0,1)\) are the marks, \(\bar p=1-p\), \(\bar q=1-q\), \(d=1-\bar p\bar q\) and \(m=1-\beta\). The functions \(\eta\), \(\Lambda_p=\bar p+d\ell\), \(\Lambda_q=\bar q+dk\), \(\chi\) and \(\Pi\) are those of [PM, (2) and (8)], \(\mathcal K\) is the region \(k,\ell,\eta\ge0\), and \(\mathcal Q=[0,\lambda_p]\times[0,\lambda_q]\subset\mathcal K\). The measure is \(d\nu=dp\,dq/d\), and \(E(t)=\iint\varepsilon\,d\nu\) with \(\varepsilon=e^{-t(1/p-1)}\).

## 1. Weights with two profiles

Fix a row of [TP, §3], with its \(\beta\) and its constants \(\lambda_p\) on the 55 intervals. On each interval choose a constant \(\gamma_p\) with \(0\le\gamma_p\le m\) and two continuous functions \(G_p\) and \(H_p\) on \([0,\infty)\) that are affine on each third of \([0,\lambda_p]\) and zero for \(k\ge\lambda_p\). Let \(x_i\) and \(y_i\) be the values of \(G_p\) and \(H_p\) at \(i\lambda_p/3\), so that \(x_3=y_3=0\). We require
\[
 \begin{gathered}
 x_0\le1,\qquad \lambda_px_0\le2\beta,\qquad \tfrac13\ge x_0-x_1\ge x_1-x_2\ge x_2>0,\\
 0\le y_i-y_{i+1}\le x_i-x_{i+1}\qquad(i=0,1,2).
 \end{gathered} \tag{2}
\]
Put
\[
 \begin{gathered}
 \Gamma_p(k)=\int_0^kG_p,\qquad \Phi_p(k)=\int_0^kH_p,\qquad M_p=\Gamma_p(\lambda_p),\qquad N_p=\Phi_p(\lambda_p),\\
 \varphi_p(k)=mk+\Gamma_p(k),\qquad \psi_p(k)=\gamma_pk+\Phi_p(k).
 \end{gathered}
\]
The same constants and functions are used for \(q\). The weights of [TP] are the case \(H_p=\theta_pG_p\), and they satisfy (2) by [TP, (2)]. By (2) the functions \(G_p\), \(H_p\) and \(G_p-H_p\) are nonnegative and nonincreasing. So \(0\le\psi_p\le\varphi_p\). Since \(G_p\) is also convex, \(M_p\le\lambda_px_0/2\le\beta\). In place of [TP, (6)] put
\[
 \begin{aligned}
 \Pi_1&=\varepsilon\big[m+\gamma_p(1-\varepsilon-\varepsilon\kappa_p)+\bar p\,M_p+\big((1-\varepsilon)\bar p-\varepsilon\,\omega_p\big)N_p\big],\\
 \Pi_2&=\varepsilon\big[m-\gamma_q\kappa_q+\bar q\,M_q-\omega_qN_q\big].
 \end{aligned} \tag{3}
\]

**Lemma 1.** For weights that satisfy (2) the following holds.

1. [PM, Proposition 2] is valid for every \(\sigma\ge\int_0^1M_p\,dp\).
2. At the points of \(\mathcal K\) with \(\eta=0\),
\[
 \Pi\ \ge\ \Lambda_pk\,\Pi_1+\bar q\ell\,\Pi_2+m\,\varepsilon\,d\,k\ell,\qquad \Lambda_pk+\bar q\ell=1 . \tag{4}
\]
3. On \(\mathcal K\) we have \(\Pi\ge\min\{\Pi_1,\Pi_2,\min_{\mathcal S}\Pi\}\), where \(\mathcal S\) is the set of 24 segments of [TP, §2].

*Proof.* **Part 1.** The functions \(\varphi_p,\psi_p\) vanish at 0 and are continuously differentiable with bounded derivatives, so [PM, Lemma 1] applies. The proof of [PM, Proposition 2] uses \(\psi_p\) only through this and through \(0\le\psi_p\le\varphi_p\). In the estimate of the cost, \(\Gamma_p\le M_p\).

**Part 2.** For \(-1\le\tau\le1\) the function \(\Gamma_p+\tau\Phi_p\) is concave. Its derivative is \(G_p+\tau H_p\) for \(\tau\ge0\), and \((1+\tau)G_p-\tau(G_p-H_p)\) for \(\tau<0\). In both cases it is nonincreasing. On \(\mathcal K\) we have \(k\le1/\bar p\), and \(\lambda_p\le1\le1/\bar p\) by [PM, (6)]. Hence \(\Gamma_p(k)+\tau\Phi_p(k)\ge\bar pk\,(M_p+\tau N_p)\).

Put \(\tau=1-\varepsilon-\varepsilon\kappa_p\). As \(\omega_p=\bar p\kappa_p\le\Lambda_p\kappa_p\), the terms of \(\Pi\) with \(\varphi_p\) and \(\psi_p\) are at least \(\varepsilon\Lambda_p[\varphi_p(k)+\tau\psi_p(k)]\), and this is at least \(\Lambda_pk\,\Pi_1\). In the terms with \(\varphi_q\) and \(\psi_q\) write \(\Lambda_q=\bar q+dk\). With \(\tau=-\kappa_q\) and \(\omega_q=\bar q\kappa_q\),
\[
 \varepsilon\bar q\,\big[\varphi_q(\ell)-\kappa_q\psi_q(\ell)\big]+\varepsilon\,dk\,\varphi_q(\ell)\ \ge\ \bar q\ell\,\Pi_2+m\,\varepsilon\,d\,k\ell .
\]
The identity in (4) is \(\eta=0\).

**Part 3.** On the curve \(\eta=0\) use (4). Outside \(\mathcal Q\) the functions \(G_p,H_p\) or \(G_q,H_q\) are zero and their primitives are constant. So \(\Pi\) is affine in \(k\) for \(k\ge\lambda_p\) and in \(\ell\) for \(\ell\ge\lambda_q\), and the reduction to \(\mathcal Q\) and the curve is the one of [PM, Lemma 3].

Consider the interior of one of the nine rectangles of [TP, §2]. There \(G_p,G_q\) have slopes \(-s_p,-s_q\) with \(s_p,s_q>0\). Let \(\theta_p\) be the quotient of the slopes of \(H_p\) and \(G_p\) on the third that contains \(k\), and \(\theta_q\) the one for \(\ell\). By (2), \(\theta_p,\theta_q\in[0,1]\), and \(\psi_p''=\theta_pG_p'\), \(\psi_q''=\theta_qG_q'\). It does not matter that \(\psi_p'\) itself need not be \(\gamma_p+\theta_pG_p\). Indeed the second derivatives of \(\Pi\) are
\[
 \begin{aligned}
 \Pi_{kk}&=\varepsilon s_p\big[(1+(1-\varepsilon)\theta_p)\Lambda_p+\varepsilon\,\omega_p\theta_p\big],\qquad
 \Pi_{\ell\ell}=s_q\big[(2-\varepsilon)\Lambda_q+\varepsilon\,\omega_q\theta_q\big],\\
 \Pi_{k\ell}&=\varepsilon(1+(1-\varepsilon)\theta_p)\,s_p\Lambda_q+s_q\Lambda_p+d\,\big[\varepsilon\varphi_p'+\varepsilon(1-\varepsilon)\psi_p'+\varepsilon\varphi_q'-\chi\big].
 \end{aligned}
\]
In the last bracket \(\psi_p'\) cancels, and the bracket is \(\varepsilon(1+m)-(1-\varepsilon)G_q(\ell)\). So the three formulas in [TP, (8)] hold. The derivative \(\Pi_k\) contains \(-\varepsilon^2\omega_p\psi_p'\), and the proof of [TP, Lemma 2] uses only \(\psi_p'\ge0\) there. Finally [TP, Lemma 1] holds because \(G_q\) is convex and its slopes are negative with \(s_q\le3(x_0-x_1)/\lambda_q\le1/\lambda_q\). With these facts the proof of [TP, Lemma 2] applies in its two cases without change. It shows that \(\Pi\) has no local minimum inside a rectangle. \(\square\)

**The function \(V\).** Define \(V=\varepsilon-\min\{\Pi_1,\Pi_2,\min_{\mathcal S}\Pi\}\) as in [TP, §2], with the values (3). In \(\Pi\) the coefficient of \(\varepsilon^2\) is \(-\eta\psi_p'-(\Lambda_p+\omega_p)\psi_p\), and in \(\Pi_1\) it is \(-\gamma_p(1+\kappa_p)-(\bar p+\omega_p)N_p\). They are not positive, and \(\Pi_2\) is linear in \(\varepsilon\). As before \(\Pi_2\le\varepsilon(m+M_q)\le\varepsilon\), and \(\Pi=\eta\,G_q\ge0\) at \(\varepsilon=0\). So \(V\) is convex and nondecreasing in \(\varepsilon\), nonnegative, and zero at \(\varepsilon=0\). In \(\varepsilon-\Pi\), \(\varepsilon-\Pi_1\) and \(\varepsilon-\Pi_2\) the numbers \(\kappa_p,\omega_p,\kappa_q,\omega_q\) still have nonnegative coefficients that do not depend on the marks. The other terms are affine in each mark. So the interpolation of [PM, §6] applies.

As in [MG, (3)] put \(\beta_*=\beta-\max_J(1-q_J)M_J\), where \(J\) runs over the 55 intervals, \(q_J\) is the lower end of \(J\) and \(M_J\) is the new value of \(M_q\) on \(J\). Then \(\beta_*\ge0\) and \(\Pi_2\le(1-\beta_*)\,\varepsilon\).

## 2. Ordered pairs

We call an admissible pair \(k(p),\ell(q)\) of [ED, §5] *ordered* if the functions
\[
 \frac{k(p)}{1+p\,k(p)}\qquad\text{and}\qquad\frac{\ell(q)}{1+q\,\ell(q)}
\]
are nonincreasing. Their values are in \([0,1]\), since \(\bar pk\le1\) and \(\bar q\ell\le1\) by \(\eta\ge0\). At almost every point of any corridor the fields of the future are ordered by the comparison following [SB, §10.3, (36d)], as explained in [RV, proof of Lemma 4]. It suffices to compare rational marks on a common set of full measure. Continuity in the marks by [SB, (16)–(17)] then gives all comparisons. The fields are the same for all pure pairs of [PM, §2] and for all \(t\). If the axes are exchanged, the pair is still ordered.

For \(p,q\) in two of the intervals put \(\tilde k=\min\{k(p),\lambda_p\}\), \(\tilde\ell=\min\{\ell(q),\lambda_q\}\) and
\[
 \tilde\Pi=\Pi(k,\ell)-m\,\varepsilon\,d\,\big(k\ell-\tilde k\tilde\ell\big),\qquad
 V_1=\max\big\{\beta_*\varepsilon,\ \varepsilon-\tilde\Pi\big\},\qquad
 \mathcal N(t)=\iint V_1\,d\nu . \tag{5}
\]

**Lemma 2.** We have \(V_1\le V\). For a fixed pair and fixed marks \(V_1-\beta_*\varepsilon\) is convex in \(\varepsilon\), nonnegative, and zero at \(\varepsilon=0\).

*Proof.* Clearly \(\beta_*\varepsilon\le\varepsilon-\Pi_2\le V\). The proof of [RV, Lemma 3], with (4) and Lemma 1 for the present weights, gives \(\tilde\Pi\ge\varepsilon-V\). Its interpolation is linear in the coordinate that moves, and \(\tilde k,\tilde\ell\) do not change in it. The coefficient of \(\varepsilon^2\) in \(\tilde\Pi\) is that of \(\Pi\), which is not positive for \(\eta\ge0\). At \(\varepsilon=0\) we have \(\tilde\Pi=\eta\,G_q\ge0\). \(\square\)

## 3. The two weights on the curve

For \(\eta=0\) put \(\vartheta=\Lambda_pk\), so \(\bar q\ell=1-\vartheta\). Eliminating \(\ell\) gives \(\vartheta=k/(\bar q+dk)\). By (4) and (5),
\[
 \tilde\Pi\ \ge\ \vartheta\,\Pi_1+(1-\vartheta)\,\Pi_2+m\,\varepsilon\,d\,\tilde k\tilde\ell . \tag{6}
\]
We bound \(\vartheta\) and \(\tilde k\tilde\ell\) in terms of \(k\) only, and then in terms of \(\ell\) only. Let \([\bar p_-,\bar p_+]\) and \([\bar q_-,\bar q_+]\) be the ranges of \(\bar p\) and \(\bar q\) for the two intervals, and put
\[
 \vartheta_\pm=\frac{\lambda_p}{\lambda_p+\bar q_\mp\,(1-\bar p_\pm\lambda_p)},\qquad
 \upsilon_\pm=\bar q_\pm\,\lambda_q . \tag{7}
\]
These numbers are in \([0,1]\).

**Lemma 3.** On the curve \(\eta=0\) the following holds.

1. If \(k\le\lambda_p\), then \(\vartheta_-k/\lambda_p\le\vartheta\le\vartheta_+\) and \(\tilde k\tilde\ell=k\lambda_q\).
2. If \(k\ge\lambda_p\), then \(\vartheta\ge\vartheta_-\) and \(\tilde k\tilde\ell\ge\lambda_p\lambda_q(1-\vartheta)\).
3. If \(\ell\le\lambda_q\), then \(\upsilon_-\ell/\lambda_q\le1-\vartheta\le\upsilon_+\ell/\lambda_q\) and \(\tilde k\tilde\ell=\lambda_p\ell\).
4. If \(\ell\ge\lambda_q\), then \(1-\vartheta\ge\upsilon_-\) and \(\tilde k\tilde\ell\ge\lambda_q\min\{\bar q_-,\lambda_p\}\,\vartheta\).

*Proof.* For fixed marks \(\vartheta\) increases with \(k\). At \(k=\lambda_p\) its value is between \(\vartheta_-\) and \(\vartheta_+\), because \(\bar q+d\lambda_p=\lambda_p+\bar q(1-\bar p\lambda_p)\) and \(\bar p\lambda_p\le1\). If \(k\le\lambda_p\), then \(\bar q+dk\le\bar q+d\lambda_p\), which gives the lower bound in the first case. There \(\ell\ge\lambda_q\), because \(\mathcal Q\subset\mathcal K\). In the third case \(k\ge\lambda_p\) for the same reason, and \(1-\vartheta=\bar q\ell\). The bounds for \(\vartheta\) in the other two cases follow.

In the second case \(\tilde k\tilde\ell=\lambda_p\min\{\ell,\lambda_q\}\). We have \(\ell\ge\lambda_q\bar q\ell=\lambda_q(1-\vartheta)\), because \(\lambda_q\bar q\le1\), and \(\lambda_q\ge\lambda_q(1-\vartheta)\). In the fourth case \(\tilde k\tilde\ell=\lambda_q\min\{k,\lambda_p\}\). Here \(k=\vartheta(\bar q+dk)\ge\bar q_-\vartheta\) and \(\lambda_p\ge\lambda_p\vartheta\). \(\square\)

## 4. Eight controls for one field

Let \(a,b,h\) and \(w_a,w_b,\varsigma_h\) be the vertices and the interpolation functions of [ED, §6]. So \(a\) and \(b\) are the 110 ends of the intervals of \(p\) and \(q\), and \(0\le h\le48\). A hat denotes the functions computed at a vertex, with the four numbers of [PM, (20)] rounded up. Let \((B_{ij})_{0\le i,j\le6}\) be the matrix of Bernstein coefficients of \(\hat\Pi\) at \(\varepsilon=h/48\) from [ED, §7], and \(\mu(C)\) the minimum of the three quadratic polynomials with coefficients \((C_0,\dots,C_6)\). At this vertex put
\[
 \begin{gathered}
 K_i^\circ=\min\Big\{(1-\beta_*)\frac h{48},\ \mu(B_{i\,\cdot})\Big\},\qquad L_j^\circ=\min\Big\{(1-\beta_*)\frac h{48},\ \mu(B_{\cdot\,j})\Big\},\\
 T(z)=z\,\hat\Pi_1+(1-z)\,\hat\Pi_2,\qquad
 \varrho=m\,\frac h{48}\,d\,\lambda_p\lambda_q,\qquad \varrho'=m\,\frac h{48}\,d\,\lambda_q\min\{\bar q_-,\lambda_p\},
 \end{gathered}
\]
where \(d\) is taken at the vertex. For \(0\le i,j\le6\) let
\[
 \begin{aligned}
 K_i&=\min\big\{K_i^\circ,\ T(\vartheta_-i/6)+\varrho\,i/6,\ T(\vartheta_+)+\varrho\,i/6\big\},\\
 L_j&=\min\big\{L_j^\circ,\ T(1-\upsilon_-j/6)+\varrho\,j/6,\ T(1-\upsilon_+j/6)+\varrho\,j/6\big\},\\
 K_7&=\min\big\{K_6^\circ,\ \hat\Pi_1,\ T(\vartheta_-)+(1-\vartheta_-)\varrho\big\},\\
 L_7&=\min\big\{L_6^\circ,\ \hat\Pi_2,\ T(1-\upsilon_-)+(1-\upsilon_-)\varrho'\big\}.
 \end{aligned} \tag{8}
\]
Eight numbers \(C=(C_0,\dots,C_7)\) define a function \(\mathcal F_\lambda(C,k)\) of \(k\ge0\). On \([0,\lambda)\) it is given by the three quadratic polynomials with Bernstein coefficients \(C_0,\dots,C_6\) on the thirds of \([0,\lambda]\), and for \(k\ge\lambda\) it is the constant \(C_7\). It is linear in \(C\), and it does not decrease when a coordinate of \(C\) increases. We write \(K_{abh}\) and \(L_{abh}\) for the two vectors in (8).

**Lemma 4.** For every admissible pair, with \(k=k(p)\) and \(\ell=\ell(q)\),
\[
 \begin{aligned}
 V_1&\ \le\ \sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\Big[\frac h{48}-\mathcal F_{\lambda_p}(K_{abh},k)\Big],\\
 V_1&\ \le\ \sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\Big[\frac h{48}-\mathcal F_{\lambda_q}(L_{abh},\ell)\Big].
 \end{aligned} \tag{9}
\]

*Proof.* We prove the first bound. The functions \(\varsigma_h\) interpolate \(\varepsilon\) exactly, and all coordinates of \(K_{abh}\) are at most \((1-\beta_*)h/48\). So the right side is at least \(\beta_*\varepsilon\), and it remains to bound \(\varepsilon-\tilde\Pi\). Fix \(p,q,\varepsilon\). The right side depends only on \(k\).

*Points of \(\mathcal Q\).* Here \(\tilde\Pi=\Pi\). As in [ED, Lemma 7], \(\varepsilon-\Pi(k,\ell)\) is at most the interpolation of \(h/48-\hat\Pi(k,\ell)\), and \(\hat\Pi(k,\ell)\) is at least the value at \(k\) of the quadratic polynomials with coefficients \(\mu(B_{i\,\cdot})\).

*Points of the curve.* Take \(\vartheta\) at the actual point \(p,q,k,\ell\) and keep this number fixed when interpolating. The functions \(\varepsilon-\Pi_1\) and \(\varepsilon-\Pi_2\) are bounded by the interpolations of their values with hats, and \(\varepsilon d\) is interpolated exactly. By (6) it is enough to bound \(T(\vartheta)+m(h/48)\,d\,\tilde k\tilde\ell\) from below at each vertex, where the bounds for \(\tilde k\tilde\ell\) in Lemma 3 are taken with this \(\vartheta\).

If \(k<\lambda_p\), put \(z=k/\lambda_p\). As \(T\) is affine, \(T(\vartheta)\ge\min\{T(\vartheta_-z),T(\vartheta_+)\}\). The first term is the smaller one if \(\hat\Pi_1\ge\hat\Pi_2\), and the second one otherwise. The choice does not depend on \(z\). Both \(T(\vartheta_-z)+\varrho z\) and \(T(\vartheta_+)+\varrho z\) are affine in \(z\), and their Bernstein coefficients are their values at \(z=i/6\). These are the last two terms of \(K_i\). If \(k\ge\lambda_p\), the bound is \(T(\vartheta)+(1-\vartheta)\varrho\) with \(\vartheta_-\le\vartheta\le1\). It is affine in \(\vartheta\), and its values at the ends are the last two terms of \(K_7\).

*The other points.* As in [ED, Lemma 5], \(\tilde\Pi\) is affine in \(\ell\) from \(\lambda_q\) to the curve for fixed \(k\), and in \(k\) from \(\lambda_p\) to the curve for fixed \(\ell\). If \(k<\lambda_p\) and \(\ell>\lambda_q\), move \(\ell\). The bound holds at both ends, and its right side does not depend on \(\ell\). If \(k\ge\lambda_p\), move \(k\) from \(\lambda_p\) to the curve. For all these \(k\) the function \(\mathcal F\) is the constant \(K_7\). At \(k=\lambda_p\) and \(\ell\le\lambda_q\) we are in \(\mathcal Q\), and the bound holds because \(K_7\le K_6^\circ\). At \(k=\lambda_p\) and \(\ell>\lambda_q\) move \(\ell\) from \(\lambda_q\) to the curve. At this second end the case \(k\ge\lambda_p\) of the curve applies.

For the second bound exchange the roles of \(k\) and \(\ell\) and use the last two cases of Lemma 3. If \(\ell<\lambda_q\), put \(z=\ell/\lambda_q\), so \(1-\vartheta\) is between \(\upsilon_-z\) and \(\upsilon_+z\). If \(\ell\ge\lambda_q\), the bound \(T(\vartheta)+\vartheta\varrho'\) is affine for \(0\le\vartheta\le1-\upsilon_-\). \(\square\)

For \(h=0\) all the numbers in (8) are zero, since \(\hat\Pi_1=\hat\Pi_2=0\) and the coefficients of \(\hat\Pi=\eta\,G_q\) are nonnegative.

## 5. Comparison with the table of [TP]

Let \(\mathcal M\) be the function [ED, (11)] for the weights of [TP] in the row that we fixed. By [ED, Lemma 6] its integral satisfies [ED, (12)], with the numbers \(X\) and \(Y\) of the table of [TP, §3]. Let \(K_*^{\mathrm{TP}}\) be the minimum in [ED, (13)] at a vertex for the weights of [TP], and let
\[
 K_*=\min\big\{\hat\Pi_1,\hat\Pi_2,K_0^\circ,K_2^\circ,K_4^\circ,K_6^\circ,L_0^\circ,L_2^\circ,L_4^\circ,L_6^\circ\big\}
\]
be the minimum for the current weights. In (8) we use \(\hat\Pi_1,\hat\Pi_2,\beta_*\) of the current profiles. For either set of profiles its own cap \((1-\beta_*)h/48\) leaves its minimum unchanged, since its \(\hat\Pi_2\) is no larger. In particular \(K_*^{\mathrm{TP}}\) uses only [TP]. So \(\mathcal M\) is the interpolation of \(h/48-K_*^{\mathrm{TP}}\), and \(V\) is at most the interpolation of \(h/48-K_*\). Put
\[
 Z_{abh}=\max\big\{0,\ K_*^{\mathrm{TP}}-K_*\big\} .
\]
If the weights are those of [TP], then \(Z_{abh}=0\). By (9) and by \(V_1\le V\),
\[
 \begin{aligned}
 \mathcal M-V_1&\ \ge\ \sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\,\big[\mathcal F_{\lambda_p}(K_{abh},k)-K_*^{\mathrm{TP}}\big],\\
 \mathcal M-V_1&\ \ge\ \sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\,\big[\mathcal F_{\lambda_q}(L_{abh},\ell)-K_*^{\mathrm{TP}}\big],\\
 \mathcal M-V_1&\ \ge\ -\sum_{a,b,h}w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)\,Z_{abh} .
 \end{aligned} \tag{10}
\]
So \(\mathcal M-V_1\) can be negative when the weights change, and the factor \(1/d\) needs some care.

**The factor \(1/d\).** For the cell of \(a,b\) let \(d_{ab}^-\) and \(d_{ab}^+\) be the least and the greatest value of \(d\) on the closed cell. They are the same for its four vertices. We have \(d_{ab}^-=0\) only if both intervals are the first one. We do not change the weights on the first interval, so \(Z_{abh}=0\) in this cell. If \(d_{ab}^->0\), then
\[
 0\ \le\ \frac1d-\frac1{d_{ab}^+}\ \le\ \frac1{d_{ab}^+}\cdot\frac{d_{ab}^+-d_{ab}^-}{d_{ab}^-} .
\]
Multiply one of the first two bounds in (10) by \(1/d_{ab}^+\), multiply the third by \(1/d-1/d_{ab}^+\), and add. With
\[
 \begin{aligned}
 D_{abh,i}&=K_{abh,i}-K_*^{\mathrm{TP}}-Z_{abh}\,\frac{d_{ab}^+-d_{ab}^-}{d_{ab}^-},\\
 D'_{abh,j}&=L_{abh,j}-K_*^{\mathrm{TP}}-Z_{abh}\,\frac{d_{ab}^+-d_{ab}^-}{d_{ab}^-}
 \end{aligned} \tag{11}
\]
for \(0\le i,j\le7\), where the last term is zero if \(Z_{abh}=0\), this gives for almost all marks
\[
 \begin{aligned}
 \frac{\mathcal M-V_1}d&\ \ge\ \sum_{a,b,h}\frac{w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)}{d_{ab}^+}\,\mathcal F_{\lambda_p}(D_{abh},k(p)),\\
 \frac{\mathcal M-V_1}d&\ \ge\ \sum_{a,b,h}\frac{w_a(p)\,w_b(q)\,\varsigma_h(\varepsilon)}{d_{ab}^+}\,\mathcal F_{\lambda_q}(D'_{abh},\ell(q)) .
 \end{aligned} \tag{12}
\]
In the first cell the third bound in (10) says that \(\mathcal M-V_1\ge0\), which is all we need there.

**Small values of \(\varepsilon\).** For \(\varepsilon\le1/3072\) only \(h=0\) and \(h=1\) contribute to (10), and \(\varsigma_1(\varepsilon)=48\,\varepsilon\). So \(\mathcal M-V_1\ge-Z_*\varepsilon\) with \(Z_*=48\max_{a,b}Z_{ab1}\). For \(t>0\),
\[
 \iint_{\varepsilon<1/3072}(\mathcal M-V_1)\,d\nu\ \ge\ -\frac{Z_*}{3072}\,E(t) . \tag{13}
\]
Indeed let \(g(\xi)\) be the density of \(\nu\) in \(\xi=1/p-1\) as in [PM, §4]. It is nonincreasing. With \(\xi_0=\ln(3072)/t\),
\[
 \iint_{\varepsilon<1/3072}\varepsilon\,d\nu=\int_{\xi_0}^\infty g(\xi)\,e^{-t\xi}\,d\xi=\frac1{3072}\int_0^\infty g(\xi+\xi_0)\,e^{-t\xi}\,d\xi\ \le\ \frac{E(t)}{3072} .
\]

## 6. Integrating with ordered fields

Let \(J_b\) be the length of the interval of \(b\) and put \(C_{ab}=J_b/(2d_{ab}^+)\), as in [ED, §8]. Fix \(t\) and a measurable set \(R\) of marks \(p\), and let \(W_{ah}=\int_Rw_a(p)\,\varsigma_h(e^{-t(1/p-1)})\,dp\). Integrate the first bound of (12) over \(q\) and the second over \(p\in R\). As \(\mathcal F_\lambda\) is linear in the eight numbers,
\[
 \begin{aligned}
 \iint_{p\in R}(\mathcal M-V_1)\,d\nu&\ \ge\ \sum_{a,h}\int_Rw_a(p)\,\varsigma_h(\varepsilon)\,\mathcal F_{\lambda_p}(S_{ah},k(p))\,dp,\\
 \iint_{p\in R}(\mathcal M-V_1)\,d\nu&\ \ge\ \sum_b\int_0^1\frac{2\,w_b(q)}{J_b}\,\mathcal F_{\lambda_q}(S'_b,\ell(q))\,dq,\\
 S_{ah,i}=\sum_bC_{ab}\,D_{abh,i},&\qquad\qquad S'_{b,j}=\sum_{a,h}W_{ah}\,C_{ab}\,D'_{abh,j}.
 \end{aligned} \tag{14}
\]
On the right sides there is only one field. In [ED] the integrals were bounded by minimizing each term separately. Now we use that the field is ordered.

**Three lists.** A term of the first sum has a function \(\mathcal F_{\lambda_p}(S_{ah},\cdot)\), the mass \(W_{ah}\) and, if \(W_{ah}>0\), the probability density \(w_a\varsigma_h/W_{ah}\) on \(R\). We put these terms in two lists. One has the lower ends \(a\) of the 55 intervals and the other the upper ends. In each list the intervals are in increasing order, and for each \(a\) the index \(h\) increases. The terms of the second sum form a third list, with mass 1 and density \(2w_b/J_b\). Its intervals are also in increasing order, and the lower end of each interval is before the upper one.

**Lemma 5.** For each list let \(\mu_1,\mu_2,\dots\) be the probability measures of its terms with positive mass. There are random variables \(P_1\le P_2\le\cdots\) on one probability space such that \(P_n\) has the distribution \(\mu_n\).

*Proof.* Let \(f\) and \(g\) be two densities such that \(f(x)g(y)\ge f(y)g(x)\) for \(x<y\). Integrate over \(x\le z<y\). For the distribution functions this gives \(F(z)(1-G(z))\ge(1-F(z))G(z)\), and so \(F(z)\ge G(z)\). Then the quantile functions of \(f\) and \(g\) are ordered. Therefore it is enough to check the condition for consecutive terms and to take \(P_n\) as the quantile function of \(\mu_n\) at one uniform variable.

If the two terms belong to different intervals, the first support is to the left of the second, and the condition holds. In the third list the two densities of one interval are a decreasing and an increasing linear function. In the first two lists the densities of two terms of one interval have a common nonnegative factor, which can be omitted. What remains are two functions \(\varsigma_h\) and \(\varsigma_{h'}\) with \(h<h'\) of the variable \(\varepsilon\), which is nondecreasing in \(p\). If \(h'\ge h+2\), the first support is to the left of the second. If \(h'=h+1\), the first function is nonincreasing and the second nondecreasing on \([h/48,(h+1)/48]\). To the left of this interval the second is zero, and to the right the first. \(\square\)

**States.** Divide \([0,1]\) into the 96 intervals \([j/96,(j+1)/96]\), \(0\le j\le95\), and choose one of them at their common ends by a fixed rule. The state of \(k\) at \(p\) is the index of the interval that contains \(k/(1+pk)\). Since the field is ordered, the states at \(P_1\le P_2\le\cdots\) are a nonincreasing sequence. If \(p\) is in an interval \([l,r]\) and the state is \(j\), then
\[
 \frac j{96-l\,j}\ \le\ k\ \le\ \frac{j+1}{96-r\,(j+1)}, \tag{15}
\]
because \(k=u/(1-pu)\) is increasing in \(p\) and in \(u=k/(1+pk)\). If \(r=1\) and \(j=95\), there is no upper bound. The same holds for \(\ell\).

For the \(n\)-th term of a list let \(\alpha_n(j)\) be a lower bound for its mass times the infimum of its function on the interval (15). Put \(\tau_0(j)=0\) and
\[
 \tau_n(j)=\alpha_n(j)+\min_{i\ge j}\tau_{n-1}(i)\qquad(0\le j\le95). \tag{16}
\]
If the list has \(n\) terms, \(\min_j\tau_n(j)\) is the minimum of \(\sum_n\alpha_n(j_n)\) over all nonincreasing sequences of states. Let \(\mathcal G_k\) be the sum of these minima for the first two lists, and \(\mathcal G_\ell\) the minimum for the third.

**Proposition 6.** For every ordered pair \(\iint_{p\in R}(\mathcal M-V_1)\,d\nu\ge\max\{\mathcal G_k,\mathcal G_\ell\}\).

*Proof.* By Lemma 5 the part of (14) that corresponds to one list is the expectation of a sum, over the terms of positive mass, of the mass times the function evaluated at the field at \(P_n\). For each outcome the states are nonincreasing, and each term is at least \(\alpha_n\) at its state. A term whose mass is zero contributes nothing to (14). For it \(\alpha_n(j)\le0\) for all \(j\), and it can take the state of the nearest preceding positive mass, or the first such state if none precedes it. If all masses vanish, take a constant state. So for each outcome the sum is at least \(\min_j\tau_n(j)\). \(\square\)

No positive parts are taken. If the weights are those of [TP], then \(\mathcal M-V_1\ge0\), and the integral over all marks is at least \(\max\{0,\mathcal G_k,\mathcal G_\ell\}\) for any choice of \(R\).

## 7. The finite calculations

For each row we compute numbers \(g_0\le g_\infty\) such that for every ordered pair
\[
 \iint(\mathcal M-V_1)\,d\nu\ \ge\ g_0\,E(t) \tag{17}
\]
for \(t=0\), for the 1360 nodes \(t=2^ij/40\) with \(-22\le i\le11\) and \(40\le j<80\), and for all \(t\ge4096\). For \(t\ge4096\) this must hold also with \(g_\infty\). There are two calculations. The first one keeps the weights of [TP] and gives both numbers for the 22 rows. The second one changes the weights in the five rows with \(100\beta=33,45,54,60,66\). They follow [ED, §9] with the changes that we describe now. The inputs are computed with fractions, and the rest with integers.

**The new weights.** They are in the file `ordered/coef.json`, with SHA-256 digest

`fff896873c6eb18349f1f67602aebfdb72bb1110857f1112e24f3a17066a9f12`

The file has one list for each of the five values of \(100\beta\), with one entry for each of the 55 intervals [PM, (18)] in increasing order. An entry has the seven integers \(\gamma_p,y_0,y_1,y_2,x_0,x_1,x_2\), in this order and in units of \(10^{-9}\). The entry `null` keeps the weights of [TP]. This is the entry of the first 19 intervals in all five rows, and of the last interval except for \(100\beta=60\). So the weights change only for \(p\ge(19/40)^3\). The program checks (2) for all intervals with fractions.

**Input.** The input is that of [ED, §9]. It has the Bernstein coefficients of \(G\), \(\varphi\), \(\psi\) and \(\psi'\) on the thirds, the constants \(m\), \(\gamma\) and \(M_p\), and the four numbers [PM, (20)] rounded up to multiples of \(1/64000^2\). The second calculation has \(N_p\) in place of \(\theta_p\). For the primitives the coefficients on the third that starts at \(i\lambda_p/3\) are \(\Gamma\), \(\Gamma+\lambda_px_i/6\) and \(\Gamma+\lambda_p(x_i+x_{i+1})/6\), with \(\Gamma=\Gamma_p(i\lambda_p/3)\), and the same with \(y\) for \(\Phi_p\). The values of \(G,\varphi,\psi,\psi',M_p,N_p\) are rounded down to multiples of \(10^{-9}\). The matrix \(B_{ij}\) is computed from [ED, (18)]. This formula contains only \(\psi\) and \(\psi'\), so it holds for the new weights.

**Errors of the controls.** We count in units of \(10^{-8}\).

- The errors of \(\hat\Pi\) and of the coefficients \(B_{ij}\) are less than 3, and those of the quadratic minima less than 4, as in [ED, §9]. In (3) the two coefficients in \(\varepsilon\) have errors of at most 4 units of \(10^{-9}\), including their truncation, because \(\bar p,\bar q\le1\) and the four rounded numbers are at most 2. So \(\hat\Pi_1\) and \(\hat\Pi_2\) also have errors less than 3.
- The maximum in \(\beta_*\) is computed from the rounded values of \(M_p\), with an error less than 2 units of \(10^{-9}\). So \((1-\beta_*)h/48\) has an error less than 2.
- In (7) the numbers \(\vartheta_-,\upsilon_-\) are rounded down and \(\vartheta_+,\upsilon_+\) up, to multiples of \(10^{-9}\). Their products with \(i/6\) are truncated again. So the arguments of \(T\) have errors less than \(2\cdot10^{-9}\). As \(\hat\Pi_1\) and \(\hat\Pi_2\) are at most 10 in absolute value and \(0\le\varrho'\le\varrho\le1\), this changes a mixture by less than 5.
- The number \(\varrho\) is rounded down, and \(\varrho'\) is computed from it by multiplying by \(\min\{\bar q_-,\lambda_p\}/\lambda_p\) and rounding down. The products \(\varrho\,i/6\) are rounded down again. These errors are less than 2. Each mixture is truncated, with an error less than 1.

So the error of each number in (8) is less than \(3+2+5+1=11\). In the minimum of the two values of \(T\) the program chooses by the sign of the computed difference \(\hat\Pi_1-\hat\Pi_2\). This is the exact minimum for the computed values, and taking minima does not increase a uniform error. The error of \(K_*^{\mathrm{TP}}\) and of \(K_*\) is less than 4. In the second calculation, for \(d_{ab}^->0\), the program adds 8 to the computed value of \(K_*^{\mathrm{TP}}-K_*\) before it takes the positive part, which gives an upper bound for \(Z_{abh}\). In the first calculation and when \(d_{ab}^-=0\) it uses zero. The last term in (11) is rounded up. From each computed difference \(K_{abh,i}-K_*^{\mathrm{TP}}\) or \(L_{abh,j}-K_*^{\mathrm{TP}}\) the program subtracts 24 and that term. The result is a lower bound for (11). It is multiplied by \(C_{ab}\) and rounded down. For \(h=0\) all controls are zero and nothing is computed. As in [ED, §9] the program checks that the computed \(K_*^{\mathrm{TP}}\) and \(K_*\) are at least \(-10^8+10\).

**The states.** In the coordinate \(3k/\lambda\) the ends of (15) are
\[
 \frac{3j}{\lambda\,(96-lj)},\qquad \frac{3\,(j+1)}{\lambda\,(96-r(j+1))} .
\]
They are rounded outwards to multiples of \(2^{-18}\). If the upper end is at least 3 or infinite, the eighth control is a candidate for the minimum. If the lower end is at least 3, it is the only one. Otherwise each third that meets the enlarged interval is considered. Let \(X,Y,Z\) be the three coefficients there. The candidates are the values of the quadratic polynomial at both ends of the part in the interval, rounded down. If \(X>Y\), \(Z>Y\) and \((X-Y)/(X+Z-2Y)\) is in this part in the local coordinate, there is also the candidate \(Y+(X-Y)(Z-Y)/(X+Z-2Y)\), rounded down. The least candidate is a lower bound for the infimum on (15). At the change of branch we allow the limit from the left as well as the exterior value whenever the interval crosses the change.

For the first two lists the sums \(S_{ah,i}\) in (14) are formed first, then the minima for the 96 states, and these are multiplied by \(W_{ah}\). For the third list the sums \(S'_{b,j}\) are formed with \(W_{ah}\), and then the minima are taken. Each \(W_{ah}\) is enclosed between multiples of \(2^{-31}\). A nonnegative factor is multiplied by the lower bound and a negative one by the upper bound. So for a mass whose true value is zero all \(\alpha_n(j)\) are at most zero, as Proposition 6 needs. The minima in (16) are exact in these units.

**The set \(R\) and the weights.** For \(t>0\) put \(n=3072\), \(z_i=\ln(n/i)\) and \(p_i=t/(t+z_i)\) for \(1\le i\le n\), and \(p_0=0\). So \(i/n\le\varepsilon\le(i+1)/n\) for \(p_i\le p\le p_{i+1}\). This is twice the number of divisions of [ED, §9].

1. *The value \(t=0\).* Here \(\varepsilon=1\) and \(R=[0,1]\). So \(W_{a,48}\) is half the length of the interval of \(a\), the other weights are zero, and \(E(0)=\zeta(2)<1.645\).
2. *The nodes \(2^{-22}\le t<4096\), first calculation.* As in [ED, §9] \(R\) is the union, for \(1\le i<n\), of the intervals from an upper bound for \(p_i\) to a lower bound for \(p_{i+1}\). Cut them at the ends of the 55 intervals. On each piece the integral of \(w_a\) is exact, and it is multiplied by the least and by the greatest value of \(\varsigma_h\) on \([i/n,(i+1)/n]\).
3. *The same nodes, second calculation.* Now \(\mathcal M-V_1\) may be negative, and \(R\) is exactly the set with \(\varepsilon\ge1/3072\). The lower bounds for \(W_{ah}\) use the inner intervals of case 2. The upper bounds use the outer ones, from a lower bound for \(p_i\) to an upper bound for \(p_{i+1}\). Each of them is cut at the ends of the 55 intervals and multiplied by the same bounds for \(\varsigma_h\). So both bounds refer to the same weights.
4. *All \(t\ge4096\) at once.* Multiply by \(t\) and use \(z=t(1/p-1)\) with \(0\le z\le\ln n<9\). Since \(\ln(3072)/4096<1/500\), we have \(499/500\le p\le1\), and the bounds of [ED, §9] apply. They are \(t\,dp=-p^2\,dz\), the ranges \([0,2/25]\) and \([23/25,1]\) for \(w_a\) at the two ends of \([39/40,1]\), and \(t\,E(t)\le1\). This gives \(g_\infty\).

For \(t>3\) only \(\mathcal G_k\) is used. The upper bound for \(E(t)\) at the nodes is that of [ED, §9] with the new \(n\), that is, the least of \(1.645\), \(1/t\) and the sum there.

In both calculations the program checks that the best bound used is nonnegative, divides it by the upper bound for \(E(t)\) and rounds down to a multiple of \(10^{-8}\). In the second calculation, for \(t>0\), it then subtracts \(Z_*/3072\), rounded up, by (13). The number \(g_0\) is the least of the 1362 results. The logarithms and the lengths are rounded as in [ED, §9].

**Integer sizes.** The programs use signed integers of 64 and 128 bits. The bounds of [ED, §9] hold with the new subdivision, and the programs check the ranges that they use. We add the following.

- The lengths are multiples of \(1/(64000\cdot2^{32})\), and \(3072\cdot64000\cdot2^{32}<2^{63}\). Their sums in the variable \(z\) have the factor \(9\cdot64\), and \(9\cdot64\cdot64000\cdot2^{32}<2^{63}\).
- In a mixture \(T\) the weight is in units of \(10^{-9}\) and the values are at most \(12\cdot10^8\) in absolute value, so the products fit in 64 bits. The numerator of \(\varrho\) is at most \(10^9\cdot48\cdot64000^2\,(6\cdot10^7)^2<2^{127}\).
- If \(d_{ab}^->0\), it is at least \(1/64000\). The computed minima are between \(-10^8\) and \(2\cdot10^8\). So the product in the last term of (11) is at most \((3\cdot10^8+8)\,64000^2\). It is formed with 128 bits. After the subtraction the program checks that the differences are less than \(8\cdot10^8\) in absolute value.
- The sum of the upper bounds for the weights is at most \(20\cdot2^{31}\), and less than \(2\cdot2^{31}\) for \(t\le3\), where the third list is used. For this list the products with \(C_{ab}\) are less than \(10^8\) in absolute value. So the eight controls are less than \(5\cdot10^{17}\), their differences and the sum of two differences fit in 64 bits, and the other products are formed with 128 bits.
- For the first two lists a control is at most \(110\,(8\cdot10^8+1)\) in absolute value before it is multiplied by a weight. Even \(110\,(8\cdot10^8+1)\cdot20\cdot2^{31}\cdot10^8<2^{127}\). The state numerators are formed in 128 bits and are at most \(3\cdot2^{18}\cdot96\cdot64000\cdot6\cdot10^7\).

To see the bound \(20\cdot2^{31}\) for the outer intervals of case 3, let \(1\le i<n\). Then \(z_i\ge1/3072\), and the two ends of its enclosure differ by at most two units of \(1/(40\cdot2^{42})\) and are larger than \(1/4000\). The derivative of \(t/(t+z)\) in \(z\) is at most \(1/(4z)\) in absolute value. So the enclosure of \(p_i\) is shorter than 4096 units of \(1/(64000\cdot2^{32})\), and the total overlap of the outer intervals is less than \(10^{-7}\). The sum of the two greatest values of \(\varsigma_h\) on one interval is at most \(65/64\). In the variable \(z\) the total length is less than 9, and the bounds for the two \(w_a\) add up to \(27/25\). Together with the final roundings, both totals are far below 20.

**The results.** The output of the first calculation is `ordered/gains.txt`, with SHA-256 digest

`0466574678cdb75b28e046c05cd98aaa8d0e2f336ba089f6b0f16047d3df4918`

It has one line for each of the 22 rows, in the format of [ED, §9]. The numbers after `tail`, `beta` and `gain` are \(10^8g_\infty\), \(100\beta\) and \(10^8g_0\). The number after `node` is the index of the case that gives \(g_0\). It is 0 for \(t=0\), 1 to 1360 for the nodes in increasing order and 1361 for \(t\ge4096\). The flag `k` is 1 if the computed bound for \(\mathcal G_k\) is at least that for \(\mathcal G_\ell\), or zero in its place when \(t>3\), and 0 otherwise. The output of the second calculation is `ordered/changes.txt`, with SHA-256 digest

`d152c067063ebbdaab116458199f2df85798ce3a6ca543bc7253d9e6c06a8d94`

Its five lines start with the word `price` and the number \(10^{14}\sigma\), where \(\sigma\) is \(\int_0^1M_p\,dp\) for the new weights rounded up to a multiple of \(10^{-14}\). The other fields are the same. For \(t>0\) these savings include the subtraction of \(Z_*/3072\).

## 8. The rows that keep the gates

Let \(X'=X-g_0\) and \(Y'=Y-g_\infty\). As before \(\lambda_*\) is the largest \(\lambda_p\) of the 55 intervals. It does not change with the weights.

**Proposition 7.** Let \(\sigma\ge\int_0^1M_p\,dp\) and
\[
 \delta=1-\max\Big\{Y',\ X'+\frac{X'-\beta_*}{6560}\Big\},\qquad \mu=\frac{12\,\lambda_*}{6+23\,\lambda_*} . \tag{18}
\]
If \(\beta_*<X'\) and \(0<\delta<m\), then the row \((m',0,\sigma',0)\) with
\[
 m'=\frac{m-\delta(1-\mu)}{1+\delta\mu},\qquad \sigma'=\frac\sigma{1+\delta\mu} \tag{19}
\]
satisfies (G+) of [SB, §10.1], in all corridors.

*Proof.* This is the proof of [ED, Proposition 9] with \(V_1\) in place of \(V_0\) and ordered pairs in place of admissible ones. Fix an ordered pair. By [ED, (12)] and (17), \(\mathcal N(t)\le X'E(t)\) at the 1682 nodes, including those with \(t\ge4096\), and \(\mathcal N(t)\le Y'E(t)\) for \(t\ge2^{20}\). By Lemma 2, \(V_1-\beta_*\varepsilon\) has the properties used in [MG, Lemma 1], where the interpolation in \(t\) is made with the same pair at both nodes. So \(\mathcal N(t)\le(1-\delta)E(t)\) for all \(t\ge0\), and \(\delta\) does not depend on the pair.

At almost every point of a corridor the fields are an ordered pair, also after exchanging the axes. By (5),
\[
 \Pi(k,\ell)\ \ge\ \varepsilon-V_1+m\,\varepsilon\,d\,\big(k\ell-\tilde k\tilde\ell\big),
\]
and \(\tilde k\le\min\{k,\lambda_*\}\), \(\tilde\ell\le\min\{\ell,\lambda_*\}\). This replaces [ED, (10)]. The rest of the proof of [ED, Proposition 9] uses only this, the cost \(\sigma\), which is covered by Lemma 1, and [RV, Lemma 4]. \(\square\)

## 9. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 99 rows in this order.

1. The 20 rows (19) of the first table below, in increasing order of \(\beta\).
2. The 79 rows of items 2 and 3 of [ED, §11], in the same order and with the same parameters. They are the 35 rows with a scaled past and the 44 rows with a quadratic function in the last two tables there, and they keep their positive fourth coordinate.

**What the rows need.** The rows of item 1 depend on the analytic part of [PM], [TP], [MG], [RV, §§3–4] and [ED, §§5–8 and 10], on the finite check of [TP, §3] and on the finite calculations of Section 7. The savings of [ED] are not used. The dependencies of the 79 rows are those stated in [ED, §11]. They are [ED, §§1–4], [B, §§1–6] with its subdivision trees, [RV, §5], the estimate (A) of [U, §§1–4] with the certificates of [S], the reductions of [SB, §10] and the bound \(\zeta(2)<329/200\).

**The quotient.** The 100 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 90328,\ 153639,\ 201012,\ 240144,\ 274914,\ 307090,\ 337475,\ 366183,\ 393773,\ 419410,\ 437687,\\
 477028,\ 496005,\ 519553,\ 533605,\ 570855,\ 586760,\ 593601,\ 635328,\ 668794,\ 734114,\ 734116,\\
 736157,\ 738329,\ 740424,\ 742510,\ 744476,\ 746320,\ 748128,\ 749925,\ 751669,\ 753327,\ 754897,\\
 756413,\ 757971,\ 760760,\ 763351,\ 765767,\ 768084,\ 770385,\ 772653,\ 774920,\ 777218,\ 779492,\\
 781737,\ 783961,\ 786213,\ 788479,\ 790748,\ 793033,\ 795300,\ 797560,\ 799832,\ 802090,\ 804314,\\
 806522,\ 807239,\ 808124,\ 808996,\ 809855,\ 810706,\ 811546,\ 812376,\ 813199,\ 814013,\ 814816,\\
 815604,\ 816368,\ 817109,\ 817832,\ 818544,\ 819254,\ 819966,\ 820672,\ 821357,\ 822008,\ 822625,\\
 823222,\ 823815,\ 824412,\ 824997,\ 825549,\ 826059,\ 826545,\ 827030,\ 827515,\ 827975,\ 828391,\\
 828782,\ 829172,\ 829542,\ 829866,\ 830168,\ 830465,\ 830647,\ 830778,\ 830908,\ 831203,\ 831500,\\
 831803 .
 \end{gathered} \tag{20}
\]
The first is \(d_0\). Compute the quotient [PM, (25)] by the recursion of [PM, §8], with the same enclosures and rounding. The final value of \(\rho\) is now \(0.831803\). The endpoint \(e_0\) is a fraction that the programs print. It satisfies \(0.98824<e_0<0.98825\), so \(e_0<1\) as the lemma requires. The lower bound for the quotient, multiplied by \(10^{16}\) and rounded down, is \(4011813339411000\). This proves (1).

**The data.** The file `ordered/data.json` has two fields. `KNOTS` has the values (20). `INDEX` has the 20 rows of item 1. There the 22 rows with the weights of [TP] are numbered from 0 to 21 and the five with new weights from 22 to 26, both in increasing order of \(\beta\). Its SHA-256 digest is

`ba6b3f1d2e85b051abb527a0ef8f8bd22eb0959b10dad382fef798f36e06f3e6`

The parameters of the 79 rows are in the file `entrance/data.json` of [ED].

**The rows of item 1.** Fifteen rows keep the weights of [TP], and five have the new ones. The rows with \(100\beta=57\) and \(63\) are not used. The columns \(\beta\), \(g_0\) and \(g_\infty\) are exact. The others are rounded, \(\delta\) down and \(m'\), \(\sigma'\) up. The evaluation uses the exact fractions, and the conditions of Proposition 7 are checked with them. For the weights of [TP], \(\sigma\), \(X\) and \(Y\) are in the table of [TP, §3], \(\beta_*\) is in the table of [MG, §3] and \(\lambda_*\) in the first table of [RV, §7]. The rows with new weights have the same \(X\), \(Y\) and \(\lambda_*\). The second table has their \(\sigma\), and their \(\beta_*\) rounded down.

| \(100\beta\) | Weights | \(10^8g_0\) | \(10^8g_\infty\) | \(\delta\) | \(m'\) | \(\sigma'\) |
|---:|:--:|---:|---:|---:|---:|---:|
| 3 | [TP] | 1929 | 3810 | 0.000544413469 | 0.969456720340 | 0.00014376598421 |
| 6 | [TP] | 5441 | 12312 | 0.000500417474 | 0.939503455684 | 0.00055195981826 |
| 9 | [TP] | 9410 | 12068 | 0.000469551131 | 0.909537584924 | 0.00125401035710 |
| 12 | [TP] | 18251 | 22325 | 0.000507076299 | 0.879505093432 | 0.00226221873868 |
| 15 | [TP] | 33243 | 37830 | 0.000618479372 | 0.849402434703 | 0.00359176015818 |
| 18 | [TP] | 52651 | 54777 | 0.000759466555 | 0.819274183679 | 0.00525803399700 |
| 21 | [TP] | 71715 | 71715 | 0.000894844243 | 0.789154588913 | 0.00727600542666 |
| 24 | [TP] | 93849 | 96723 | 0.001198687586 | 0.758881154834 | 0.00967094775694 |
| 27 | [TP] | 115039 | 139505 | 0.001373895787 | 0.728733630876 | 0.01243735790311 |
| 30 | [TP] | 137670 | 176166 | 0.001635784047 | 0.698511781291 | 0.01560142840450 |
| 33 | new | 27646 | 183615 | 0.000486325590 | 0.669562713388 | 0.01890670709376 |
| 36 | [TP] | 196437 | 241279 | 0.002129059590 | 0.638109228889 | 0.02320062818531 |
| 39 | [TP] | 230217 | 262960 | 0.002636154484 | 0.607687059121 | 0.02769742321394 |
| 42 | [TP] | 269222 | 291891 | 0.003024671624 | 0.577378840770 | 0.03263609205265 |
| 45 | new | 17210 | 256360 | 0.000510109859 | 0.549562999919 | 0.03742733794212 |
| 48 | [TP] | 349826 | 372499 | 0.003856646802 | 0.516741675697 | 0.04393945015736 |
| 51 | [TP] | 394799 | 437922 | 0.004359671578 | 0.486363941127 | 0.05032245961902 |
| 54 | new | 99892 | 394839 | 0.001607342314 | 0.458676274688 | 0.05628985678905 |
| 60 | new | 81611 | 184170 | 0.001542733102 | 0.398765450399 | 0.07119189596024 |
| 66 | new | 101363 | 306925 | 0.001783049139 | 0.338628381620 | 0.08786524702559 |

The next table is for the five rows with new weights. The last column is the index of the case that gives \(g_0\).

| \(100\beta\) | \(10^{14}\sigma\) | \(\beta_*\) | \(\lambda_*\) | Case |
|---:|---:|---:|---:|---:|
| 33 | 1890951296836 | 0.236952201 | 0.3675604 | 806 |
| 45 | 3743341271921 | 0.333022590 | 0.4077726 | 1019 |
| 54 | 5631934886506 | 0.416053485 | 0.4343382 | 813 |
| 60 | 7122838782145 | 0.469018043 | 0.4574364 | 829 |
| 66 | 8791990686328 | 0.518195424 | 0.5265539 | 935 |

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later, and the first one also Bash and a C++17 compiler with integers of 128 bits.

```sh
bash ordered/recompute.sh
python3 -I -B ordered/verify.py
python3 -I -B ordered/independent/check.py
```

The first command repeats both calculations of Section 7 and compares the results with `ordered/gains.txt` and `ordered/changes.txt`. The second computes the 99 rows and the quotient from these files. The third checks the savings against a second table and evaluates the quotient independently. To regenerate that table by point samples, follow `ordered/independent/README.md`. These programs do not repeat the finite check of [TP], for which one can run `thirds/quadrature.py`. They do not repeat the checks of the subdivision trees of [B] or of the certificates of [S] and [U], and they do not check the proofs of Sections 1 to 6 and 8. See `ordered/README.md` for the inputs and the earlier checks used.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the analytic part of [PM], [TP], [MG], [B], [RV] and [ED], on the computer-checked inequalities of [TP], [S], [U] and [B], and on the finite calculations of Section 7. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[ED] A. Perez-Valseca. [*Entrance densities and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/entrance/entrance.pdf), release 2.15.0.

[RV] A. Perez-Valseca. [*Reversed corridors and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/reversal/reversal.pdf), release 2.15.0.

[MG] A. Perez-Valseca. [*Quadrature margins and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/margins/margins.pdf), release 2.15.0.

[TP] A. Perez-Valseca. [*Three-piece weights and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/thirds/thirds.pdf), release 2.15.0.

[PM] A. Perez-Valseca. [*Paired marks and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/paired/paired.pdf), release 2.15.0.

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/sharper-bounds/sharper-bounds.pdf), release 2.15.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/supplement/supplement.pdf), release 2.15.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/updates/updates.pdf), release 2.15.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.15.0/boundary/boundary.pdf), release 2.15.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
