# Paired marks and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [Q] in release 2.10.0 gives \(c\ge0.3986897018363723\). We prove
\[
  c\ \ge\ 0.4001976159357835\ >\ \frac25 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.40019<c<0.44320\). The proof of (1) does not use the upper bound. The deduction of (1) from the rows uses intermediate steps of the unrefereed manuscript [H] through [SB, §§2–3 and Lemma 7]. All decimals in inequalities are exact.

**What changes.** The proof in [Q] starts with 13 rows of the growth inequality (G+) that do not open the gates of a corridor. They come from a weighted identity that multiplies each field of the past at a mark \(p\) by a function of the field of the future at the same mark. Here the future at \(p\) is paired with the past at two marks, \(p\) and \(p^*=p/(2-p)\). The past is a mixture of exponentials, and the change from \(p\) to \(p^*\) squares each of them. So the new identity adds a quadratic term in the exponential, and we can choose its coefficients. This gives 22 rows, which replace the 13 rows of [Q] and also the first two of the 29 rows of [B] that open the gates.

The new rows hold for every corridor. Their proof uses only the analytic part of [SB, §§6–7]. It does not use the finite check of [Q], the tables of profiles or the earlier finite checks for weighted integrals of the marks. The other 27 of those 29 rows are kept, with all their dependencies.

Section 1 states the general result on rows, and Section 2 proves it. Section 3 reduces the minimum over the two fields of the future to four quadratic functions and two explicit values. Section 4 passes from finitely many values of \(t\) to all of them. Section 5 gives the constants of the 22 rows. Sections 6 and 7 describe the finite check, and Section 8 evaluates (1).

## 1. Two marks of the past for each mark of the future

We use the notation of [SB, §§6–7] and call the parameters \(p,q\in(0,1)\) marks. Integrals over \(p\) and \(q\) are over \((0,1)\). Let \(P\) be a corridor in a box with sides \(A,B>0\). Regularity is not assumed. Put \(T=A+B\), \(F=\ln C(P)\) and \(I=D_{\mathrm{tot}}(P)-F\). An integral sign without limits stands for the integral over \(\mathcal R\) and over \(p,q\). Write \(k=k(p)\), \(\ell=\ell(q)\) and
\[
 \begin{gathered}
 \bar p=1-p,\qquad \bar q=1-q,\qquad d=p+q-pq=1-\bar p\,\bar q,\\
 \Lambda_p=\bar p+d\ell,\qquad \Lambda_q=\bar q+dk,\\
 e_p=1-f(p),\qquad r_q=1-h(q),\qquad \Delta=1-e_p-r_q .
 \end{gathered}
\]
In [SB, (23)] we have \(b_p=\Lambda_p/d\) and \(b_q=\Lambda_q/d\). By [SB, (20) and Lemmas 4 and 5], \(k,\ell\ge0\), the numbers \(e_p,r_q,\Delta\) are in \([0,1]\), and
\[
 \eta:=d\,\mathcal D=1-\bar pk-\bar q\ell-d\,k\ell\in[0,1]. \tag{2}
\]
Hence \(\Lambda_pk=\bar pk+d\,k\ell\le1\) and \(\Lambda_q\ell\le1\). Also \(F=\int\mathcal D\) and \(I=\int\mathcal D\Delta\) by [SB, (21) and (24)], so \(F-I=\int\mathcal D\,(e_p+r_q)\).

**The second mark.** For a mark \(p\) put \(p^*=p/(2-p)\). Then
\[
 \frac1{p^*}-1=2\Big(\frac1p-1\Big).
\]
The map \(p\mapsto p^*\) is a bijection of \((0,1)\) with derivative \(2/(2-p)^2\) between \(1/2\) and 2. Write \(\Delta(p^*,q)=1-e_{p^*}-r_q\), and \(\Delta(p,q^*)\) similarly. Let
\[
 \kappa_p=\frac p{p+2\bar p\,q},\qquad \omega_p=\bar p\,\kappa_p,\qquad
 \kappa_q=\frac q{q+2\bar q\,p},\qquad \omega_q=\bar q\,\kappa_q .
\]
These four numbers depend on both marks, and the subscript only gives the orientation. We have \(0<\kappa_p\le1\) and \(0<\omega_p\le\bar p\le\Lambda_p\).

**Lemma 1.** For each \(p\) let \(\varphi_p\) and \(\psi_p\) be continuously differentiable functions on \([0,\infty)\) that vanish at 0. Suppose that \(\varphi_p(k)\) and \(\psi_p(k)\) are measurable in \((p,k)\) and that \(|\varphi_p'|,|\psi_p'|\le M\) with \(M\) independent of \(p\). Then
\[
 \int\mathcal D\,e_p\,\varphi_p'(k)=\int\Delta\,\Lambda_p\,\varphi_p(k)\,\frac1d , \tag{3}
\]
\[
 \int\mathcal D\,(e_p-e_{p^*})\,\psi_p'(k)=\int\big[\Delta\,\Lambda_p-\Delta(p^*,q)\,(\Lambda_p+\omega_p)\big]\,\psi_p(k)\,\frac1d . \tag{4}
\]
In (4), \(k=k(p)\). The same identities hold with the axes exchanged.

*Proof.* On almost every vertical section and for almost every \(p\), the functions \(k(p)\) and \(f(p)\) are absolutely continuous by [SB, §§6.2 and 7.1]. The map \(p\mapsto p^*\) and its inverse send null sets to null sets, so for almost every \(p\) the same holds for \(f(p^*)\). By [SB, (20) and (23)], almost everywhere
\[
 \partial_yk(p)=-\int\mathcal D\,dq,\qquad
 \partial_ye_p=\int\frac{\Lambda_p\,\Delta}d\,dq,\qquad
 \partial_ye_{p^*}=\int\Delta(p^*,q)\Big[\frac{1-p^*}{d(p^*,q)}+\ell\Big]dq ,
\]
where \(d(p^*,q)=p^*+q-p^*q\). Since \(1-p^*=2\bar p/(1+\bar p)\) and \(d(p^*,q)=(p+2\bar pq)/(1+\bar p)\),
\[
 d\,\Big[\frac{1-p^*}{d(p^*,q)}+\ell\Big]=\frac{2\bar p\,d}{p+2\bar pq}+d\ell=\Lambda_p+\omega_p . \tag{5}
\]
The last step uses \(2d-(p+2\bar pq)=p\), because \(d=p+\bar pq\).

At the lower end of the section \(e_p=e_{p^*}=0\), since \(f=1\) there, and at the upper end \(k(p)=0\). So the integrals of \(\partial_y[e_p\varphi_p(k)]\) and \(\partial_y[(e_p-e_{p^*})\psi_p(k)]\) over the section are zero. Expand these derivatives and integrate over \(x\) and \(p\). The terms with \(\mathcal D\) are at most \(M/d\) in absolute value. The others are at most \(2M\Lambda_pk/d\le2M/d\), since \(\omega_p\le\Lambda_p\). As \(1/d\) is integrable over the marks and the box is bounded, Fubini's theorem applies and gives (3) and (4). \(\square\)

**The constants.** Fix \(0<\beta<1\) and put \(m=1-\beta\). Divide \((0,1)\) into finitely many intervals. On each interval choose constants \(\alpha_p,\lambda_p,\gamma_p,\theta_p\) such that for all \(p\) in the closed interval
\[
 \begin{gathered}
 0<\alpha_p\le1,\qquad \lambda_p>0,\qquad \lambda_p(2-p)\le1,\qquad \alpha_p\lambda_p\le2\beta,\\
 0\le\gamma_p\le m,\qquad 0\le\theta_p\le1 .
 \end{gathered} \tag{6}
\]
The same constants are used for \(q\). At a common end of two intervals each interval keeps its own constants. For \(k\ge0\) define
\[
 \begin{gathered}
 G_p(k)=\max\Big\{0,\ \alpha_p\Big(1-\frac k{\lambda_p}\Big)\Big\},\qquad \Gamma_p(k)=\int_0^kG_p(v)\,dv,\\
 \varphi_p(k)=mk+\Gamma_p(k),\qquad \psi_p(k)=\gamma_pk+\theta_p\Gamma_p(k).
 \end{gathered} \tag{7}
\]
So \(\varphi_p\) and \(\psi_p\) are quadratic on \([0,\lambda_p]\), affine beyond \(\lambda_p\), and continuously differentiable. The function \(\Gamma_p\) is concave and nondecreasing, with \(\Gamma_p=\alpha_p\lambda_p/2\) beyond \(\lambda_p\). By (6), \(0\le\psi_p\le\varphi_p\). For \(0\le\varepsilon\le1\) and \(k,\ell\ge0\) put
\[
 \begin{aligned}
 \chi&=G_q(\ell)+\varepsilon\big(G_p(k)-\beta\big)+\varepsilon(1-\varepsilon)\,\psi_p'(k),\\
 \Pi&=\eta\,\chi+\varepsilon\,\big[\Lambda_p\big(\varphi_p(k)+(1-\varepsilon)\psi_p(k)\big)+\Lambda_q\varphi_q(\ell)-\varepsilon\,\omega_p\psi_p(k)-\omega_q\psi_q(\ell)\big],
 \end{aligned} \tag{8}
\]
where \(\eta\) is the function of \(p,q,k,\ell\) in (2).

**Proposition 2.** Suppose that (6) holds and that for every \(t\ge0\) and all measurable functions \(k(p),\ell(q)\ge0\) with \(\eta\ge0\)
\[
 \iint\Pi\,\frac{dp\,dq}d\ \ge\ 0\qquad\text{with }\ \varepsilon=e^{-t(1/p-1)}. \tag{9}
\]
Then in every corridor \(I\le mF+\sigma T\) for every
\[
 \sigma\ \ge\ \sigma_*:=\frac12\int_0^1\alpha_p\lambda_p\,dp . \tag{10}
\]
That is, the row \((m,0,\sigma,0)\) satisfies (G+) of [SB, §10.1].

## 2. Proof of Proposition 2

If one side of the box is zero, then \(C(P)=1\) under every dilation and \(I=F=0\), so the inequality holds. Let \(A,B>0\).

**The cost.** On almost every vertical section \(-\partial_yk(p)=\int\mathcal D\,dq\), and \(k(p)=0\) at the upper end. So the integral of \(\mathcal D\,G_p(k)\) over \(q\) and the section is \(\Gamma_p(k)\) with \(k=k(p)\) at the lower end. This is at most \(\alpha_p\lambda_p/2\). Integrate over \(p\) and \(x\in(0,A)\), and do the same for the horizontal sections. This gives
\[
 \int\mathcal D\,\big[G_p(k)+G_q(\ell)\big]\ \le\ (A+B)\,\sigma_*\ \le\ \sigma T .
\]
Since \(F-I=\int\mathcal D(e_p+r_q)\) and \(F=\int\mathcal D\), the inequality \(I\le mF+\sigma T\) follows from
\[
 \int\mathcal D\,\big[e_p+r_q-\beta+G_p(k)+G_q(\ell)\big]\ \ge\ 0 . \tag{11}
\]

**The identity.** The derivatives \(\varphi_p'=m+G_p\) and \(\psi_p'=\gamma_p+\theta_pG_p\) are bounded, so Lemma 1 applies on both axes. Subtract from (11) the left sides of the four identities and add the right sides. The left side of (11) equals the integral of \(1/d\) times
\[
 \begin{aligned}
 &\eta\,\big[e_p(1-\varphi_p')+r_q(1-\varphi_q')-(e_p-e_{p^*})\psi_p'-(r_q-r_{q^*})\psi_q'-\beta+G_p+G_q\big]\\
 &\quad+\Delta\,\big[\Lambda_p(\varphi_p+\psi_p)+\Lambda_q(\varphi_q+\psi_q)\big]\\
 &\quad-\Delta(p^*,q)(\Lambda_p+\omega_p)\psi_p-\Delta(p,q^*)(\Lambda_q+\omega_q)\psi_q ,
 \end{aligned} \tag{12}
\]
with the functions of \(p\) at \(k\) and those of \(q\) at \(\ell\). For fixed \(p,q,k,\ell\) this is an affine function of \((e_p,e_{p^*},r_q,r_{q^*})\).

**The mixture.** Almost every point of \(\mathcal R\) is interior to a rectangle of [SB, §6]. Fix such a point. In [SB, (22)] put \(t=|S|\). Ties have probability zero by [SB, §7.1]. So there are measures \(\nu_-\) and \(\nu_+\) on \([0,\infty)\), which do not depend on \(p,q\), with
\[
 e_p=1-P_0-\int e^{-t(1/p-1)}\,d\nu_-(t),\qquad
 r_q=P_0-\int e^{-t(1/q-1)}\,d\nu_+(t).
\]
Their masses are at most \(1-P_0\) and \(P_0\), respectively, by the proof of [SB, Lemma 5]. Complete them to masses \(1-P_0\) and \(P_0\) with a mass at \(t=\infty\), where both exponentials are taken to be zero. Then the pair of functions \((e,r)\) of a mark is an average with total weight one of the pairs
\[
 \big(1-e^{-t(1/p-1)},\,0\big)\qquad\text{and}\qquad\big(0,\,1-e^{-t(1/q-1)}\big),\qquad 0\le t\le\infty .
\]
The weights do not depend on the marks, so the same average gives the values at \(p^*\) and \(q^*\). The functions \(k(p),\ell(q)\) at the point are the same for all pairs. Hence (12) is the average of its values at these pairs. By (2), the bounds for \(\Lambda_pk\) and \(\Lambda_q\ell\), and (6), all these values are bounded by a constant. So Fubini's theorem applies after dividing by \(d\).

For the first pair put \(\varepsilon=e^{-t(1/p-1)}\). Then \(e_p=1-\varepsilon\), \(e_{p^*}=1-\varepsilon^2\) and \(r_q=r_{q^*}=0\), so
\[
 \Delta=\varepsilon,\qquad \Delta(p^*,q)=\varepsilon^2,\qquad \Delta(p,q^*)=\varepsilon .
\]
Since \(1-\varphi_p'=\beta-G_p\) and \(e_p-e_{p^*}=-\varepsilon(1-\varepsilon)\), the bracket multiplied by \(\eta\) in (12) is
\[
 (1-\varepsilon)(\beta-G_p)+\varepsilon(1-\varepsilon)\psi_p'-\beta+G_p+G_q=\chi .
\]
The coefficient of \(\psi_p\) is \(\varepsilon\Lambda_p-\varepsilon^2(\Lambda_p+\omega_p)\), and that of \(\psi_q\) is \(-\varepsilon\omega_q\). Thus (12) is \(\Pi\), and its integral over the marks is nonnegative by (9) if \(t<\infty\). If \(t=\infty\), then \(\varepsilon=0\) and \(\Pi=\eta\,G_q\ge0\). For the second pair exchange the axes, \(p\) with \(q\) and \(k\) with \(\ell\). The constants are the same functions of both marks, so (9) applies again. Integration over \(\mathcal R\) gives (11). \(\square\)

## 3. Four quadratic functions and two values

We now remove \(k\) and \(\ell\) from (9). Fix \(p,q\in(0,1)\) and \(0<\varepsilon\le1\), and consider \(\Pi\) as a function of \(k,\ell\) in the region
\[
 \mathcal K=\{k\ge0,\ \ell\ge0,\ \eta\ge0\}.
\]
This region is compact because \(\bar p,\bar q>0\). Expanding the product shows that
\[
 \eta\ge0\qquad\text{is equivalent to}\qquad \frac k{1+pk}+\frac\ell{1+q\ell}\le1 . \tag{13}
\]
For \(0\le k\le\lambda_p\), (6) gives \(k(2-p)\le1\), and so \(k/(1+pk)\le1/2\). The same holds for \(\ell\le\lambda_q\). So \(\mathcal K\) contains the rectangle \(\mathcal Q=[0,\lambda_p]\times[0,\lambda_q]\). Put
\[
 \begin{aligned}
 \Pi_1&=\varepsilon\Big[m+\gamma_p(1-\varepsilon-\varepsilon\kappa_p)+\frac{\alpha_p\lambda_p}2\Big(\bar p+\theta_p\big((1-\varepsilon)\bar p-\varepsilon\,\omega_p\big)\Big)\Big],\\
 \Pi_2&=\varepsilon\Big[m-\gamma_q\kappa_q+\frac{\alpha_q\lambda_q}2\big(\bar q-\theta_q\,\omega_q\big)\Big].
 \end{aligned} \tag{14}
\]

**Lemma 3.** On \(\mathcal K\)
\[
 \Pi\ \ge\ \min\Big\{\Pi_1,\ \Pi_2,\ \min_{\partial\mathcal Q}\Pi\Big\}.
\]

*Proof.* **The curve \(\eta=0\).** Put \(\tau=1-\varepsilon-\varepsilon\kappa_p\ge-1\). Since \(\omega_p=\bar p\kappa_p\le\Lambda_p\kappa_p\), the terms of (8) with \(\varphi_p\) and \(\psi_p\) are at least
\[
 \varepsilon\Lambda_p\big[\varphi_p(k)+\tau\,\psi_p(k)\big]=\varepsilon\Lambda_p\big[(m+\gamma_p\tau)k+(1+\theta_p\tau)\,\Gamma_p(k)\big].
\]
On \(\mathcal K\) we have \(k\le1/\bar p\). By (6), \(\lambda_p\le1\le1/\bar p\), so \(\Gamma_p(1/\bar p)=\alpha_p\lambda_p/2\). As \(\Gamma_p\) is concave and \(\Gamma_p(0)=0\), this gives \(\Gamma_p(k)\ge\bar pk\,\alpha_p\lambda_p/2\). Also \(1+\theta_p\tau\ge0\) and \(\bar p\,\tau=(1-\varepsilon)\bar p-\varepsilon\omega_p\). So the expression is at least \(\Lambda_pk\,\Pi_1\). In the same way
\[
 \varepsilon\big[\Lambda_q\varphi_q(\ell)-\omega_q\psi_q(\ell)\big]\ \ge\ \varepsilon\Lambda_q\big[\varphi_q(\ell)-\kappa_q\psi_q(\ell)\big]\ \ge\ \Lambda_q\ell\,\Pi_2 .
\]
Both \(\Pi_1\) and \(\Pi_2\) are nonnegative, because \(\gamma_p,\gamma_q\le m\). By (2), \(\Lambda_pk+\Lambda_q\ell=1-\eta+d\,k\ell\). On \(\eta=0\) this is at least 1, and \(\Pi\ge\min(\Pi_1,\Pi_2)\).

**Outside the rectangle.** For \(k\ge\lambda_p\) and fixed \(\ell\) we have \(G_p(k)=0\). Then \(\chi\) and \(\Lambda_p\) do not depend on \(k\), and \(\varphi_p\), \(\psi_p\), \(\eta\) and \(\Lambda_q\) are affine in \(k\). So \(\Pi\) is affine in \(k\). Hence its value at a point of \(\mathcal K\) with \(k>\lambda_p\) is at least the smaller of its values at \(k=\lambda_p\) and at the point with \(\eta=0\) on the same horizontal line. The point with \(k=\lambda_p\) is in \(\mathcal K\), since \(\eta\) is nonincreasing in \(k\). Now fix \(k\le\lambda_p\) and argue in the same way in \(\ell\). This leaves \(\mathcal Q\) and the curve \(\eta=0\).

**Inside the rectangle.** We show that \(\Pi\) has no local minimum in the interior of \(\mathcal Q\). Put \(s_p=\alpha_p/\lambda_p\), \(s_q=\alpha_q/\lambda_q\) and \(\mu=1+(1-\varepsilon)\theta_p\), so that \(\partial_k\chi=-\varepsilon\mu s_p\) and \(\partial_\ell\chi=-s_q\) there. From (2) and (8),
\[
 \begin{aligned}
 \Pi_k&=\Lambda_p\big[\varepsilon\varphi_p'+\varepsilon(1-\varepsilon)\psi_p'-\chi\big]-\varepsilon\mu\,\eta\,s_p+\varepsilon\,d\,\varphi_q-\varepsilon^2\omega_p\psi_p',\\
 \Pi_{kk}&=\varepsilon s_p\big[\mu\Lambda_p+\varepsilon\,\omega_p\theta_p\big]\ \le\ \varepsilon(1+\theta_p)\,s_p\Lambda_p,\\
 \Pi_{\ell\ell}&=s_q\big[(2-\varepsilon)\Lambda_q+\varepsilon\,\omega_q\theta_q\big]\ \le\ 2\,s_q\Lambda_q,\\
 \Pi_{k\ell}&=\varepsilon\mu\,s_p\Lambda_q+s_q\Lambda_p+d\big[\varepsilon\varphi_p'+\varepsilon(1-\varepsilon)\psi_p'+\varepsilon\varphi_q'-\chi\big].
 \end{aligned}
\]

*The case \(\varepsilon\ge1/2\).* The last bracket is \(\varepsilon(1+m)-(1-\varepsilon)G_q(\ell)\). It is positive, since \(G_q\le\alpha_q\le1\). By the inequality between the arithmetic and geometric means,
\[
 \Pi_{k\ell}^2\ >\ 4\,\varepsilon\mu\,s_ps_q\Lambda_p\Lambda_q\ \ge\ 2\,\varepsilon(1+\theta_p)\,s_ps_q\Lambda_p\Lambda_q\ \ge\ \Pi_{kk}\Pi_{\ell\ell}.
\]
Here \(2\mu-(1+\theta_p)=1+\theta_p(1-2\varepsilon)\ge0\).

*The case \(\varepsilon<1/2\).* Suppose that \(\Pi_k=0\). Then
\[
 \varepsilon\varphi_p'+\varepsilon(1-\varepsilon)\psi_p'-\chi=\frac{\varepsilon\mu\,\eta\,s_p-\varepsilon\,d\,\varphi_q+\varepsilon^2\omega_p\psi_p'}{\Lambda_p}\ \ge\ -\frac{\varepsilon\,d\,\varphi_q}{\Lambda_p}.
\]
By (7), \(\varphi_q(\ell)=\ell\varphi_q'(\ell)+s_q\ell^2/2\). With \(\varphi_q'\ge0\) and \(d\ell\le\Lambda_p\),
\[
 \varphi_q'-\frac{d\,\varphi_q}{\Lambda_p}
  =\varphi_q'\Big(1-\frac{d\ell}{\Lambda_p}\Big)-\frac{d\ell}{\Lambda_p}\cdot\frac{s_q\ell}2\ \ge\ -\frac{s_q\ell}2 .
\]
Using \(d\ell\le\Lambda_p\) once more we get
\[
 \Pi_{k\ell}\ \ge\ \varepsilon\mu\,s_p\Lambda_q+\Big(1-\frac\varepsilon2\Big)s_q\Lambda_p>0 .
\]
Since \(\theta_p/(1+\theta_p)\le1/2\), we have \(\mu\ge(1-\varepsilon/2)(1+\theta_p)\). Therefore
\[
 \Pi_{k\ell}^2\ \ge\ 4\varepsilon\mu\Big(1-\frac\varepsilon2\Big)s_ps_q\Lambda_p\Lambda_q\ \ge\ 2\Big(1-\frac\varepsilon2\Big)^2\Pi_{kk}\Pi_{\ell\ell}\ >\ \Pi_{kk}\Pi_{\ell\ell},
\]
because \(2(3/4)^2>1\) and \(\Pi_{kk},\Pi_{\ell\ell}>0\).

So the Hessian has negative determinant at every critical point, and none is a local minimum. The minimum of \(\Pi\) on \(\mathcal Q\) is on \(\partial\mathcal Q\). \(\square\)

**The function \(V\).** For \(p,q\in(0,1)\) and \(0\le\varepsilon\le1\) define
\[
 V(p,q,\varepsilon)=\varepsilon-\min\Big\{\Pi_1,\ \Pi_2,\ \min_{\partial\mathcal Q}\Pi\Big\}. \tag{15}
\]

**Lemma 4.** For fixed \(p,q\), \(V\) is convex and nondecreasing in \(\varepsilon\). It vanishes at \(\varepsilon=0\), and \(0\le V\le2\varepsilon\).

*Proof.* For fixed \((k,\ell)\in\partial\mathcal Q\), \(\Pi\) is a quadratic polynomial in \(\varepsilon\). By (8) the coefficient of \(\varepsilon^2\) is \(-\eta\,\psi_p'-(\Lambda_p+\omega_p)\psi_p\le0\). In \(\Pi_1\) this coefficient is \(-\gamma_p(1+\kappa_p)-\alpha_p\lambda_p\theta_p(\bar p+\omega_p)/2\le0\), and \(\Pi_2\) is linear. So \(V\) is a maximum of convex functions. By (6), \(\Pi_2\le\varepsilon(m+\beta)=\varepsilon\), which gives \(V\ge0\). At \(\varepsilon=0\) we have \(\Pi=\eta\,G_q\ge0\) and \(\Pi_1=\Pi_2=0\), so \(V=0\). A nonnegative convex function of \(\varepsilon\) that vanishes at 0 is nondecreasing. Finally \(\eta\le1\), \(\chi\ge-\varepsilon\beta\), \(\omega_p\psi_p\le\Lambda_p\varphi_p\) and \(\omega_q\psi_q\le\Lambda_q\varphi_q\) give \(\Pi\ge-\varepsilon\beta\). Since \(\Pi_1,\Pi_2\ge0\), we get \(V\le(1+\beta)\varepsilon\le2\varepsilon\). \(\square\)

**The inequality in one variable.** We use the variable \(\xi=1/p-1\in(0,\infty)\) and the measure
\[
 d\nu=\frac{dp\,dq}d=\frac{d\xi\,dq}{(1+\xi)(1+q\xi)} .
\]
For \(t\ge0\) and \(\varepsilon=e^{-t\xi}\) put
\[
 N(t)=\iint V(p,q,\varepsilon)\,d\nu,\qquad E(t)=\iint\varepsilon\,d\nu .
\]
By Lemma 3, \(\Pi\ge\varepsilon-V\) for all admissible \(k,\ell\). So (9) follows from
\[
 N(t)\ \le\ E(t)\qquad(t\ge0). \tag{16}
\]

## 4. From the nodes to all \(t\)

The finite check of Section 7 shows that
\[
 N(t)\ \le\ \frac{999825}{1000000}\,E(t) \tag{17}
\]
at 1682 values of \(t\). They are \(0\) and the points that divide each interval \([2^j,2^{j+1}]\), \(-22\le j\le19\), into 40 equal parts. It also proves (16) for \(t\ge2^{20}\). We show that (17) implies (16) for \(0\le t\le2^{20}\).

By Lemma 4, \(V\) is convex and nondecreasing in \(\varepsilon\), and \(\varepsilon=e^{-t\xi}\) is convex and nonincreasing in \(t\). So \(N\) is convex and nonincreasing in \(t\). It is finite, since \(V\le2\) and \(\nu\) has finite mass.

**Small values.** Let \(0\le t\le u=2^{-22}\). We have \(\int dq/d=-\ln p/(1-p)\ge1\), so \(E(0)\ge1\). In \(E(0)-E(t)\) bound \(1-\varepsilon\) by 1 for \(p\le u\) and by \(u(1-p)/p\) for \(p\ge u\). This gives
\[
 E(0)-E(t)\ \le\ \frac{u(1-\ln u)}{1-u}+\frac u2(\ln u)^2\ <\ \frac1{28000}\ <\ \frac{175}{1000000}\,E(0).
\]
The second inequality uses \(-\ln u=22\ln2<77/5\), which holds because the first four terms of the series of \(e^{7/10}\) already exceed 2. By (17) at 0,
\[
 N(t)\le N(0)\le\Big(1-\frac{175}{1000000}\Big)E(0)\le E(t).
\]

**Between two nodes.** Let \(t_0<t_1\) be consecutive positive nodes. Then \(t_1-t_0\le t_0/40\). On \([t_0,t_1]\) the convex function \(N\) is at most its linear interpolation, and by (17) this is at most \(0.999825\) times the linear interpolation \(\overline E\) of \(E\). The error of linear interpolation gives
\[
 0\le\overline E(t)-E(t)\le\frac{(t_1-t_0)^2}8\,E''(t_0),
\]
because \(E''\) is nonincreasing. Let \(g(\xi)\) be the density of \(\nu\) integrated over \(q\). It is nonincreasing, and \(E(t)=\int g(\xi)e^{-t\xi}\,d\xi\). If \(\xi\) is exponential with rate \(t_0\), the covariance of \(g(\xi)\) and \(\xi^2\) is nonpositive. To see this take two independent copies \(\xi,\xi'\) and note that \((g(\xi)-g(\xi'))(\xi^2-\xi'^2)\le0\). The mean of \(\xi^2\) is \(2/t_0^2\). Therefore \(E''(t_0)\le2E(t_0)/t_0^2\). Also \(tE(t)=\int_0^\infty g(s/t)\,e^{-s}\,ds\) is nondecreasing in \(t\), so \(E(t_0)\le\frac{41}{40}E(t)\). Together these bounds give
\[
 N(t)\le0.999825\Big(1+\frac{41}{4\cdot40^3}\Big)E(t)<E(t)\qquad(t_0\le t\le t_1).
\]

## 5. The constants of the 22 rows

All rows use the same partition into 55 intervals. Its ends in the mark are
\[
 \Big(\frac i{40}\Big)^3\quad(0\le i\le19)\qquad\text{and}\qquad \frac i{40}\quad(5\le i\le40). \tag{18}
\]
The rows have \(\beta=0.03,\,0.06,\,\dots,\,0.66\). The file `paired/rows.json` has one list for each of them, with \(100\beta\) and four groups of six integers \(b_{i0},\dots,b_{i5}\), \(i=1,2,3,4\). Its SHA-256 digest is

`eede741b7550b6a3e18aaab114d874207f5b43c9f8a326cc477621212cd3a27a`

The integers are the Bernstein coefficients of four polynomials in units of \(10^{-7}\),
\[
 b_i(z)=10^{-7}\sum_{j=0}^5b_{ij}\binom5j z^j(1-z)^{5-j} .
\]
Let \(z\) be the midpoint of an interval. Only for the last interval \([39/40,1]\) and \(100\beta\ge54\) take \(z=1\) instead. The constants on the interval are
\[
 \alpha_p=\mathrm{rd}\big(b_1(z)\big),\qquad
 \lambda_p=\mathrm{rd}\Big(\frac{b_2(z)}{2-z}\Big),\qquad
 \gamma_p=\mathrm{rd}\big(b_3(z)\big),\qquad
 \theta_p=\mathrm{rd}\big(b_4(z)\big), \tag{19}
\]
where \(\mathrm{rd}\) rounds to the nearest multiple of \(10^{-7}\), and ties go to the even multiple. These constants satisfy (6). The condition \(\lambda_p(2-p)\le1\) needs to be checked only at the smaller end of the interval. The integral \(\sigma_*\) in (10) is then a finite sum of fractions. Let \(\sigma\) be \(\sigma_*\) rounded up to a multiple of \(10^{-14}\).

**Proposition 5.** For each of the 22 values of \(\beta\) the row \((1-\beta,0,\sigma,0)\) with this \(\sigma\) satisfies (G+), in all corridors.

By Proposition 2 and Sections 3 and 4, it is enough to check (17) at the 1682 nodes and (16) for \(t\ge2^{20}\). The next table gives \(\sigma\) and the results of the check in Section 7.

| \(100\beta\) | \(10^{14}\sigma\) | Largest quotient at a node | \(t\) | Quotient for \(t\ge2^{20}\) |
|---:|---:|---:|---:|---:|
| 3 | 15191603923 | 0.999036824 | 0 | 0.948842562 |
| 6 | 56344638518 | 0.999131935 | 0 | 0.992813710 |
| 9 | 127861065978 | 0.999244792 | 0 | 0.989097499 |
| 12 | 231079581527 | 0.999326603 | 0 | 0.998407489 |
| 15 | 367737971703 | 0.999401021 | 0 | 0.998843447 |
| 18 | 539523754777 | 0.999468219 | 51/1310720 | 0.997385157 |
| 21 | 748316082260 | 0.999534344 | 21/81920 | 0.996803054 |
| 24 | 995750299482 | 0.999584497 | 33/163840 | 0.996984898 |
| 27 | 1283466318510 | 0.999613802 | 51/655360 | 0.998075267 |
| 30 | 1614341597919 | 0.999699869 | 0 | 0.998799220 |
| 33 | 1990094340576 | 0.999716558 | 0 | 0.997532546 |
| 36 | 2413594610809 | 0.999705197 | 13/2560 | 0.998900900 |
| 39 | 2885950686161 | 0.999759984 | 9/1280 | 0.998886931 |
| 42 | 3408738567617 | 0.999762177 | 0 | 0.998883881 |
| 45 | 3983138454353 | 0.999770849 | 0 | 0.998678158 |
| 48 | 4609303201145 | 0.999755366 | 0 | 0.998944262 |
| 51 | 5286341784066 | 0.999645268 | 0 | 0.999397537 |
| 54 | 6013999598592 | 0.999645587 | 0 | 0.999280797 |
| 57 | 6790355341383 | 0.999595914 | 0 | 0.999275582 |
| 60 | 7614327020154 | 0.999527818 | 0 | 0.999245697 |
| 63 | 8482733456289 | 0.999455358 | 0 | 0.999242352 |
| 66 | 9394162103104 | 0.999419126 | 0 | 0.999230294 |

The third column is the largest quotient at a node of the upper bound for \(N(t)\) by the lower bound for \(E(t)\), and the fourth column is the node where it occurs. The last column is the bound of Section 7 for \(N(t)/E(t)\) when \(t\ge2^{20}\). The quotients are rounded up to multiples of \(10^{-9}\). Those in the third column are at most \(0.999825\), and those in the last column are less than 1.

## 6. Bounds for \(V\) in the marks

Fix a row and an interval of (18) for each mark, with their constants. The functions \(\Pi\), \(\Pi_1\) and \(\Pi_2\) depend on the marks through functions that are affine in \(p\) and in \(q\) separately, and through \(\kappa_p,\omega_p,\kappa_q,\omega_q\). Indeed \(\eta\), \(\Lambda_p\), \(\Lambda_q\), \(\bar p\) and \(\bar q\) are affine in each mark for fixed \(k,\ell\). In \(\varepsilon-\Pi\), \(\varepsilon-\Pi_1\) and \(\varepsilon-\Pi_2\) the four other functions have nonnegative coefficients that do not depend on the marks. So upper bounds for them give upper bounds for \(V\).

**Bounds at the vertices.** Let \(p\) be an end of its interval and \(z\) the midpoint, and let \(q\) be an end of the other interval. If \(q>0\) put
\[
 b(w)=w+2(1-w)q,\qquad \delta=\frac{2q\,(p-z)^2}{b(p)\,b(z)^2},\qquad
 \widehat\omega_p=\omega_p+\delta,\qquad
 \widehat\kappa_p=\kappa_p+\max\{0,1-2q\}\,\delta . \tag{20}
\]
If \(q=0\) put \(\widehat\kappa_p=1\) and \(\widehat\omega_p=1-p\), also for \(p=0\). Define \(\widehat\kappa_q\) and \(\widehat\omega_q\) by exchanging the marks.

**Lemma 6.** For marks \(p,q\in(0,1)\) in the two intervals, \(\kappa_p\) and \(\omega_p\) are at most the bilinear interpolation in \((p,q)\) of the values of \(\widehat\kappa_p\) and \(\widehat\omega_p\) at the four vertices. The same holds for \(\kappa_q\) and \(\omega_q\).

*Proof.* For fixed \(p>0\) both functions \(p/(p+2\bar pq)\) and \(p\bar p/(p+2\bar pq)\) are convex in \(q\ge0\). So each is at most its linear interpolation in \(q\), and we apply the test \(q\le1/2\) separately at each end of the interval in \(q\). For \(q=0\) the functions are \(1\) and \(1-p\), which are affine in \(p\).

Let \(q>0\). As functions of \(p\) they are \(p/b(p)\) and \(p(1-p)/b(p)\), with second derivatives \(-4q(1-2q)/b(p)^3\) and \(-4q/b(p)^3\). A direct calculation shows that the tangent at \(z\) minus the function is \((1-2q)\delta\) for the first and \(\delta\) for the second, at every \(p\) and with \(\delta\) as in (20). The second function is concave, so it is at most its tangent at \(z\). This tangent is affine and takes the values \(\widehat\omega_p\) at the ends. The same argument applies to the first function if \(q\le1/2\). If \(q>1/2\), it is convex in \(p\) and at most its linear interpolation. \(\square\)

**The function \(\widehat V\).** For a vertex \((p,q)\) of a pair of intervals let \(\widehat V(p,q,\varepsilon)\) be defined by (14), (15) and (8) with the four numbers replaced by their bounds at the vertex. For fixed \((k,\ell)\in\partial\mathcal Q\) the inequality for \(\varepsilon-\Pi\) in the interior of the intervals follows by bilinear interpolation. The same holds for \(\varepsilon-\Pi_1\) and \(\varepsilon-\Pi_2\). The maximum of a sum with nonnegative weights is at most the sum of the maxima with these weights. Hence
\[
 V(p,q,\varepsilon)\ \le\ \sum\,(\text{weight})\,\widehat V(\text{vertex},\varepsilon), \tag{21}
\]
with the weights of the bilinear interpolation in \(p,q\) over the four vertices.

Each \(\widehat V\) is convex and nondecreasing in \(\varepsilon\) and vanishes at \(\varepsilon=0\). The proof of Lemma 4 applies, since it only uses that the four numbers are nonnegative for the convexity, and \(\Pi_2\le\varepsilon\) for the sign. By (6) and (13), \(\eta\ge0\) on \(\partial\mathcal Q\) also at the marks \(0\) and \(1\).

## 7. The finite check

The program uses integers and fractions only. Put \(\Theta=64000^2\). The ends (18) are multiples of \(1/64000\).

**Tables of \(\widehat V\).** For each row and each pair of the 110 ends of intervals, counted with the constants of their interval, we compute upper bounds for \(\widehat V\) at \(\varepsilon=j/48\), \(0\le j\le48\). First round the four numbers of (20) up to multiples of \(1/\Theta\). The value at \(j=0\) is zero. For \(j\ge1\) the minimum of \(\Pi\) over \(\partial\mathcal Q\) is that of four quadratic functions of \(\vartheta\in[0,1]\), with \(k=\lambda_p\vartheta\) or \(\ell=\lambda_q\vartheta\) on a side. Their values at \(\vartheta=0,1/2,1\), and also \(\Pi_1\) and \(\Pi_2\), are integers after multiplication by
\[
 16\cdot48^2\cdot\Theta\cdot10^{28}.
\]
If \(x,y,z\) are the three values in this order, the function is \(x-(x-z+h)\vartheta+h\vartheta^2\) with \(h=2(x+z-2y)\). The program checks that \(h\ge0\). If \(|x-z|\ge h\) the minimum is \(\min(x,z)\). Otherwise it is
\[
 x-\frac{(x-z+h)^2}{4h},
\]
and we round it down to an integer. The minimum of the four results and of \(\Pi_1,\Pi_2\) gives the bound for \(\widehat V\), which is rounded up to a multiple of \(2^{-84}\). The program also checks that all the values are between 0 and 4.

**Interpolation in \(\varepsilon\).** Since \(\widehat V\) is convex in \(\varepsilon\), linear interpolation between these values gives an upper bound. As \(\widehat V\) is nondecreasing, we may evaluate the interpolation at an upper bound for \(\varepsilon\).

**The strips near zero.** Put \(\delta_0=2^{-46}\). For \(N(t)\) we integrate over \([\delta_0,1]^2\) in the marks \(p,q\). The mass of the part \(p<\delta_0\) is
\[
 \nu(p<\delta_0)=\int_0^{\delta_0}\frac{-\ln p}{1-p}\,dp\ \le\ \frac{\delta_0(1-\ln\delta_0)}{1-\delta_0}\ <\ 48\,\delta_0 ,
\]
and the same bound holds for \(q<\delta_0\). Since \(V\le2\), we add \(192\,\delta_0\) to the upper bound for \(N(t)\). For \(E(t)\) the strips are dropped.

**The grids.** Both grids contain all the positive ends (18) and the points that divide each interval \([2^{-j},2^{1-j}]\), \(2\le j\le46\), into 40 equal parts. For \(q\) add the points that divide \([1/2,1]\) into 40 equal parts. For \(p\) add the points \(1-x\), where \(x\) runs over the points that divide \([0,2^{-20}]\) and each interval \([2^{-j},2^{1-j}]\), \(2\le j\le20\), into 40 equal parts. This gives 2617 cells in \(p\) and 1857 in \(q\). Each cell lies in one interval of the partition, and its length is at most its smaller end.

**The upper bound for \(N(t)\).** The function \(1/d\) is convex in \(p\) and in \(q\) separately, so on a cell it is at most its bilinear interpolation. Consider a cell \([l,r]\) in \(p\) with \(h=r-l\), and write \(p=l+hz\). The exponential \(e^{-t(1/p-1)}\) is convex in \(1/p\), so it is at most the interpolation in \(1/p\) between its values \(\varepsilon_l,\varepsilon_r\) at \(l\) and \(r\). The coefficient of \(\varepsilon_r\) is
\[
 \frac{rz}p=z+\frac hp\,z(1-z)\ \le\ \rho_1(z):=z+\frac hl\,z(1-z)\ \le\ 1 .
\]
The last step uses \(h\le l\). Since \(\varepsilon_r\ge\varepsilon_l\), we may increase the coefficient to \(\rho_1(z)\). With \(\rho_0=1-\rho_1\) and the properties of \(\widehat V\),
\[
 \widehat V(\cdot,e^{-t(1/p-1)})\ \le\ \rho_0(z)\,\widehat V(\cdot,\varepsilon_l)+\rho_1(z)\,\widehat V(\cdot,\varepsilon_r). \tag{22}
\]
Insert this in (21) and multiply by the bound for \(1/d\). All factors are nonnegative polynomials in the coordinates of the cell, and we integrate their products exactly. Write \(z_0(z)=1-z\) and \(z_1(z)=z\) for the coordinates of a cell. A weight of the interpolation (21) in one mark is a linear function \(w=w_0z_0+w_1z_1\) on the cell, with \(w_0,w_1\ge0\).

1. For each point \(p_i\) of the grid in \(p\), each cell in \(q\) of length \(h_q\), each end \(q_j\) of this cell and each of the two weights \(w\) in \(q\), take
\[
 \frac1{d(p_i,q_j)}\,h_q\int_0^1w\,z_j\,dz=\frac{h_q\,(2w_j+w_{1-j})}{6\,d(p_i,q_j)} .
\]
Round it up to a multiple of \(2^{-84}\) and add it to the entry of a matrix \(A\) for \(p_i\) and the corresponding end of the interval in \(q\).
2. For each cell in \(p\), each weight \(w\) in \(p\), \(i=0,1\) and \(j=0,1\) take
\[
 B_{ij}=h\int_0^1w\,z_i\,\rho_j\,dz=\frac h{60}\sum_{b=0}^1w_b\Big[u_{i+b+j}+(2j-1)\frac hl\,v_{i+b}\Big],
\]
where \((u_0,u_1,u_2,u_3)=(15,5,5,15)\) and \((v_0,v_1,v_2)=(3,2,3)\). For each \(j\) and each end of an interval in \(q\), multiply \(B_{0j}\) and \(B_{1j}\) by the entries of \(A\) for the points \(l\) and \(r\), add the two products and round the sum up to a multiple of \(2^{-84}\). The result is a weight for the exponential at \(l\) if \(j=0\) and at \(r\) if \(j=1\), and for a pair of ends of intervals. Add the weights with the same exponential and the same pair.
3. For each point of the grid in \(p\) multiply the weights by the tables of \(\widehat V\) and add over the pairs of ends, for each of the 49 values of \(\varepsilon\). Then interpolate in \(\varepsilon\) at the upper bound for the exponential, for each node \(t\), and add over the points and the strips. There is no further rounding.

In item 3 the program stores the 49 values for a pair of ends as the digits of one integer in base \(2^{176}\). In units of \(2^{-84}\) each value is at most \(4\cdot2^{84}\), and the program checks that the sum of all the weights is less than \(2\cdot2^{84}\). Sums with these weights have no carries, since \(8\cdot2^{168}<2^{176}\).

**The lower bound for \(E(t)\).** Use the same cells, with the cells in \(p\) mapped to the variable \(\xi=1/p-1\). The integrand
\[
 \frac{e^{-t\xi}}{(1+\xi)(1+q\xi)}
\]
is a product of positive, nonincreasing and convex functions in each variable. Such a product is convex, because the product of the linear interpolations of two such functions is at most the interpolation of the product. So the mean over a rectangle in \(\xi,q\) is at least the value at the centre. Round the area times the density of \(\nu\) at the centre down to a multiple of \(2^{-84}\), and use the lower bound for the exponential.

**The exponentials.** The positive nodes are \(t=2^i\,j/(40\cdot2^{22})\) for \(40\le j<80\), \(0\le i<42\), and \(2^{20}\). For a given \(\xi\) put \(v=\xi/(40\cdot2^{22})\). For \(v\ge96\) use 0 and \(2^{-96}\) as bounds for \(e^{-v}\). Otherwise put \(n=2^{32}\) and use
\[
 (1-v/n)^n\ \le\ e^{-v}\ \le\ (1+v/n)^{-n}.
\]
Start from \(1-v/n\) or \(1/(1+v/n)\) and square 32 times. For \(i=0\) the successive powers of this bound up to the exponent 80 give the bounds at the nodes. The square of the base is the base for \(i+1\). The power 80 for \(i=41\) gives the last node. After each operation round to a multiple of \(2^{-96}\), always up for \(N(t)\) and always down for \(E(t)\). The value used at a node is rounded once more in the same direction, to a multiple of \(2^{-52}\).

**Large values of \(t\).** Let \(t\ge2^{20}\) and put \(s=t\xi\). In the variables \(s,q\) the measure \(t\,d\nu\) has density \(1/[(1+\xi)(1+q\xi)]\), which is between \(1-2\xi\) and 1. Hence \(tE(t)\ge1-2/t\ge1-2^{-19}\).

In \(tN(t)\) bound the density by 1. For \(s\ge24\) use \(V\le2e^{-s}\), whose integral is at most \(2e^{-24}<2^{-23}\). For \(s\le24\) we have \(1-p\le\xi\le24/2^{20}<1/40\), so \(p\) is in the last interval \([39/40,1]\). In (21) the end \(39/40\) has weight \(40(1-p)\le40s/t\). At this end \(\widehat V\le4\varepsilon\), by the convexity and the check of the values at \(\varepsilon=1\). As \(\int_0^\infty se^{-s}\,ds=1\), this part contributes at most \(160/2^{20}\). At the end \(p=1\) increase the weight to 1. So
\[
 \frac{N(t)}{E(t)}\ \le\ \frac1{1-2^{-19}}\bigg[\int_0^{24}\Big(\sum_J\frac{|J|}2\,\big[\widehat V(1,q_J,e^{-s})+\widehat V(1,q_J',e^{-s})\big]\Big)ds+\frac{160}{2^{20}}+2^{-23}\bigg], \tag{23}
\]
where \(J=[q_J,q_J']\) runs over the 55 intervals and \(\widehat V\) is taken with the constants of the last interval in \(p\) and of \(J\) in \(q\). The integrand is convex in \(s\), since \(\widehat V\) is convex and nondecreasing in \(\varepsilon=e^{-s}\). So the trapezoidal rule with step \(1/128\) gives an upper bound. Use the tables of \(\widehat V\) with interpolation in \(\varepsilon\) at the upper bound \((1+s/n)^{-n}\) for \(e^{-s}\), computed as above with rounding up to multiples of \(2^{-84}\).

The quotients obtained are those of the table in Section 5. This proves Proposition 5.

## 8. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 49 rows in this order.

1. The 22 rows of Proposition 5, in the order of the table in Section 5.
2. The last 12 of the 14 rows [B, (8)] in the second table of [B, §8]. The rows with \(100t=72\) and \(100t=76\) are omitted.
3. The 15 rows [B, (13)] for the pair [B, (11)], with the values of \(m\) and \(x\) in the third table of [B, §8].

Items 2 and 3 keep the positive fourth coordinate \(L\) of each row and follow the order of [B, §8]. Only these 27 rows have \(a>0\). For them [SB, Lemma 7] needs (G+) only for regular corridors, and this is what [B] proves. The rows of item 1 have \(a=0\) and hold for all corridors, as the lemma requires.

**What the 27 rows need.** Their proofs are in [B, §§1–6]. Those of item 2 use the estimate (A) of [U, §§1–4] for a scaled past, with the certificates of [S]. Those of item 3 use the reductions of [SB, §10] and the finite check of [B, §5] with its subdivision trees. Both use the calculations at the gates in [SB, §10.3] and the bound \(\zeta(2)<329/200\). The latter holds because \(\sum_{i=1}^{200}i^{-2}+1/200<329/200\) by rational arithmetic, and \(1/200\) bounds the rest of the series by the integral test. The part of [B] on the mean of the marks is not used.

The 50 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 93653,\ 153883,\ 202488,\ 242839,\ 278936,\ 312185,\ 343565,\ 373332,\ 401842,\ 430113,\\
 457473,\ 484708,\ 510896,\ 536413,\ 561158,\ 584768,\ 606931,\ 628068,\ 647631,\ 666093,\\
 682773,\ 698456,\ 727128,\ 733184,\ 739281,\ 744804,\ 749815,\ 754417,\ 760954,\ 767610,\\
 774342,\ 781126,\ 787963,\ 794906,\ 802052,\ 802767,\ 805323,\ 807808,\ 810192,\ 812469,\\
 814627,\ 816657,\ 818548,\ 820288,\ 821866,\ 823268,\ 824479,\ 825485,\ 826071,\ 827087 .
 \end{gathered} \tag{24}
\]
The first is \(d_0\). Start with \(u=W=d_0\), \(I_W=d_0^2/3\) and \(H=0\). For the row used between consecutive values \(l<r\), put \(R=(r/l)^m\). With \(W\) at the start of the interval,
\[
 \begin{aligned}
  \Delta u&=(1+a)(r-l), &\qquad \Delta I_W&=(1+a)Wl\,\frac{(r/l)^2R-1}{2+m},\\
  \Delta H&=\frac{\sigma W(R-1)}{ml\ln2}, &\qquad W_{\mathrm{new}}&=W(r/l)R .
 \end{aligned}
\]
In this section \(W\), \(u\), \(H\), \(L\), \(\rho\) and \(\Delta\) refer to [SB, Lemma 7] and not to Sections 1 to 7. The final value of \(u\) is
\[
 e_0=\frac{2161468527478859723}{2187276000000000000}<1 ,
\]
as the lemma requires. If \(W\) is the final value and \(\rho=0.827087\), then [SB, (36)] is
\[
 c\ \ge\ \frac{I_W+(1-e_0)W}{H+W/\rho}. \tag{25}
\]
We use lower bounds in the numerator and upper bounds in the denominator, with the enclosures of the powers and the rounding of [P, §4]. The resulting lower bound for (25), multiplied by \(10^{16}\) and rounded down, is \(4001976159357835\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B paired/quadrature.py
python3 -I -B paired/verify.py
python3 -I -B paired/independent/quadrature.py
python3 -I -B paired/independent/check.py
```

The first program makes the finite check of Section 7, with integers and fractions. It also checks (6) for all intervals, the sums \(\sigma\) and the numerical inequalities of Section 4. It stops if a value differs from the table of Section 5. The second program computes the 49 rows, the endpoint \(e_0\) and the final quotient. It assumes the 22 new rows once the first program has checked them. For the 12 rows [B, (8)] it repeats the calculations of [B, §4].

The third program is a separate version of the finite check. It uses another mesh, builds its own tables and integrates them separately. The fourth is a separate evaluation. It integrates \(K\) of [SB, Lemma 7] directly, with functions of `boundary/independent/check.py`. It confirms \(e_0\) and obtains the same values of \(\sigma\) in all 49 rows. The methods of both programs are described in `paired/independent/README.md`.

These programs do not repeat the checks of the subdivision trees for the rows of [B] or of the certificates of [S] and [U]. No program checks the proofs of Sections 1 to 6 beyond the finite computations named above. See `paired/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [S], [U] and [B]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.10.0/sharper-bounds/sharper-bounds.pdf), release 2.10.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.10.0/supplement/supplement.pdf), release 2.10.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.10.0/updates/updates.pdf), release 2.10.0.

[P] A. Perez-Valseca. [*Entry profiles and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.10.0/profiles/profiles.pdf), release 2.10.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.10.0/boundary/boundary.pdf), release 2.10.0.

[Q] A. Perez-Valseca. [*Quadratic weights and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.10.0/quadratics/quadratics.pdf), release 2.10.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
