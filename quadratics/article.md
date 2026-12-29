# Quadratic weights and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [X] in release 2.9.0 gives \(c\ge0.3972461239671347\). We prove
\[
  c\ \ge\ 0.3986897018363723\ >\ 0.39868 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.39868<c<0.44320\). The proof of (1) does not use the upper bound. All decimals in inequalities are exact.

**What changes.** The proof in [X] uses 41 rows of the growth inequality (G+) that do not open the gates of a corridor. Of these, 25 come from a truncated logarithm in a weighted identity and 16 from tables of profiles. Here 13 rows replace all of them. In the weighted identity we use functions of one variable that are quadratic up to a cutoff and affine beyond it. Their coefficients depend on the mark, in 32 intervals. The cost of a row is an explicit sum over these intervals. For each row we minimize over all values of the two fields of the future, so no information on their shape is needed. This leaves an inequality in one variable, which we prove with a finite check in integers and fractions.

The new rows hold for every corridor. Their proof uses only the analytic part of [SB, §§6–7]. The tables of profiles and the finite checks of the earlier notes for weighted integrals of the marks are no longer needed. The 29 rows of [B] that open the gates are kept, with all their dependencies.

Section 1 states the general result on rows. Section 2 reduces it to a polynomial in the two fields, and Section 3 reduces the minimum of this polynomial to the sides of a rectangle. Section 4 proves the convexity needed for the numerical integration, and Section 5 passes from finitely many values of \(t\) to all of them. Section 6 gives the constants of the 13 rows, Section 7 describes the finite check, and Section 8 evaluates (1).

## 1. The weighted identity and the rows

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
Also \(F=\int\mathcal D\) and \(I=\int\mathcal D\Delta\) by [SB, (21) and (24)]. Hence \(F-I=\int\mathcal D\,(e_p+r_q)\).

**Lemma 1.** For each \(p\) let \(\varphi_p\) be a continuously differentiable function on \([0,\infty)\) with \(\varphi_p(0)=0\). Suppose that \(\varphi_p(k)\) is measurable in \((p,k)\) and that \(|\varphi_p'|\le M\) with \(M\) independent of \(p\). Then
\[
 \int\mathcal D\,e_p\,\varphi_p'(k)=\int\Delta\,\Lambda_p\,\varphi_p(k)\,\frac1d . \tag{3}
\]
The same identity holds with the axes exchanged, for \(r_q\), \(\ell\), \(\Lambda_q\) and functions \(\varphi_q\).

*Proof.* Fix \(p\). On almost every vertical section \(k(p)\) and \(f(p)\) are absolutely continuous by [SB, §§6.2 and 7.1]. By [SB, (20) and (23)], almost everywhere
\[
 \partial_y\big[e_p\,\varphi_p(k)\big]
  =\varphi_p(k)\int\frac{\Lambda_p\Delta}d\,dq-e_p\,\varphi_p'(k)\int\mathcal D\,dq .
\]
At the lower end of the section \(e_p=0\), since \(f(p)=1\), and at the upper end \(k(p)=0\). So the integral of the derivative over the section is zero. Integrate over \(x\) and \(p\). The integrand on the left of (3) is at most \(M/d\) in absolute value. By (2) the one on the right is at most \(M\Lambda_pk/d=M(\bar pk+d\,k\ell)/d\le M/d\). Since \(1/d\) is integrable over the marks and the box is bounded, Fubini's theorem applies. \(\square\)

**The constants.** Fix \(0<\beta<1\) and put \(m=1-\beta\). Divide \((0,1)\) into finitely many intervals. On each interval choose constants \(\alpha_p,\lambda_p,\gamma_p\) such that for all \(p\) in the closed interval
\[
 \begin{gathered}
 \alpha_p>0,\qquad 0<\lambda_p\le\frac23,\qquad \lambda_p(2-p)\le1,\qquad 0\le\gamma_p\le m,\\
 \lambda_p\Big(m-\gamma_p+\frac{\alpha_p}2\Big)\le\frac13 .
 \end{gathered} \tag{4}
\]
The same constants are used for \(q\). At a common end of two intervals each interval keeps its own constants. For \(k\ge0\) define
\[
 G_p(k)=\max\Big\{0,\ \alpha_p\Big(1-\frac k{\lambda_p}\Big)\Big\},\qquad
 \varphi_p(k)=(m-\gamma_p)k+\int_0^kG_p(v)\,dv . \tag{5}
\]
So \(\varphi_p\) is quadratic on \([0,\lambda_p]\), affine beyond \(\lambda_p\), and continuously differentiable. For \(0\le\varepsilon\le1\) and \(k,\ell\ge0\) put
\[
 \begin{aligned}
 \chi&=(1-\varepsilon)\gamma_p+G_q(\ell)+\varepsilon\big(G_p(k)-\beta\big),\\
 \Pi&=\eta\,\chi+\varepsilon\,\big[\Lambda_p\varphi_p(k)+\Lambda_q\varphi_q(\ell)\big],
 \end{aligned} \tag{6}
\]
where \(\eta\) is the function of \(p,q,k,\ell\) in (2).

**Proposition 2.** Suppose that (4) holds and that for every \(t\ge0\) and all measurable functions \(k(p),\ell(q)\ge0\) with \(\eta\ge0\)
\[
 \iint\Pi\,\frac{dp\,dq}d\ \ge\ 0\qquad\text{with }\ \varepsilon=e^{-t(1/p-1)}. \tag{7}
\]
Then in every corridor \(I\le mF+\sigma T\) for every
\[
 \sigma\ \ge\ \sigma_*:=\frac12\int_0^1\alpha_p\lambda_p\,dp . \tag{8}
\]
That is, the row \((m,0,\sigma,0)\) satisfies (G+) of [SB, §10.1].

## 2. Proof of Proposition 2

If one side of the box is zero, then \(C(P)=1\) under every dilation and \(I=F=0\), so the inequality holds. Let \(A,B>0\).

**The cost.** On almost every vertical section \(-\partial_yk(p)=\int\mathcal D\,dq\), and \(k(p)=0\) at the upper end. So the integral of \(\mathcal D\,G_p(k)\) over \(q\) and the section is \(\int_0^{k}G_p(v)\,dv\) with \(k=k(p)\) at the lower end. This is at most \(\alpha_p\lambda_p/2\). Integrate over \(p\) and \(x\in(0,A)\), and do the same for the horizontal sections. This gives
\[
 \int\mathcal D\,\big[G_p(k)+G_q(\ell)\big]\ \le\ (A+B)\,\sigma_*\ \le\ \sigma T .
\]
Since \(F-I=\int\mathcal D(e_p+r_q)\) and \(F=\int\mathcal D\), the inequality \(I\le mF+\sigma T\) follows from
\[
 \int\mathcal D\,\big[e_p+r_q-\beta+G_p(k)+G_q(\ell)\big]\ \ge\ 0 . \tag{9}
\]

**The identity.** The derivative \(\varphi_p'=m-\gamma_p+G_p\) is bounded, so (3) applies on both axes. Subtract from (9) the left sides of the two identities and add the right sides. The left side of (9) equals the integral of \(1/d\) times
\[
 \begin{aligned}
 &\eta\,\big[e_p\big(1-\varphi_p'(k)\big)+r_q\big(1-\varphi_q'(\ell)\big)-\beta+G_p(k)+G_q(\ell)\big]\\
 &\qquad+\Delta\,\big[\Lambda_p\varphi_p(k)+\Lambda_q\varphi_q(\ell)\big].
 \end{aligned} \tag{10}
\]
For fixed \(p,q,k,\ell\) this is an affine function of \((e_p,r_q)\), since \(\Delta=1-e_p-r_q\).

**The mixture.** Almost every point of \(\mathcal R\) is interior to a rectangle of [SB, §6]. Fix such a point. In [SB, (22)] put \(t=|S|\). Ties have probability zero. So there are measures \(\nu_-\) and \(\nu_+\) on \([0,\infty)\), which do not depend on \(p,q\), with
\[
 e_p=1-P_0-\int e^{-t(1/p-1)}\,d\nu_-(t),\qquad
 r_q=P_0-\int e^{-t(1/q-1)}\,d\nu_+(t).
\]
Their masses are at most \(1-P_0\) and \(P_0\), respectively, by the proof of [SB, Lemma 5]. Complete them to masses \(1-P_0\) and \(P_0\) with a mass at \(t=\infty\), where both exponentials are taken to be zero. Then the pair \((e_p,r_q)\), as a function of the marks, is an average with total weight one of the pairs
\[
 \big(1-e^{-t(1/p-1)},\,0\big)\qquad\text{and}\qquad\big(0,\,1-e^{-t(1/q-1)}\big),\qquad 0\le t\le\infty .
\]
The weights do not depend on \(p,q\), and the functions \(k(p),\ell(q)\) at the point are the same for all pairs. Since (10) is affine in \((e_p,r_q)\), it is the average of its values at these pairs. By (2) and the bounds for \(\varphi_p\) and \(\varphi_q\), all these values are bounded by a constant. So Fubini's theorem applies after dividing by \(d\).

For the first pair \(\Delta=\varepsilon=e^{-t(1/p-1)}\) and \(1-\varphi_p'=\beta+\gamma_p-G_p\). The bracket multiplied by \(\eta\) in (10) is then
\[
 (1-\varepsilon)(\beta+\gamma_p-G_p)-\beta+G_p+G_q=(1-\varepsilon)\gamma_p+G_q+\varepsilon(G_p-\beta)=\chi .
\]
Thus (10) is \(\Pi\), and its integral over the marks is nonnegative by (7) if \(t<\infty\). If \(t=\infty\), then \(\varepsilon=0\) and \(\Pi=\eta(\gamma_p+G_q)\ge0\). For the second pair exchange the axes, \(p\) with \(q\) and \(k\) with \(\ell\). The constants are the same functions of both marks, so (7) applies again. Integration over \(\mathcal R\) gives (9). \(\square\)

## 3. Reduction to the sides of a rectangle

We now remove \(k\) and \(\ell\) from (7). Fix \(p,q\in(0,1)\) and \(0<\varepsilon\le1\), and consider \(\Pi\) as a function of \(k,\ell\) in the region
\[
 \mathcal K=\{k\ge0,\ \ell\ge0,\ \eta\ge0\}.
\]
This region is compact because \(\bar p,\bar q>0\). Expanding the product shows that
\[
 \eta\ge0\qquad\text{is equivalent to}\qquad \frac k{1+pk}+\frac\ell{1+q\ell}\le1 . \tag{11}
\]
For \(0\le k\le\lambda_p\), (4) gives \(k(2-p)\le1\), and so \(k/(1+pk)\le1/2\). The same holds for \(\ell\le\lambda_q\). So \(\mathcal K\) contains the rectangle \(\mathcal Q=[0,\lambda_p]\times[0,\lambda_q]\). Put \(\gamma_*=\max(\gamma_p,\gamma_q)\).

**Lemma 3.** On \(\mathcal K\)
\[
 \Pi\ \ge\ \min\Big\{\varepsilon(m-\gamma_*),\ \min_{\partial\mathcal Q}\Pi\Big\}.
\]

*Proof.* **The curve \(\eta=0\).** By (2), \(\Lambda_pk+\Lambda_q\ell=1-\eta+d\,k\ell\). Since \(G_p\ge0\), we have \(\varphi_p(k)\ge(m-\gamma_*)k\), and similarly for \(\varphi_q\). So on \(\mathcal K\)
\[
 \Lambda_p\varphi_p(k)+\Lambda_q\varphi_q(\ell)\ \ge\ (m-\gamma_*)(1-\eta). \tag{12}
\]
On \(\eta=0\) this gives \(\Pi\ge\varepsilon(m-\gamma_*)\).

**Outside the rectangle.** For \(k\ge\lambda_p\) and fixed \(\ell\) we have \(G_p(k)=0\), and \(\varphi_p\), \(\eta\) and \(\Lambda_q\) are affine in \(k\). So \(\Pi\) is affine in \(k\). Hence its value at a point of \(\mathcal K\) with \(k>\lambda_p\) is at least the smaller of its values at \(k=\lambda_p\) and at the point with \(\eta=0\) on the same horizontal line. The point with \(k=\lambda_p\) is in \(\mathcal K\) by (11). Now fix \(k\le\lambda_p\) and argue in the same way in \(\ell\). This leaves \(\mathcal Q\) and the curve \(\eta=0\).

**Inside the rectangle.** We show that \(\Pi\) has no local minimum in the interior of \(\mathcal Q\). Put \(s_p=\alpha_p/\lambda_p\) and \(s_q=\alpha_q/\lambda_q\), so that \(G_p'=-s_p\) and \(G_q'=-s_q\) there. From (2) and (6),
\[
 \begin{aligned}
 \Pi_k&=\Lambda_p\big(\varepsilon\varphi_p'-\chi\big)-\varepsilon\,\eta\,s_p+\varepsilon\,d\,\varphi_q,\\
 \Pi_{kk}&=\varepsilon\Lambda_ps_p,\qquad \Pi_{\ell\ell}=(2-\varepsilon)\Lambda_qs_q,\\
 \Pi_{k\ell}&=\varepsilon s_p\Lambda_q+s_q\Lambda_p+d\big(\varepsilon\varphi_p'+\varepsilon\varphi_q'-\chi\big).
 \end{aligned}
\]
Suppose that \(\Pi_k=0\). Then \(\varepsilon\varphi_p'-\chi=\varepsilon(\eta s_p-d\varphi_q)/\Lambda_p\ge-\varepsilon d\varphi_q/\Lambda_p\). By (5), \(\varphi_q(\ell)=\ell\varphi_q'(\ell)+s_q\ell^2/2\). With \(\varphi_q'\ge0\) and \(d\ell\le\Lambda_p\),
\[
 \varphi_q'-\frac{d\,\varphi_q}{\Lambda_p}
  =\varphi_q'\Big(1-\frac{d\ell}{\Lambda_p}\Big)-\frac{d\ell}{\Lambda_p}\cdot\frac{s_q\ell}2\ \ge\ -\frac{s_q\ell}2 .
\]
Using \(d\ell\le\Lambda_p\) once more we get
\[
 \Pi_{k\ell}\ \ge\ \varepsilon s_p\Lambda_q+\Big(1-\frac\varepsilon2\Big)s_q\Lambda_p>0 .
\]
By the inequality between the arithmetic and geometric means,
\[
 \Pi_{k\ell}^2\ \ge\ 4\varepsilon\Big(1-\frac\varepsilon2\Big)s_ps_q\Lambda_p\Lambda_q=2\,\Pi_{kk}\Pi_{\ell\ell}>\Pi_{kk}\Pi_{\ell\ell}.
\]
So the Hessian has negative determinant at every critical point, and none is a local minimum. The minimum of \(\Pi\) on \(\mathcal Q\) is on \(\partial\mathcal Q\). \(\square\)

**The function \(V\).** For marks \(p,q\) in given closed intervals of the partition, with their constants, and \(0\le\varepsilon\le1\), define
\[
 V(p,q,\varepsilon)=\varepsilon\Big(m+\frac{p+q}4\Big)-\min\Big\{\varepsilon(m-\gamma_*),\ \min_{\partial\mathcal Q}\Pi\Big\}. \tag{13}
\]
The marks \(0\) and \(1\) are allowed here, with \(\Pi\) and \(\partial\mathcal Q\) defined by the same formulas. Where two intervals meet, \(V\) has one value for each. The term \(\varepsilon(p+q)/4\) is added for the convexity in Section 4.

**Lemma 4.** For fixed intervals, \(V\) is convex in each of \(p,q,\varepsilon\) separately. It is nondecreasing in \(\varepsilon\), it vanishes at \(\varepsilon=0\), and \(0\le V\le3\varepsilon/2\).

*Proof.* \(V\) is the maximum of \(\varepsilon[\gamma_*+(p+q)/4]\) and the functions
\[
 w=\varepsilon\Big(m+\frac{p+q}4\Big)-\Pi\qquad\text{for fixed }(k,\ell)\in\partial\mathcal Q . \tag{14}
\]
By (2) and (6) each of them is affine in \(p\), in \(q\) and in \(\varepsilon\) separately, because the constants are fixed. This gives the convexity. The first function shows that \(V\ge0\). By (4) and (11), \(\eta\ge0\) on \(\partial\mathcal Q\), also at the marks \(0\) and \(1\). At \(\varepsilon=0\) we have \(\Pi=\eta(\gamma_p+G_q)\ge0\), so \(V=0\). A nonnegative convex function of \(\varepsilon\) that vanishes at 0 is nondecreasing. Finally \(\eta\le1\) and \(\chi\ge-\varepsilon\beta\) give \(\Pi\ge-\varepsilon\beta\), so \(V\le\varepsilon[m+\beta+(p+q)/4]\le3\varepsilon/2\). \(\square\)

**The inequality in one variable.** For \(t\ge0\) and \(\varepsilon=e^{-t(1/p-1)}\) put
\[
 N(t)=\iint V(p,q,\varepsilon)\,\frac{dp\,dq}d,\qquad
 E(t)=\iint\Big(m+\frac{p+q}4\Big)\varepsilon\,\frac{dp\,dq}d .
\]
By Lemma 3, \(\Pi\ge\varepsilon[m+(p+q)/4]-V\) for all admissible \(k,\ell\). So (7) follows from
\[
 N(t)\ \le\ E(t)\qquad(t\ge0). \tag{15}
\]

## 4. Convexity in each variable

We use \(\xi=1/p-1\) and \(\zeta=1/q-1\), which are in \((0,\infty)\). Then \(p=1/(1+\xi)\), \(q=1/(1+\zeta)\), \(\varepsilon=e^{-t\xi}\) and
\[
 \frac{dp\,dq}d=d\nu:=\frac{d\xi\,d\zeta}{(1+\xi)(1+\zeta)(1+\xi+\zeta)} . \tag{16}
\]

**Lemma 5.** Fix \(t\ge0\) and an interval of the partition for each mark. In the corresponding rectangle of the variables \(\xi,\zeta\), the integrand of \(N(t)\) with respect to \(d\xi\,d\zeta\) is convex in \(\xi\) and in \(\zeta\) separately. Also \(V\) is nondecreasing in \(p\) and in \(q\).

*Proof.* Let \(p,q\) be interior to their intervals and \(0<\varepsilon\le1\). Consider one of the functions in the proof of Lemma 4 that is *active* at \((p,q,\varepsilon)\), that is, equal to \(V\) there. We first show that at this point its partial derivatives satisfy
\[
 w_p\ge0,\qquad w_q\ge0,\qquad w_\varepsilon\ge0,\qquad w_{p\varepsilon}\ge0 . \tag{17}
\]
For \(\varepsilon[\gamma_*+(p+q)/4]\) this is clear. Let \(w\) be as in (14). Since \(w\) is active, \(\Pi\le\varepsilon(m-\gamma_*)\). With (12) this gives \(\eta\chi\le\varepsilon(m-\gamma_*)\eta\). In the interior of the intervals the inequalities \(\lambda_p(2-p)<1\) and \(\lambda_q(2-q)<1\) are strict, so \(\eta>0\) on \(\mathcal Q\) by the argument for (11). Therefore \(\chi\le\varepsilon(m-\gamma_*)\).

From \(\partial_pd=\bar q\) we get \(\partial_p\eta=k(1-\bar q\ell)\), \(\partial_p\Lambda_p=-(1-\bar q\ell)\) and \(\partial_p\Lambda_q=\bar qk\). Hence
\[
 w_p=\frac\varepsilon4+(1-\bar q\ell)\big(\varepsilon\varphi_p(k)-k\chi\big)-\bar q\,\varepsilon\,k\,\varphi_q(\ell). \tag{18}
\]
Here \(\varepsilon\varphi_p(k)\ge\varepsilon(m-\gamma_*)k\ge k\chi\), and \(\bar q\ell\le\bar q/(1+\bar q)<1\) by (4). Also \(k\le\lambda_p\le2/3\), and by the last condition in (4) \(\varphi_q(\ell)\le\varphi_q(\lambda_q)=\lambda_q(m-\gamma_q+\alpha_q/2)\le1/3\). So
\[
 w_p\ \ge\ \varepsilon\Big(\frac14-\frac29\Big)>0 .
\]
In the same way
\[
 w_q=\frac\varepsilon4+(1-\bar pk)\big(\varepsilon\varphi_q(\ell)-\ell\chi\big)-\bar p\,\varepsilon\,\ell\,\varphi_p(k)>0 .
\]
As a function of \(\varepsilon\), \(w\) is affine. It is at most 0 at \(\varepsilon=0\), since \(\Pi\ge0\) there, and it equals \(V\ge0\) at the given point. So \(w_\varepsilon\ge0\). Finally \(\partial_\varepsilon\chi=G_p(k)-\beta-\gamma_p\), and by (5) \(\varphi_p(k)-kG_p(k)=(m-\gamma_p)k+\alpha_pk^2/(2\lambda_p)\) for \(0\le k\le\lambda_p\). With \(m+\beta=1\), (18) gives
\[
 w_{p\varepsilon}=\frac14+(1-\bar q\ell)\,k\Big(1+\frac{\alpha_pk}{2\lambda_p}\Big)-\bar q\,k\,\varphi_q(\ell)\ \ge\ \frac14-\frac29>0 .
\]
This proves (17).

Now let \(p_1<p_2\) be interior points of the interval, and let \(w\) be active at \(p_1\). It is affine in \(p\) with nonnegative slope, so \(V(p_1)=w(p_1)\le w(p_2)\le V(p_2)\). By continuity \(V\) is nondecreasing in \(p\) on the closed interval. The same holds for \(q\).

Next consider an active function along \(\xi\), with \(\zeta\) fixed. Both \(p\) and \(\varepsilon\) are nonincreasing convex functions of \(\xi\). Since \(w\) is affine in \(p\) and in \(\varepsilon\), at the point where it is active
\[
 \partial_\xi w=w_pp'+w_\varepsilon\varepsilon'\le0,\qquad
 \partial_\xi^2w=w_pp''+w_\varepsilon\varepsilon''+2w_{p\varepsilon}p'\varepsilon'\ge0 .
\]
Along \(\zeta\) only \(q\) varies, with \(\partial_\zeta w=w_qq'\le0\) and \(\partial^2_\zeta w=w_qq''\ge0\). The density \(g\) of \(\nu\) in (16) is positive, decreasing and convex in each variable. Since \(w=V\ge0\) at the point, the second derivative of \(wg\) in either variable is nonnegative there, as \(w''g+2w'g'+wg''\ge0\).

It remains to pass to the maximum. Let \(\Phi=Vg\) on an interval of one variable inside the piece. It is the maximum of the functions \(wg\), and the maximum is attained since \(\partial\mathcal Q\) is compact. Suppose that \(\Phi\) exceeds its linear interpolation \(\Phi_{\mathrm{lin}}\) on \([a,b]\) at some point. For small \(\delta>0\) the function \(\Phi-\Phi_{\mathrm{lin}}+\delta(z-a)(z-b)\) of \(z\in[a,b]\) then has a positive maximum, at some \(z_0\in(a,b)\). For a function \(wg\) that equals \(\Phi\) at \(z_0\), \(wg-\Phi_{\mathrm{lin}}+\delta(z-a)(z-b)\) also has a local maximum at \(z_0\). But its second derivative there is at least \(2\delta>0\), a contradiction. So \(\Phi\) is convex inside the piece, and by continuity up to its ends. \(\square\)

The integrand of \(E(t)\) is a product of nonnegative, nonincreasing and convex functions in each variable, namely \(m+(p+q)/4\), \(\varepsilon\) and the factors of the density. Such a product is again convex, because the product of the linear interpolations of two such functions is at most the interpolation of the product. So this integrand is also convex in \(\xi\) and in \(\zeta\) separately.

## 5. From the nodes to all \(t\)

In this section we assume that \(m\ge7/20\) and that \(p=1\) belongs to an interval of the partition that contains \([24/25,1]\). Both hold in Section 6. Section 7 checks that
\[
 N(t)\ \le\ \frac{9997}{10000}\,E(t) \tag{19}
\]
at 1026 values of \(t\). They are \(0\) and the points that divide each interval \([2^j,2^{j+1}]\), \(-22\le j\le9\), into 32 equal parts. It also checks the inequality (20) below. We show that this implies (15).

By Lemma 4, \(V\) is convex and nondecreasing in \(\varepsilon\), and \(\varepsilon=e^{-t\xi}\) is convex and nonincreasing in \(t\). So \(N\) is convex and nonincreasing in \(t\). It is finite, since \(V\le3/2\) and \(\nu\) has finite mass.

**Small values.** Let \(0\le t\le u=2^{-22}\). We have \(\int dq/d=-\ln p/(1-p)\ge1\), so \(E(0)\ge m\). In \(E(0)-E(t)\) bound \(m+(p+q)/4\) by \(m+1/2\), and \(1-\varepsilon\) by 1 for \(p\le u\) and by \(u(1-p)/p\) for \(p\ge u\). This gives
\[
 E(0)-E(t)\ \le\ \Big(m+\frac12\Big)\Big[\frac{u(1-\ln u)}{1-u}+\frac u2(\ln u)^2\Big]\ <\ \frac{m+1/2}{28000}.
\]
The last inequality uses \(-\ln u=22\ln2<77/5\), which holds because the first four terms of the series of \(e^{7/10}\) already exceed 2. Since \(m\ge7/20\) and \(E(0)\ge m\), the right side is at most \(\frac{17}{7\cdot28000}E(0)<\frac3{10000}E(0)\). By (19) at 0,
\[
 N(t)\le N(0)\le\Big(1-\frac3{10000}\Big)E(0)\le E(t).
\]

**Between two nodes.** Let \(t_0<t_1\) be consecutive positive nodes. Then \(t_1-t_0\le t_0/32\). On \([t_0,t_1]\) the convex function \(N\) is at most its linear interpolation, and by (19) this is at most \(\frac{9997}{10000}\) times the linear interpolation \(\overline E\) of \(E\). The error of linear interpolation gives
\[
 0\le\overline E(t)-E(t)\le\frac{(t_1-t_0)^2}8\,E''(t_0),
\]
because \(E''\) is nonincreasing. Let \(\psi(\xi)\) be the density of \([m+(p+q)/4]\,d\nu\) integrated over \(\zeta\). It is nonincreasing, and \(E(t)=\int\psi(\xi)e^{-t\xi}\,d\xi\). If \(\xi\) is exponential with rate \(t_0\), the covariance of \(\psi(\xi)\) and \(\xi^2\) is nonpositive. To see this take two independent copies \(\xi,\xi'\) and note that \((\psi(\xi)-\psi(\xi'))(\xi^2-\xi'^2)\le0\). The mean of \(\xi^2\) is \(2/t_0^2\). Therefore \(E''(t_0)\le2E(t_0)/t_0^2\). Also \(tE(t)=\int_0^\infty\psi(s/t)\,e^{-s}\,ds\) is nondecreasing in \(t\), so \(E(t_0)\le\frac{33}{32}E(t)\). Together these bounds give
\[
 N(t)\le\frac{9997}{10000}\Big(1+\frac{33}{4\cdot32^3}\Big)E(t)<E(t)\qquad(t_0\le t\le t_1).
\]

**Large values.** Let \(t\ge1024\), and put \(s=t\xi\). In the variables \(s,q\) the measure \(t\,d\nu\) has density \(1/[(1+\xi)(1+q\xi)]\), which is between \(1-2\xi\) and 1. Also \(p\ge1-\xi\). Compare the integrand of \(tE(t)\) with \([m+(1+q)/4]e^{-s}\). The density costs at most \(2\xi[m+(1+q)/4]e^{-s}\) and the change from \(p\) to 1 at most \(\frac\xi4e^{-s}\). Integration over \(s\) and \(q\) gives
\[
 tE(t)\ \ge\ m+\frac38-\frac{2m+1}t\ \ge\ m+\frac38-\frac{2m+1}{1024}.
\]
In \(tN(t)\) bound the density by 1. For \(s\le24\) we have \(\xi\le24/1024<1/24\), so \(p>24/25\). By Lemma 5 we can replace \(p\) by 1 in \(V\). For \(s\ge24\) use \(V\le\frac32e^{-s}\), whose integral is at most \(\frac32e^{-24}<2^{-23}\). So (15) holds for \(t\ge1024\) if
\[
 \int_0^{24}\Big(\int_0^1V(1,q,e^{-s})\,dq\Big)\,ds+2^{-23}\ \le\ m+\frac38-\frac{2m+1}{1024}. \tag{20}
\]

## 6. The constants of the thirteen rows

All rows use the same partition into 32 intervals. Its ends in the variable \(\xi=1/p-1\) are \(\infty\) and the following numbers divided by 48,
\[
 \begin{gathered}
 0,\ 2,\ 3,\ 5,\ 7,\ 9,\ 11,\ 13,\ 16,\ 19,\ 22,\ 25,\ 29,\ 33,\ 37,\ 42,\\
 48,\ 54,\ 62,\ 70,\ 80,\ 92,\ 106,\ 122,\ 144,\ 172,\ 208,\ 260,\ 336,\ 464,\ 720,\ 1488 .
 \end{gathered} \tag{21}
\]
In the mark they are \(p=1/(1+\xi)\), with \(p=0\) for \(\xi=\infty\). The first interval is \([24/25,1]\). For an interval with ends \(p',p''\) let \(\hat p=(p'+p'')/2\). Each row is given by \(\beta\) and three polynomials
\[
 b_i(\hat p)=10^{-5}\big(b_{i0}+b_{i1}\hat p+b_{i2}\hat p^2\big),\qquad i=1,2,3,
\]
with the integers \(b_{ij}\) of the following table. They are also in the file `quadratics/rows.json`.

| \(100\beta\) | \(b_{10}\) | \(b_{11}\) | \(b_{12}\) | \(b_{20}\) | \(b_{21}\) | \(b_{22}\) | \(b_{30}\) | \(b_{31}\) | \(b_{32}\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 109186 | \(-200000\) | 92276 | 99956 | \(-95086\) | \(-2802\) | 2775 | \(-9639\) | 10902 |
| 6 | 109550 | \(-200000\) | 94062 | 99416 | \(-90427\) | \(-4294\) | 5647 | \(-15682\) | 14231 |
| 9 | 109290 | \(-200000\) | 94674 | 99026 | \(-85573\) | \(-6542\) | 8604 | \(-23459\) | 23121 |
| 12 | 110051 | \(-200000\) | 95467 | 99027 | \(-82501\) | \(-6343\) | 11083 | \(-27151\) | 25902 |
| 15 | 110939 | \(-200000\) | 96207 | 98165 | \(-75366\) | \(-9960\) | 14226 | \(-33328\) | 30625 |
| 18 | 108889 | \(-184348\) | 84273 | 98859 | \(-72557\) | \(-9586\) | 15775 | \(-29438\) | 21622 |
| 24 | 105879 | \(-155862\) | 63798 | 102181 | \(-63855\) | \(-13756\) | 17455 | \(-19063\) | 6172 |
| 30 | 102087 | \(-121339\) | 38348 | 108152 | \(-59569\) | \(-17076\) | 17579 | \(-10906\) | \(-857\) |
| 36 | 97011 | \(-82492\) | 8258 | 114544 | \(-49524\) | \(-27902\) | 15579 | \(-2279\) | \(-5571\) |
| 41 | 94337 | \(-58499\) | \(-9161\) | 122158 | \(-51699\) | \(-27830\) | 13127 | 6083 | \(-10007\) |
| 45 | 92110 | \(-41176\) | \(-20357\) | 127712 | \(-49857\) | \(-30785\) | 11716 | 8509 | \(-10089\) |
| 54 | 91994 | \(-24231\) | \(-28234\) | 147460 | \(-69137\) | \(-21649\) | 4878 | 24385 | \(-16919\) |
| 62 | 92396 | \(-15427\) | \(-28944\) | 163827 | \(-77957\) | \(-20924\) | 1569 | 26009 | \(-14158\) |

The constants on the interval are
\[
 \alpha_p=\operatorname{rd}\big(\beta\,b_1(\hat p)\big),\qquad
 \lambda_p=\operatorname{rd}\Big(\beta\,\frac{b_1(\hat p)}{b_2(\hat p)}\Big),\qquad
 \gamma_p=\operatorname{rd}\big(b_3(\hat p)\big), \tag{22}
\]
where \(\operatorname{rd}\) rounds to the nearest multiple of \(10^{-6}\), and ties go to the even multiple. In all cases \(b_2(\hat p)>0\), and the constants satisfy (4). The condition \(\lambda_p(2-p)\le1\) needs to be checked only at the smaller end of the interval. The integral \(\sigma_*\) in (8) is then a finite sum of fractions. Let \(\sigma\) be \(\sigma_*\) rounded up to a multiple of \(10^{-14}\).

**Proposition 6.** For each of the 13 values of \(\beta\) the row \((1-\beta,0,\sigma,0)\) with this \(\sigma\) satisfies (G+), in all corridors.

By Proposition 2 and Sections 3 to 5, it is enough to check (19) at the 1026 nodes and (20). The next table gives \(\sigma\) and the results of the check in Section 7.

| \(100\beta\) | \(10^{14}\sigma\) | Largest quotient at a node | \(t\) | Quotient for (20) |
|---:|---:|---:|---:|---:|
| 3 | 15006608206 | 0.999407376 | \(11/16\) | 0.924737614 |
| 6 | 61302611266 | 0.999482139 | \(17/16\) | 0.934207284 |
| 9 | 135818769163 | 0.999494266 | \(29/33554432\) | 0.893950141 |
| 12 | 246937327313 | 0.999502745 | \(59/8388608\) | 0.889730292 |
| 15 | 397286473906 | 0.999428253 | \(9/2097152\) | 0.886248705 |
| 18 | 588751661307 | 0.999535681 | \(21/1048576\) | 0.933356256 |
| 24 | 1112447503251 | 0.999471137 | \(70\) | 0.998747003 |
| 30 | 1858884805731 | 0.999509624 | \(63\) | 0.998284435 |
| 36 | 2781316783148 | 0.999454930 | \(1/128\) | 0.995026604 |
| 41 | 3727003539169 | 0.999367825 | \(29/1024\) | 0.993542117 |
| 45 | 4588961054685 | 0.999360706 | \(9/256\) | 0.993154239 |
| 54 | 6859826882583 | 0.999293625 | \(47/256\) | 0.989485902 |
| 62 | 9231194051765 | 0.999353168 | \(37/128\) | 0.992247345 |

The third column is the largest quotient at a node of the upper bound for \(N(t)\) by the lower bound for \(E(t)\), and the fourth column is the node where it occurs. The last column is the quotient of the upper bound for the left side of (20) by the right side. The quotients are rounded up to multiples of \(10^{-9}\). Those in the third column are less than \(0.9997\) and those in the last column are less than 1. So (19) and (20) hold for all rows, and Proposition 6 follows.

## 7. The finite check

**Tables of \(V\).** For each row and each pair of the 64 ends of intervals, counted with the constants of their interval, we compute upper bounds for \(V\) at \(\varepsilon=j/48\), \(0\le j\le48\). The value at \(j=0\) is zero. For \(j\ge1\) the minimum over \(\partial\mathcal Q\) in (13) is that of four quadratic functions of \(\theta\in[0,1]\). For fixed \(\ell\in\{0,\lambda_q\}\) put \(k=\lambda_p\theta\) and
\[
 \eta_0=1-\bar q\ell,\qquad \chi_0=(1-\varepsilon)\gamma_p+G_q(\ell)+\varepsilon(\alpha_p-\beta).
\]
Then (6) gives \(\Pi=g_0-g_1\theta+g_2\theta^2/2\) with
\[
 \begin{aligned}
 g_0&=\eta_0\chi_0+\varepsilon\,\bar q\,\varphi_q(\ell),\\
 g_1&=\lambda_p\Lambda_p\big[\chi_0-\varepsilon(m-\gamma_p+\alpha_p)\big]+\varepsilon\,\eta_0\,\alpha_p-\varepsilon\,d\,\lambda_p\,\varphi_q(\ell),\\
 g_2&=\varepsilon\,\lambda_p\Lambda_p\,\alpha_p .
 \end{aligned}
\]
For fixed \(k\in\{0,\lambda_p\}\) put \(\ell=\lambda_q\theta\), \(\eta_0=1-\bar pk\) and \(\chi_0=(1-\varepsilon)\gamma_p+\alpha_q+\varepsilon(G_p(k)-\beta)\). Then
\[
 \begin{aligned}
 g_0&=\eta_0\chi_0+\varepsilon\,\bar p\,\varphi_p(k),\\
 g_1&=\lambda_q\Lambda_q\big[\chi_0-\varepsilon(m-\gamma_q+\alpha_q)\big]+\eta_0\,\alpha_q-\varepsilon\,d\,\lambda_q\,\varphi_p(k),\\
 g_2&=(2-\varepsilon)\,\lambda_q\Lambda_q\,\alpha_q .
 \end{aligned}
\]
In both cases \(g_2\ge0\). The minimum over \(\theta\) is \(g_0\) if \(g_1\le0\), it is \(g_0-g_1+g_2/2\) if \(g_1>0\) and \(g_1\ge g_2\), and otherwise it is \(g_0-g_1^2/(2g_2)\). If \(P_1,P_2\) are the denominators of the two marks in lowest terms, then \(g_0,g_1,g_2\) are integer multiples of the inverse of \(96P_1P_2\cdot10^{18}\). Each minimum is rounded down to such a multiple. The resulting upper bound for \(V\) is rounded up to a multiple of \(2^{-64}\).

**Interpolation.** By Lemma 4, successive linear interpolation in \(p\), \(q\) and \(\varepsilon\) between these values gives an upper bound for \(V\) inside each piece. Only nonnegative weights are used. The interpolation in \(\varepsilon\) is made at an upper bound for \(e^{-t\xi}\), which is allowed because \(V\) is nondecreasing in \(\varepsilon\).

**The exponential.** It is bounded by multiples of \(2^{-64}\). For \(v\ge64\) use 0 and \(2^{-64}\) as bounds for \(e^{-v}\). Otherwise put \(n=2^{32}\) and use
\[
 (1-v/n)^n\le e^{-v}\le(1+v/n)^{-n}.
\]
Round \(1-v/n\) down and \(1/(1+v/n)\) up. Then square 32 times, rounding in the same direction each time.

**The inequality at the nodes.** We integrate over \([0,H]^2\) in \(\xi,\zeta\) with \(H=2^{32}\). For \(E(t)\) the rest is dropped. The mass of the part \(\xi>H\) is
\[
 \nu(\xi>H)=\int_H^\infty\frac{\ln(1+\xi)}{\xi(1+\xi)}\,d\xi\le\int_H^\infty\frac{\ln(2\xi)}{\xi^2}\,d\xi=\frac{\ln(2H)+1}H<\frac{24}H ,
\]
since \(\ln(2H)=33\ln2\) and \(\ln2<347/500\). The latter holds because the terms of degree at most 5 in the series of \(e^{347/500}\) have a sum greater than 2. The same bound holds for \(\zeta>H\). Since \(V\le3/2\), we add \(72/H\) to the upper bound for \(N(t)\).

In \(\xi\) divide \([0,1/1024]\) and each interval \([2^j,2^{j+1}]\), \(-10\le j\le31\), into 48 equal parts. In \(\zeta\) divide \([0,1]\) and each interval \([2^j,2^{j+1}]\), \(0\le j\le31\), into 48 equal parts. These are 2064 and 1584 intervals. All the finite ends (21) of the partition are points of both grids. So each rectangle of the grid lies in one piece, and Lemma 5 applies to it. The average of the integrand over the four vertices bounds its mean above, and the value at the centre bounds the mean of the integrand of \(E(t)\) below.

1. For \(E(t)\) the weight of a rectangle is the density (16) at its centre times its area. Round this weight and its product with \(p+q\) down to multiples of \(2^{-64}\), each from its exact value. Use the lower bound for the exponential.
2. For \(N(t)\) the weight of a vertex is the density times the product, over the two axes, of half the sum of the lengths of the adjacent intervals in the same piece. A missing neighbour counts as length zero. At a common end of two pieces there is one term for each. Multiply the weight by the two coefficients of the linear interpolation in \(q\) and round each product up to a multiple of \(2^{-64}\). For fixed \(\xi\) add the products for each end of an interval in \(q\). Multiply each sum by the two coefficients of the interpolation in \(p\) and round up again. Then apply these weights to the tables of \(V\) and interpolate in \(\varepsilon\), without further rounding. The interpolation is linear in the marks \(p,q\) and not in \(\xi,\zeta\).

For item 2 the program stores the 49 values for a pair of ends as the digits of one integer in base \(2^{132}\). In units of \(2^{-64}\) each value is at most \(2\cdot2^{64}\), and so is the sum of the weights for fixed \(\xi\). The program checks both facts. Sums with these weights therefore have no carries, since \(4\cdot2^{128}<2^{132}\).

**The inequality for large \(t\).** In (20) the function \(V(1,q,\varepsilon)\) is convex in \(q\) on each interval of the partition. Use the trapezoidal rule with the two ends of each interval, and round the half lengths up to multiples of \(2^{-64}\). In \(s\) use the trapezoidal rule with step \(1/64\) and the upper bounds above for \(V\) and \(e^{-s}\). This gives an upper bound, since \(V(1,q,e^{-s})\) is convex in \(s\) as the composition of a convex nondecreasing function with \(e^{-s}\).

The quotients obtained are those of the table in Section 6. This proves Proposition 6.

## 8. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 42 rows in this order.

1. The 13 rows of Proposition 6, in the order of the tables in Section 6.
2. The 14 rows [B, (8)] with the values of \(t\) and \(\lambda\) in the second table of [B, §8].
3. The 15 rows [B, (13)] for the pair [B, (11)], with the values of \(m\) and \(x\) in the third table of [B, §8].

Items 2 and 3 keep the fourth coordinate \(L\) of each row and follow the order of [B, §8]. Only these 29 rows have \(a>0\). For them [SB, Lemma 7] needs (G+) only for regular corridors, and this is what [B] proves. The rows of item 1 have \(a=0\) and hold for all corridors, as the lemma requires.

**What the 29 rows need.** Their proofs are in [B, §§1–6]. Those of item 2 use the estimate (A) of [U, §§1–4] for a scaled past, with the certificates of [S]. Those of item 3 use the reductions of [SB, §10] and the finite check of [B, §5] with its subdivision trees. Both use the calculations at the gates in [SB, §10.3] and the bound \(\zeta(2)<329/200\). The latter holds because \(\sum_{i=1}^{200}i^{-2}+1/200<329/200\) by rational arithmetic, and \(1/200\) bounds the rest of the series by the integral test. The part of [B] on the mean of the marks is not used.

The 43 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 92910,\ 162861,\ 206303,\ 251474,\ 291957,\ 328859,\ 383445,\ 455835,\\
 505161,\ 558287,\ 594365,\ 640896,\ 691797,\ 705651,\ 709751,\ 717193,\\
 724005,\ 730168,\ 735749,\ 740810,\ 745457,\ 752060,\ 758778,\ 765569,\\
 772410,\ 779303,\ 786300,\ 793499,\ 794219,\ 796795,\ 799297,\ 801699,\\
 803991,\ 806165,\ 808208,\ 810112,\ 811865,\ 813453,\ 814864,\ 816083,\\
 817095,\ 817685,\ 818707 .
 \end{gathered} \tag{23}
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
 e_0=\frac{216128268669975133}{218727600000000000}<1 ,
\]
as the lemma requires. If \(W\) is the final value and \(\rho=0.818707\), then [SB, (36)] is
\[
 c\ \ge\ \frac{I_W+(1-e_0)W}{H+W/\rho}. \tag{24}
\]
We use lower bounds in the numerator and upper bounds in the denominator, with the enclosures of the powers and the rounding of [P, §4]. The resulting lower bound for (24), multiplied by \(10^{16}\) and rounded down, is \(3986897018363723\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B quadratics/quadrature.py
python3 -I -B quadratics/verify.py
python3 -I -B quadratics/independent/quadrature.py
python3 -I -B quadratics/independent/check.py
```

The first program makes the finite check of Section 7, with integers and fractions. It also checks (4) for all intervals, the sums \(\sigma\) and the numerical inequalities of Section 5. It stops if a value differs from the second table of Section 6. The second program computes the 42 rows, the endpoint \(e_0\) and the final quotient. It assumes the 13 new rows once the first program has checked them. For the 14 rows [B, (8)] it repeats the calculations of [B, §4].

The third program repeats the finite check in another way. It divides each block of the two axes into 52 parts and adds the points (21), which gives \(2261\times1744\) rectangles. It uses 1090 values of \(t\), with 34 parts for each doubling, and 57 values of \(\varepsilon\). It rounds to multiples of \(2^{-78}\). It recovers each of the four quadratic functions from its values at \(\theta=0,1/2,1\), at \(\varepsilon=0\) and \(\varepsilon=1\). It bounds \(e^{-v/4096}\) by its Taylor polynomials of degrees three and four for \(v<96\), and then squares 12 times. In (20) the step in \(s\) is \(1/80\). It adds separate integers and not digits of one integer. For each row it checks (19) at its own nodes, and (20).

The fourth program computes the constants (22) and the sums \(\sigma\) with the functions of the third. It integrates \(K\) of [SB, Lemma 7] directly. For the 29 rows of [B] it uses the functions of `boundary/independent/check.py`, and through it earlier functions for the powers. It confirms \(e_0\) and obtains the same values of \(\sigma\) in all 42 rows. Its sharper enclosures give \(39868970183637287572\) for the lower bound in (24) multiplied by \(10^{20}\) and rounded down.

These programs do not repeat the checks of the subdivision trees for the rows of [B] or of the certificates of [S] and [U]. They read no table of profiles. No program checks the proofs of Sections 1 to 5 beyond the finite computations named above. See `quadratics/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [S], [U] and [B]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.9.0/sharper-bounds/sharper-bounds.pdf), release 2.9.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.9.0/supplement/supplement.pdf), release 2.9.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.9.0/updates/updates.pdf), release 2.9.0.

[P] A. Perez-Valseca. [*Entry profiles and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.9.0/profiles/profiles.pdf), release 2.9.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.9.0/boundary/boundary.pdf), release 2.9.0.

[X] A. Perez-Valseca. [*The excess term and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.9.0/excess/excess.pdf), release 2.9.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
