# A mark-dependent cutoff and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [B] in release 2.7.0 gives \(c\ge0.3968372224337999\). We prove
\[
  c\ \ge\ 0.3970532136311814\ >\ 0.39705 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.39705<c<0.44320\). The proof of (1) does not use the upper bound. All decimals in inequalities are exact.

**What changes.** The proof in [B] starts with 17 rows of the growth inequality (G+) from [M]. They come from a logarithm truncated at a constant and from a bound for the mean of the two marks \(p,q\) under the density \(\mathcal D\). Here the cutoff depends on the mark. The bound for the mean is replaced by a bound for a weighted integral in which the two adjoint fields appear as factors. An identity for each field turns this integral into one against \(\Delta\), and the bound then follows from an inequality in one variable. This gives 21 rows that replace those 17. They hold for every corridor. The other rows are 18 of the 19 rows of [T] used in [B] and the 29 rows of [B] that open the gates.

Section 1 gives the identities and states the bound for the weighted integral. Section 2 derives the rows from it. Sections 3 to 5 prove the bound, which needs a finite check with integers. Section 6 evaluates (1).

## 1. Weighted identities

We use the notation of [SB, §§6–7] and call the parameters \(p,q\in(0,1)\) marks. Integrals over \(p\) and \(q\) are over \((0,1)\). Let \(P\) be a corridor in a box with sides \(A,B>0\). Regularity is not assumed. Put \(T=A+B\), \(F=\ln C(P)\) and \(I=D_{\mathrm{tot}}(P)-F\). An integral sign without limits stands for the integral over \(\mathcal R\) and over \(p,q\). Write
\[
 \begin{gathered}
 d=p+q-pq,\qquad X=(1-p)k(p),\qquad Y=(1-q)\ell(q),\\
 e_p=1-f(p),\qquad r_q=1-h(q),\qquad \Delta=1-e_p-r_q,\\
 b_p=\frac{1-p}d+\ell(q),\qquad b_q=\frac{1-q}d+k(p).
 \end{gathered}
\]
By [SB, (20) and Lemmas 4 and 5], \(X,Y,e_p,r_q,\Delta\) are in \([0,1]\) and
\[
 d\,\mathcal D=1-X-Y-d\,k\ell\in[0,1]. \tag{2}
\]
Also \(F=\int\mathcal D\) and \(I=\int\mathcal D\Delta\) by [SB, (21) and (24)].

**Lemma 1.** For each \(p\) let \(\varphi_p\) be a Lipschitz function on \([0,1/(1-p)]\) with \(\varphi_p(0)=0\) that is continuously differentiable except at one point at most. Suppose that \(\varphi_p(k)\) is measurable in \((p,k)\) and that the Lipschitz constants are at most a number \(M\) independent of \(p\). Then
\[
 \int\mathcal D\,e_p\,\varphi_p'(k(p))=\int\Delta\,b_p\,\varphi_p(k(p)). \tag{3}
\]
At the exceptional point \(\varphi_p'\) can be given any value in \([-M,M]\). The same identity holds with the axes exchanged, for \(r_q\), \(b_q\) and \(\ell(q)\).

*Proof.* Fix \(p\). On almost every vertical section the functions \(k(p)\) and \(f(p)\) are absolutely continuous by [SB, §§6.2 and 7.1]. So \(e_p\,\varphi_p(k(p))\) is absolutely continuous too. By [SB, (20) and (23)] its derivative is
\[
 \partial_y\big[e_p\,\varphi_p(k(p))\big]
  =\varphi_p(k(p))\int b_p\Delta\,dq-e_p\,\varphi_p'(k(p))\int\mathcal D\,dq
\]
almost everywhere. On the set where \(k(p)\) equals the exceptional value, \(\partial_yk(p)=0\) almost everywhere. There \(\varphi_p(k(p))\) also has derivative zero almost everywhere, so the value given to \(\varphi_p'\) does not matter. At the lower end of the section \(e_p=0\), since \(f(p)=1\), and at the upper end \(k(p)=0\). Hence the integral of the derivative over the section is zero.

Integrate over \(x\) and \(p\). The integrand on the left of (3) is at most \(M/d\) in absolute value. By (2) the one on the right is at most \(Mb_pk=M(X+d\,k\ell)/d\le M/d\). Since \(1/d\) is integrable over the marks and the box is bounded, Fubini's theorem applies. \(\square\)

**Two formulas.** Take \(\varphi_p(k)=k\) in (3) and add the identity for the other axis. Since \(e_p+r_q=1-\Delta\) and
\[
 b_pk+b_q\ell=\frac{X+Y}d+2k\ell=\frac1d+k\ell-\mathcal D ,
\]
we get, as in [M, (3)],
\[
 F-I=\int(1-\Delta)\mathcal D=\int\Delta\Big(\frac1d+k\ell-\mathcal D\Big),\qquad
 F=\int\Delta\Big(\frac1d+k\ell\Big). \tag{4}
\]
Add \(I=\int\Delta\mathcal D\) to the second expression for \(F-I\) to get the formula for \(F\).

Now fix the weight and the constants
\[
 \omega(p)=\frac{p(3-p)}2,\qquad \mu=\frac{47}{100},\qquad
 \kappa_1=\frac9{10},\qquad \kappa_2=\frac{21}{50},\qquad \kappa=\kappa_1+\kappa_2=\frac{33}{25}.
\]
We write \(\omega_p=\omega(p)\) and \(\omega_q=\omega(q)\). Both are in \((0,1)\). Consider
\[
 J=\int\mathcal D\,\big[(1-r_q)\,\omega_p+(1-e_p)\,\omega_q\big].
\]
We have \(1-r_q=\Delta+e_p\). By (3) with \(\varphi_p(k)=\omega_pk\), the first half of \(J\) is \(\int\Delta\,\omega_p(\mathcal D+b_pk)\), and \(\mathcal D+b_pk=(1-Y)/d\) by (2). With the other half,
\[
 J=\int\Delta\,\big[\omega_p(1-Y)+\omega_q(1-X)\big]\,\frac1d . \tag{5}
\]

**Proposition 2.** In every corridor in a box with \(A,B>0\),
\[
 J\ \le\ 2\mu F+\kappa\,(F-I). \tag{6}
\]

The proof is in Sections 3 to 5.

## 2. The rows

A row \((m,0,\sigma,0)\) satisfies (G+) of [SB, §10.1] if \(I\le mF+\sigma T\) for all corridors, regular or not.

**Proposition 3.** Let \(0<z\le1\) and put
\[
 \begin{aligned}
 \beta&=\frac{2(1-\mu)z}{1+(1+\kappa)z},\\
 \sigma_*&=\frac1{1+(1+\kappa)z}\sum_{j\ge2}\frac{(-z)^j}{2^j\,j!}\sum_{i=0}^{j}\binom ji\frac1{i+j}.
 \end{aligned} \tag{7}
\]
Then the row \((1-\beta,0,\sigma,0)\) satisfies (G+) for every \(\sigma\ge\sigma_*\).

*Proof.* Let \(\Sigma\) be the outer sum in (7). We will see that it is the integral of a nonnegative function, so \(\sigma_*\ge0\). If one side of the box is zero, then \(C(P)=1\) under every dilation and \(I=F=0\), so the row holds. Let \(A,B>0\).

**The cutoff.** For each \(p\) put \(w_p=z(1-\omega_p)\) and
\[
 G_p(s)=\min\big\{w_p,\,-\ln(1-s)\big\}\quad(0\le s<1),\qquad G_p(1)=w_p .
\]
Apply (3) to
\[
 \varphi_p(k)=\frac{(1-X)\,G_p(X)}{1-p},\qquad X=(1-p)k .
\]
For \(X<1-e^{-w_p}\) its derivative in \(k\) is \(1-G_p(X)\), and for \(X>1-e^{-w_p}\) it is \(-G_p(X)\). Since \(0\le G_p\le1\), the function \(\varphi_p\) has Lipschitz constant at most 1, and with either derivative at the breakpoint \(\varphi_p'(k)\le1-G_p(X)\). On the other side of (3), \(b_p\ge(1-p)/d\) and \(1-X\ge d\,\mathcal D\) give \(b_p\,\varphi_p(k)\ge\mathcal D\,G_p(X)\). Since \(e_p,\mathcal D,\Delta\ge0\), (3) gives
\[
 \int\mathcal D\,e_p(1-G_p(X))\ \ge\ \int\mathcal D\,e_p\varphi_p'(k)
 =\int\Delta\,b_p\varphi_p(k)\ \ge\ \int\mathcal D\,\Delta\,G_p(X).
\]
Since \(\Delta+e_p=1-r_q\), this says that \(\int\mathcal D\,e_p\ge\int\mathcal D\,(1-r_q)\,G_p(X)\). The same holds with the axes exchanged. Add the two inequalities and then \(zJ\). With
\[
 g_p=G_p(X)+z\omega_p,\qquad g_q=G_q(Y)+z\omega_q
\]
and \(F-I=\int\mathcal D(e_p+r_q)\) we obtain
\[
 F-I+zJ\ \ge\ \int\mathcal D\,\big[(1-r_q)\,g_p+(1-e_p)\,g_q\big].
\]
Both \(g_p\) and \(g_q\) are between \(0\) and \(z\), because \(w_p+z\omega_p=z\). So the terms with \(r_q\) and \(e_p\) subtract at most \(z\int\mathcal D(r_q+e_p)=z(F-I)\). Move this to the left side and use (6) for \(J\). Then
\[
 \big[1+(1+\kappa)z\big](F-I)+2\mu zF\ \ge\ \int\mathcal D\,(g_p+g_q). \tag{8}
\]

**Integration along the sections.** On almost every vertical section \(-\partial_yk(p)=\int\mathcal D\,dq\), and \(k(p)=0\) at the upper end. So the integral of \(\mathcal D\,g_p\) over \(q\) and the section is
\[
 \int_0^{k}\big[G_p((1-p)v)+z\omega_p\big]\,dv ,
\]
where \(k=k(p)\) is now the value at the lower end. Since \(z\omega_p=z-w_p\), this equals
\[
 zk-\int_0^k\big[w_p-G_p((1-p)v)\big]\,dv .
\]
The integrand is nonnegative and vanishes for \((1-p)v\ge1-e^{-w_p}\). Hence the last integral is at most
\[
 \frac1{1-p}\int_0^{1-e^{-w_p}}\big[w_p+\ln(1-s)\big]\,ds=\frac{w_p-1+e^{-w_p}}{1-p}.
\]
The integral of \(k(p)\) over \(p\) and over \(x\in(0,A)\) at the lower ends is \(F\), by the proof of [SB, Lemma 4]. So the vertical sections contribute at least \(zF-\Sigma A\) to (8), where
\[
 \Sigma=\int_0^1\frac{w_p-1+e^{-w_p}}{1-p}\,dp .
\]
The horizontal sections similarly contribute at least \(zF-\Sigma B\). With (8) this gives
\[
 \big[1+(1+\kappa)z\big](F-I)\ \ge\ 2(1-\mu)zF-\Sigma T ,
\]
that is, \(F-I\ge\beta F-\sigma_*T\), provided that \(\Sigma\) is the outer sum in (7).

**The series.** Put \(v=1-p\). Then \(1-\omega_p=v(1+v)/2\) and \(w_p=zv(1+v)/2\le1\). Expand \(w_p-1+e^{-w_p}\) and divide by \(v\). The series converges uniformly on \((0,1]\), and
\[
 \Sigma=\sum_{j\ge2}\frac{(-z)^j}{2^j\,j!}\int_0^1v^{j-1}(1+v)^j\,dv ,\qquad
 \int_0^1v^{j-1}(1+v)^j\,dv=\sum_{i=0}^j\binom ji\frac1{i+j}.
\]
So \(\Sigma\) is the outer sum in (7). \(\square\)

For each \(v\) the terms \(w_p^j/(j!\,v)\) are nonincreasing in \(j\), since \(w_p\le1\). So the terms of the outer sum in (7) alternate in sign and their absolute values are nonincreasing. Ending the sum at an even \(j\) gives an upper bound for \(\sigma_*\).

## 3. Reduction to one variable

We now prove Proposition 2, assuming Lemma 4 below. Write \(\kappa(F-I)\) as \(\kappa_1\) times the first integral for \(F-I\) in (4) plus \(\kappa_2\) times the second. Use the last formula in (4) for \(2\mu F\), and (5) for \(J\). Put \(\eta=d\,\mathcal D\). Then \(J-2\mu F-\kappa(F-I)\) is the integral of \(1/d\) times
\[
 \begin{aligned}
 &\Delta\big[\omega_p+\omega_q-(2\mu+\kappa_2)-\omega_pY-\omega_qX-(2\mu+\kappa_2)\,d\,k\ell+\kappa_2\eta\big]\\
 &\qquad-\kappa_1(1-\Delta)\,\eta .
 \end{aligned}
\]
Here \(2\mu+\kappa_2=34/25\), which is greater than \(\omega_p\) and \(\omega_q\), and \(X+Y+d\,k\ell=1-\eta\) by (2). So the three terms with \(Y\), \(X\) and \(d\,k\ell\) subtract at least \((1-\eta)\min(\omega_p,\omega_q)\). The resulting upper bound is affine in \(\eta\in[0,1]\), and it is at most the larger of its values at \(\eta=0\) and \(\eta=1\). These are
\[
 \Delta\max(\omega_p,\omega_q)-\frac{34}{25}\Delta\qquad\text{and}\qquad
 \Delta(\omega_p+\omega_q+\kappa)-\kappa_1-\frac{34}{25}\Delta .
\]
For \(0\le\delta\le1\) put
\[
 \Psi(\delta)=\max\big\{\delta\omega_p,\ \delta\omega_q,\ \delta(\omega_p+\omega_q+\kappa)-\kappa_1\big\}.
\]
We have shown that
\[
 J-2\mu F-\kappa(F-I)\ \le\ \int\Big[\Psi(\Delta)-\frac{34}{25}\Delta\Big]\frac1d . \tag{9}
\]

Almost every point of \(\mathcal R\) is interior to a rectangle of [SB, §6]. Fix such a point. In [SB, (22)] put \(t=|S|\). Ties have probability zero. Thus \(\Delta\), as a function of \(p,q\), is a mixture of the functions \(e^{-t(1/p-1)}\) for \(S<0\) and \(e^{-t(1/q-1)}\) for \(S>0\). The mixing measures do not depend on \(p,q\). Their masses are at most \(1-P_0\) and \(P_0\), respectively, by the proof of [SB, Lemma 5]. Add the zero function with the remaining mass, so that the total mass is one.

For given \(p,q\) the function \(\Psi(\delta)-\frac{34}{25}\delta\) is convex in \(\delta\) and vanishes at \(\delta=0\). By Jensen's inequality its value at \(\Delta\) is at most the average of its values at the functions of the mixture. Divide by \(d\) and integrate over the marks. All the functions are bounded by a constant times \(1/d\), so the order of integration can be exchanged. By the symmetry in \(p,q\) it is therefore enough that for every \(t\ge0\) the integral over the marks is nonpositive when \(\Delta\) is replaced by \(e^{-t(1/p-1)}\). This is the next lemma, and it completes the proof of Proposition 2.

**Lemma 4.** For \(t\ge0\) and \(\varepsilon=e^{-t(1/p-1)}\) put
\[
 N(t)=\iint\max\big\{\varepsilon\omega_p,\ \varepsilon\omega_q,\ \varepsilon(\omega_p+\omega_q+\kappa)-\kappa_1\big\}\frac{dp\,dq}d,\qquad
 E(t)=\iint\varepsilon\,\frac{dp\,dq}d .
\]
Then
\[
 N(t)\ \le\ \frac{34}{25}\,E(t)\qquad(t\ge0). \tag{10}
\]

The integrand of \(N(t)\) is between \(0\) and \((2+\kappa_2)/d\). Both functions are finite, nonincreasing and continuous in \(t\). Section 5 checks the stronger inequality
\[
 N(t)\ \le\ \frac{1359}{1000}\,E(t) \tag{11}
\]
at 650 values of \(t\). They are \(0\) and the points that divide each interval \([2^j,2^{j+1}]\), \(-19\le j\le7\), into 24 equal parts. Section 4 shows that this implies (10) for \(0\le t\le256\), and proves (10) for \(t\ge256\).

## 4. The ends and the interpolation

We use the variables \(\xi=1/p-1\) and \(\zeta=1/q-1\), which are in \((0,\infty)\). They give \(\varepsilon=e^{-t\xi}\) and
\[
 \frac{dp\,dq}d=d\nu:=\frac{d\xi\,d\zeta}{(1+\xi)(1+\zeta)(1+\xi+\zeta)},\qquad
 \omega_p=\frac{2+3\xi}{2(1+\xi)^2}. \tag{12}
\]

**Small values.** Let \(0\le t\le u=2^{-19}\). We have \(\int dq/d=-\ln p/(1-p)\ge1\), so \(E(0)\ge1\). In \(E(0)-E(t)\) bound \(1-\varepsilon\) by 1 for \(p\le u\) and by \(u(1-p)/p\) for \(p\ge u\). This gives
\[
 E(0)-E(t)\ \le\ \frac{u(1-\ln u)}{1-u}+\frac u2(\ln u)^2\ <\ \frac1{3000}.
\]
The last inequality uses \(-\ln u=19\ln2<133/10\), which holds because the first four terms of the series of \(e^{7/10}\) already exceed 2. So \(E(t)\ge\frac{2999}{3000}E(0)\). By (11) at 0,
\[
 N(t)\le N(0)\le\frac{1359}{1000}\cdot\frac{3000}{2999}\,E(t)<\frac{34}{25}\,E(t).
\]

**Between two nodes.** Let \(t_0<t_1\) be consecutive positive nodes. Then \(t_1-t_0\le t_0/24\). The function \(N\) is convex in \(t\), since its integrand is a maximum of convex functions. So on \([t_0,t_1]\) it is at most its linear interpolation, and by (11) at both nodes this is at most \(\frac{1359}{1000}\) times the linear interpolation \(\overline E\) of \(E\). The second derivative \(E''(t)=\int\xi^2e^{-t\xi}\,d\nu\) is nonincreasing. The error of linear interpolation then gives
\[
 0\le\overline E(t)-E(t)\le\frac{(t_1-t_0)^2}8\int\xi^2e^{-t_0\xi}\,d\nu .
\]
Let \(\psi(\xi)\) be the density of \(\nu\) integrated over \(\zeta\). It is nonincreasing. If \(\xi\) is exponential with rate \(t_0\), the covariance of \(\psi(\xi)\) and \(\xi^2\) is nonpositive. To see this take two independent copies \(\xi,\xi'\) and note that \((\psi(\xi)-\psi(\xi'))(\xi^2-\xi'^2)\le0\). The mean of \(\xi^2\) is \(2/t_0^2\). Therefore
\[
 \int\xi^2e^{-t_0\xi}\,d\nu\le\frac2{t_0^2}\,E(t_0).
\]
Also \(tE(t)=\int_0^\infty\psi(v/t)\,e^{-v}\,dv\) is nondecreasing in \(t\), so \(E(t_0)\le\frac{t}{t_0}E(t)\le\frac{25}{24}E(t)\). Together these bounds give
\[
 N(t)\le\frac{1359}{1000}\Big(1+\frac{25}{4\cdot24^3}\Big)E(t)<\frac{34}{25}\,E(t)\qquad(t_0\le t\le t_1).
\]

**Large values.** Let \(t\ge256\). In the variables \(\xi,q\) the measure \(\nu\) has density \(1/[(1+\xi)(1+q\xi)]\). It is at most 1 and at least \((1+\xi)^{-2}\ge1-2\xi\). Hence
\[
 tE(t)\ge t\int_0^\infty e^{-t\xi}(1-2\xi)\,d\xi=1-\frac2t\ge\frac{254}{256}.
\]
In \(N(t)\) bound the density and \(\omega_p\) by 1, and put \(v=t\xi\). Since \(\omega_q\le1\), the maximum becomes at most \(e^{-v}+[e^{-v}(\omega_q+\kappa)-\kappa_1]_+\). The positive part vanishes from \(v=\ln((\omega_q+\kappa)/\kappa_1)\) on. Integration over \(v\) gives
\[
 tN(t)\ \le\ 1+\int_0^1\Big[\omega_q+\kappa_2-\kappa_1\ln\frac{\omega_q+\kappa}{\kappa_1}\Big]\,dq . \tag{13}
\]
The integrand is increasing in \(\omega_q\), and \(\omega_q\) is increasing in \(q\). So the sum over the right ends of 256 equal parts of \([0,1]\) is an upper bound for the integral. For the logarithm use the lower bound \(2\sum y^i/i\) over odd \(i\) from 1 to 15, with \(y=(\omega_q+\kappa_2)/(\omega_q+\kappa+\kappa_1)\). The resulting bound for (13), divided by \(254/256\) and rounded up to a multiple of \(10^{-9}\), is \(1.351940557\). This is less than \(34/25=1.36\) and proves (10) for \(t\ge256\).

## 5. The finite check

At each of the 650 values of \(t\) we need an upper bound for \(N(t)\) and a lower bound for \(E(t)\).

**Convexity.** The function \(\omega_p\) of \(\xi\) in (12) is positive and decreasing on \([0,\infty)\). It is convex, with second derivative \(3\xi/(1+\xi)^4\). The same holds for \(\omega_q\) and \(\zeta\). A product of two nonnegative, nonincreasing and convex functions of one variable has the same properties. For convexity, note that both factors change in the same direction, so the product of their linear interpolations between two points is at most the interpolation of the product.

Fix one of the variables \(\xi,\zeta\) and \(t\). As functions of the other variable, \(\varepsilon\omega_p\), \(\varepsilon\omega_q\) and \(\varepsilon(\omega_p+\omega_q+\kappa)\) are nonnegative, nonincreasing and convex. Subtract \(\kappa_1\) from the third and take the maximum of the three functions. The result is again nonincreasing and convex, and it is nonnegative because of the first two. The density of \(\nu\) is a product of factors of the same kind. So the integrands of \(N(t)\) and \(E(t)\) with respect to \(d\xi\,d\zeta\) are convex in \(\xi\) and in \(\zeta\) separately. Applying the one-dimensional bounds first in one variable and then in the other, we see that on any rectangle the average of the four vertices then bounds the mean of the integrand above, and the value at the centre bounds it below.

**A bounded domain.** We integrate over \([0,H]^2\) with \(H=2^{32}\). For \(E(t)\) the rest is dropped. The mass of the part \(\xi>H\) is
\[
 \nu(\xi>H)=\int_H^\infty\frac{\ln(1+\xi)}{\xi(1+\xi)}\,d\xi\le\int_H^\infty\frac{\ln(2\xi)}{\xi^2}\,d\xi=\frac{\ln(2H)+1}H<\frac{24.1}H ,
\]
since \(\ln(2H)=33\ln 2<23.1\). The same holds for \(\zeta>H\). The first two terms of the maximum in \(N(t)\) are at most 1 and the third is at most \(2+\kappa-\kappa_1=2+\kappa_2\). Thus the two tails together cost at most \(48.2(2+\kappa_2)/H<120/H\). So we add \(120/H\) to the upper bound for \(N(t)\).

**The grid.** In \(\xi\) divide \([0,1/256]\) and each interval \([v,2v]\) with \(v=2^{-8},2^{-7},\dots,2^{31}\) into 32 equal parts. In \(\zeta\) divide \([0,1]\) and each interval \([v,2v]\) with \(v=2^j\) for \(j=0,\dots,31\) into 32 equal parts. These are 1312 and 1056 intervals. The grid points are multiples of \(2^{-14}\).

**Rounding.** The values of \(\omega\), \(\varepsilon\) and the weights of the grid are bounded by multiples of \(2^{-80}\) as follows. The programs then add the terms exactly.

1. The weight of a vertex is the density in (12) times the product, over the two axes, of half the sum of the lengths of the adjacent intervals. A missing neighbour counts as length zero. Round it up. The weight of a centre is the density times the area of the rectangle, rounded down.
2. For \(N(t)\) round \(\omega_p\) and \(\omega_q\) up.
3. If \(t\xi\ge80\), use \(2^{-80}\) as the upper bound for \(e^{-t\xi}\) and 0 as the lower bound. Otherwise put \(n=2^{36}\) and use
\[
 (1-t\xi/n)^n\le e^{-t\xi}\le(1+t\xi/n)^{-n}.
\]
Round \(1-t\xi/n\) down and \(1/(1+t\xi/n)\) up. Then square 36 times, rounding in the same direction each time.

The largest quotient of the upper bound for \(N(t)\) by the lower bound for \(E(t)\), rounded up to a multiple of \(10^{-9}\), is \(1.357136926\). It occurs at \(t=1/32\). At the last node \(t=256\) the same rounding gives \(1.340818184\). Since the largest one is less than \(1.359\), (11) holds at all 650 nodes. This proves Lemma 4 and Proposition 2.

## 6. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 68 rows in this order.

1. The 21 rows of Proposition 3 for \(j=1,\dots,21\) with
\[
 \beta_j=\frac j{100},\qquad z_j=\frac{\beta_j}{2(1-\mu)-(1+\kappa)\beta_j}=\frac{25j}{2650-58j},\qquad 0<z_j\le\frac{525}{1432}. \tag{14}
\]
End the outer sum in (7) at \(j=18\) and round the result up to a multiple of \(10^{-14}\). The values \(\sigma_j\) are in the table below.
2. The rows in positions 2 to 19 of the table in [T, §4], in that order. They are the rows [T, (12)] with \(\nu=3,2\) for row 70, \(\nu=12,10,8,6,5\) for row 55, \(\nu=12,10,8,6,5,4,3\) for row 40 and \(\nu=16,12,10,8\) for row 25.
3. The 14 rows [B, (8)] with the values of \(t\) and \(\lambda\) in the second table of [B, §8].
4. The 15 rows [B, (13)] for the pair [B, (11)], with the values of \(m\) and \(x\) in the third table of [B, §8].

Items 3 and 4 keep the fourth coordinate \(L\) of each row and follow the order of [B, §8]. Only these 29 rows have \(a>0\). For them [SB, Lemma 7] needs (G+) only for regular corridors, and this is what [B] proves. The rows of items 1 and 2 have \(a=0\) and hold for all corridors, as the lemma requires.

| \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 1607925156 | 8 | 119882003119 | 15 | 504636273657 |
| 2 | 6564519463 | 9 | 155385889848 | 16 | 590809876970 |
| 3 | 15081591385 | 10 | 196576080349 | 17 | 686878495432 |
| 4 | 27389162716 | 11 | 243884488572 | 18 | 793753140257 |
| 5 | 43737465134 | 12 | 297787777618 | 19 | 912459666088 |
| 6 | 64399204654 | 13 | 358813289845 | 20 | 1044157356888 |
| 7 | 89672136782 | 14 | 427545942106 | 21 | 1190161218728 |

The 69 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 52563,\ 92228,\ 120837,\ 145170,\ 167213,\ 187873,\ 207656,\ 226890,\\
 245805,\ 264582,\ 283358,\ 302248,\ 321348,\ 340778,\ 360608,\ 380947,\\
 401876,\ 423495,\ 445904,\ 469212,\ 493541,\ 508765,\ 519675,\ 551583,\\
 570874,\ 584314,\ 598545,\ 610632,\ 615866,\ 626639,\ 640520,\ 652944,\\
 662388,\ 670279,\ 679435,\ 680574,\ 687511,\ 702516,\ 704453,\ 709280,\\
 712367,\ 719742,\ 726497,\ 732607,\ 738142,\ 743162,\ 747771,\ 754321,\\
 760987,\ 767728,\ 774519,\ 781363,\ 788311,\ 795460,\ 796175,\ 798733,\\
 801219,\ 803605,\ 805882,\ 808041,\ 810072,\ 811963,\ 813704,\ 815282,\\
 816685,\ 817896,\ 818902,\ 819488,\ 820504 .
 \end{gathered} \tag{15}
\]
The first is \(d_0\). Start with \(u=W=d_0\), \(I_W=d_0^2/3\) and \(H=0\). For the row used between consecutive values \(l<r\), put \(R=(r/l)^m\). With \(W\) at the start of the interval,
\[
 \begin{aligned}
  \Delta u&=(1+a)(r-l), &\qquad \Delta I_W&=(1+a)Wl\,\frac{(r/l)^2R-1}{2+m},\\
  \Delta H&=\frac{\sigma W(R-1)}{ml\ln2}, &\qquad W_{\mathrm{new}}&=W(r/l)R .
 \end{aligned}
\]
In this section \(u\), \(H\) and \(\Delta\) have these meanings and not those of Sections 1 to 5. The final value of \(u\) is
\[
 e_0=\frac{308780633120584811}{312468000000000000}<1 ,
\]
as the lemma requires. If \(W\) is the final value and \(\rho=0.820504\), then [SB, (36)] is
\[
 c\ \ge\ \frac{I_W+(1-e_0)W}{H+W/\rho}. \tag{16}
\]
We use lower bounds in the numerator and upper bounds in the denominator, with the enclosures of the powers and the rounding of [P, §4]. The resulting lower bound for (16), multiplied by \(10^{16}\) and rounded down, is \(3970532136311814\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B marks/quadrature.py
python3 -I -B marks/verify.py
python3 -I -B marks/independent/quadrature.py
python3 -I -B marks/independent/check.py
```

The first program checks the numerical inequalities of Section 4 and makes the finite check of Section 5, with integers and fractions. The second computes the 68 rows, the endpoint \(e_0\) and the final quotient. For the rows of [T] and the powers it uses the functions of `logarithm/verify.py`, and for the rows of [B] those of `boundary/verify.py`.

The third program repeats Sections 4 and 5 on other grids. It divides each doubling of \(t\) into 25 parts and each doubling of \(\xi\) and \(\zeta\) into 36, which gives 677 nodes and \(1476\times1188\) rectangles. It rounds to multiples of \(2^{-92}\). It bounds \(e^{-t\xi/4096}\) by its Taylor polynomials of degrees three and four, and then squares 12 times. The bounds for \(t\xi\ge96\) are 0 and \(2^{-92}\). Rounded up to nine places, the maximum is \(1.357020848\) at \(t=49/1600\) and the quotient at \(t=256\) is \(1.340630986\). For large \(t\) it uses 512 parts in (13) and obtains \(1.351455996\).

The fourth program computes the partial sums of \(\Sigma\) by integrating exact polynomials in \(v\). With the sums that end at \(j=24\) and \(j=25\) as upper and lower bounds, it confirms the 21 numerators of the table. It integrates \(K\) of [SB, Lemma 7] directly. For the other rows and the powers it uses the functions of `boundary/independent/check.py` and `logarithm/independent/check.py`. It confirms \(e_0\) and obtains the same values of \(\sigma\) in all 68 rows. Its sharper enclosures give \(39705321363118230788\) for the lower bound in (16) multiplied by \(10^{20}\) and rounded down.

These programs do not repeat the checks of the tables for the rows of [T] or of the subdivision trees for the rows of [B]. The new rows replace the mean estimate and its application in [M, §§1–4] and [B, §7]. We retain the elementary bound \(\zeta(2)<329/200\) of [M, §2] used in [B, §1]. Indeed \(\sum_{i=1}^{200}i^{-2}+1/200<329/200\) by rational arithmetic, and the integral test bounds the tail by \(1/200\). No program checks the proofs of Sections 1 to 5 beyond the finite computations named above. See `marks/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [SB], [S], [U], [T] and [B]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.7.0/sharper-bounds/sharper-bounds.pdf), release 2.7.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.7.0/supplement/supplement.pdf), release 2.7.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.7.0/updates/updates.pdf), release 2.7.0.

[P] A. Perez-Valseca. [*Entry profiles and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.7.0/profiles/profiles.pdf), release 2.7.0.

[T] A. Perez-Valseca. [*A truncated logarithm and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.7.0/logarithm/logarithm.pdf), release 2.7.0.

[M] A. Perez-Valseca. [*The mean mark and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.7.0/mean/mean.pdf), release 2.7.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.7.0/boundary/boundary.pdf), release 2.7.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
