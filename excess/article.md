# The excess term and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [C] in release 2.8.0 gives \(c\ge0.3970532136311814\). We prove
\[
  c\ \ge\ 0.3972461239671347\ >\ 0.39724 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.39724<c<0.44320\). The proof of (1) does not use the upper bound. All decimals in inequalities are exact.

**What changes.** The proof in [C] starts with 21 rows of the growth inequality (G+). They come from a weighted identity, applied to a logarithm that is truncated at a cutoff depending on the mark. The derivative of the function used there drops at the cutoff, and that proof discards the difference. Here we add a term proportional to the excess of \(X\) above the cutoff to keep the derivative continuous. The identity then gives an additional nonnegative term. We use it to lower the constant \(\kappa\) from \(33/25\) to \(4/5\), at the cost of a constant \(\mu\) that grows slowly with the parameter \(z\) of the row. This gives 25 rows that replace the 21 rows of [C]. They hold for every corridor. The other rows are 16 of the 18 rows of [T] used in [C] and the 29 rows of [B] that open the gates. The table `row70.json` is no longer used.

Section 1 recalls what we need from [C] and states the new rows. Section 2 derives them from an inequality for each corridor. Section 3 reduces it to an inequality in one variable for three values of \(z\). Section 4 proves the convexity needed for the numerical integration. Sections 5 and 6 treat the ends, the interpolation and the finite check, and Section 7 evaluates (1).

## 1. Notation and the new rows

We use the notation of [C, §1], which is that of [SB, §§6–7]. The marks are \(p,q\in(0,1)\), and integrals over \(p\) and \(q\) are over \((0,1)\). Let \(P\) be a corridor in a box with sides \(A,B>0\). Regularity is not assumed. Put \(T=A+B\), \(F=\ln C(P)\) and \(I=D_{\mathrm{tot}}(P)-F\). An integral sign without limits stands for the integral over \(\mathcal R\) and over \(p,q\). Write
\[
 \begin{gathered}
 d=p+q-pq,\qquad X=(1-p)k(p),\qquad Y=(1-q)\ell(q),\\
 e_p=1-f(p),\qquad r_q=1-h(q),\qquad \Delta=1-e_p-r_q,\\
 b_p=\frac{1-p}d+\ell(q),\qquad b_q=\frac{1-q}d+k(p),\qquad
 \omega_p=\omega(p)=\frac{p(3-p)}2,\qquad \omega_q=\omega(q).
 \end{gathered}
\]
The numbers \(X,Y,e_p,r_q,\Delta\) are in \([0,1]\), and \(\omega_p,\omega_q\) are in \((0,1)\). Also \(F=\int\mathcal D\), \(I=\int\mathcal D\Delta\) and
\[
 d\,\mathcal D=1-X-Y-d\,k\ell\in[0,1]. \tag{2}
\]

**The identity.** Let \(\varphi_p\) be a function as in [C, Lemma 1]. In particular \(\varphi_p(0)=0\), and \(\varphi_p\) has a Lipschitz constant independent of \(p\). Then
\[
 \int\mathcal D\,e_p\,\varphi_p'(k(p))=\int\Delta\,b_p\,\varphi_p(k(p)), \tag{3}
\]
and the same holds with the axes exchanged, for \(r_q\), \(b_q\) and \(\ell(q)\). Two consequences are [C, (4) and (5)],
\[
 F-I=\int(1-\Delta)\mathcal D,\qquad F=\int\Delta\Big(\frac1d+k\ell\Big), \tag{4}
\]
\[
 J:=\int\mathcal D\,\big[(1-r_q)\,\omega_p+(1-e_p)\,\omega_q\big]
  =\int\Delta\,\big[\omega_p(1-Y)+\omega_q(1-X)\big]\,\frac1d . \tag{5}
\]

**The constants.** For \(0\le z\le1/2\) put
\[
 \kappa=\frac45,\qquad
 \mu(z)=\max\Big\{\frac{47}{100}+\frac{2z}{125},\ \frac{231}{500}+\frac{6z}{125}\Big\}. \tag{6}
\]
The two expressions agree at \(z=1/4\). So \(\mu\) is affine on \([0,1/4]\) and on \([1/4,1/2]\), with
\[
 \mu(0)=\frac{47}{100},\qquad \mu(1/4)=\frac{237}{500},\qquad \mu(1/2)=\frac{243}{500}.
\]

A row \((m,0,\sigma,0)\) satisfies (G+) of [SB, §10.1] if \(I\le mF+\sigma T\) for all corridors, regular or not.

**Proposition 1.** Let \(0<z\le1/2\) and put
\[
 \begin{aligned}
 \beta&=\frac{2(1-\mu(z))z}{1+(1+\kappa)z},\\
 \sigma_*&=\frac1{1+(1+\kappa)z}\sum_{n\ge2}\frac{(-z)^n}{2^n\,n!}\sum_{i=0}^{n}\binom ni\frac1{i+n}.
 \end{aligned} \tag{7}
\]
Then the row \((1-\beta,0,\sigma,0)\) satisfies (G+) for every \(\sigma\ge\sigma_*\).

These are the formulas of [C, Proposition 3] with the new \(\kappa\) and \(\mu\).

## 2. The excess above the cutoff

Let \(A,B>0\) and \(0<z\le1/2\). For each \(p\) put
\[
 w_p=z(1-\omega_p),\qquad a_p=1-e^{-w_p},\qquad
 G_p(s)=\min\big\{w_p,\,-\ln(1-s)\big\}\quad(0\le s<1),
\]
and \(G_p(1)=w_p\). The cutoff is at \(s=a_p\). In [C] the function \((1-X)\,G_p(X)/(1-p)\) was used in (3). Now take
\[
 \varphi_p(k)=\frac{(1-X)\,G_p(X)+(X-a_p)_+}{1-p},\qquad X=(1-p)k . \tag{8}
\]
For \(X<a_p\) its derivative in \(k\) is \(1+\ln(1-X)=1-G_p(X)\). For \(X>a_p\) it is \(-w_p+1=1-G_p(X)\). The two formulas agree at \(X=a_p\), so \(\varphi_p\) is continuously differentiable on \([0,1/(1-p)]\) and
\[
 \varphi_p(0)=0,\qquad \varphi_p'(k)=1-G_p(X)\in[0,1].
\]
Thus (3) applies.

**Lemma 2.** We have
\[
 b_p\,\varphi_p(k)\ \ge\ \mathcal D\,G_p(X)+\frac1d\big[(X-a_p)_++d\,k\ell\big].
\]

*Proof.* Use \(d\,b_p=1-p+d\ell\), the formula (2), \(Y=(1-q)\ell\) and \(d\,k\ell=d\ell X/(1-p)\). In \(d\,(b_p\varphi_p-\mathcal D\,G_p)\) the coefficient of \(\ell\,G_p\) is
\[
 (1-q)+\frac{dX}{1-p}+\frac{d(1-X)}{1-p}=\frac{(1-p)(1-q)+d}{1-p}=\frac1{1-p}.
\]
Hence
\[
 d\,(b_p\varphi_p-\mathcal D\,G_p)=(X-a_p)_++\frac{\ell}{1-p}\big[G_p(X)+d\,(X-a_p)_+\big].
\]
Since \(-\ln(1-X)\ge X\) and \(w_p\ge a_p\), we have \(G_p(X)\ge\min(X,a_p)\). As \(0<d\le1\), the last bracket is at least \(d\min(X,a_p)+d(X-a_p)_+=dX\), and \(\ell\,dX/(1-p)=d\,k\ell\). \(\square\)

Put
\[
 V=\int\Delta\,\big[(X-a_p)_++(Y-a_q)_++2d\,k\ell\big]\,\frac1d\ \ge0 .
\]
By (3) with (8) and Lemma 2, \(\int\mathcal D\,e_p(1-G_p(X))\) is at least the integral of \(\Delta\,\mathcal D\,G_p(X)\) plus the terms with \(X\) and one of the two terms \(d\,k\ell\) of \(V\). Move the terms with \(G_p\) to one side, using \(\Delta+e_p=1-r_q\). Then add the corresponding inequality for the other axis. Since \(F-I=\int\mathcal D(e_p+r_q)\), this gives
\[
 F-I\ \ge\ \int\mathcal D\,\big[(1-r_q)\,G_p(X)+(1-e_p)\,G_q(Y)\big]+V . \tag{9}
\]

**Proposition 3.** In every corridor in a box with \(A,B>0\), and for \(0<z\le1/2\),
\[
 J-\frac Vz\ \le\ 2\mu(z)F+\kappa\,(F-I). \tag{10}
\]

The proof is in Sections 3 to 6.

*Proof of Proposition 1 from Proposition 3.* The number \(\sigma_*\) is nonnegative by the proof of [C, Proposition 3]. If one side of the box is zero, then \(C(P)=1\) under every dilation and \(I=F=0\), so the row holds. Let \(A,B>0\). Put
\[
 g_p=G_p(X)+z\omega_p,\qquad g_q=G_q(Y)+z\omega_q .
\]
Both are between \(0\) and \(z\), because \(w_p+z\omega_p=z\). Add \(zJ\) to (9). The terms with \(r_q\) and \(e_p\) subtract at most \(z\int\mathcal D(r_q+e_p)=z(F-I)\), so
\[
 (1+z)(F-I)+zJ-V\ \ge\ \int\mathcal D\,(g_p+g_q).
\]
By (10), \(zJ-V\le2\mu(z)zF+\kappa z(F-I)\). Therefore
\[
 \big[1+(1+\kappa)z\big](F-I)+2\mu(z)zF\ \ge\ \int\mathcal D\,(g_p+g_q). \tag{11}
\]
This is [C, (8)] with the new constants. The functions \(g_p,g_q\) are the same as there. The integration along the sections in [C, §2] does not involve \(\kappa\) or \(\mu\). It gives
\[
 \int\mathcal D\,(g_p+g_q)\ \ge\ 2zF-\Sigma T,\qquad
 \Sigma=\int_0^1\frac{w_p-1+e^{-w_p}}{1-p}\,dp ,
\]
and \(\Sigma\) is the outer sum in (7). With (11) we get \([1+(1+\kappa)z](F-I)\ge2(1-\mu(z))zF-\Sigma T\), that is, \(F-I\ge\beta F-\sigma_*T\). \(\square\)

As in [C, §2], the terms of the outer sum in (7) alternate in sign and their absolute values are nonincreasing. Ending the sum at an even \(n\) gives an upper bound for \(\sigma_*\).

## 3. Reduction to one variable

**A local bound.** Fix a point of \(\mathcal R\) and marks \(p,q\), and write \(u=\omega_p\), \(v=\omega_q\), \(\mu=\mu(z)\) and \(\eta=d\,\mathcal D\). By (4) and (5), \(J-V/z-2\mu F-\kappa(F-I)\) is the integral of \(1/d\) times
\[
 \begin{aligned}
 &\Delta\big[u+v-2\mu-vX-uY-2\mu\,d\,k\ell\big]\\
 &\qquad-\frac\Delta z\big[(X-a_p)_++(Y-a_q)_++2d\,k\ell\big]-\kappa(1-\Delta)\,\eta .
 \end{aligned}
\]
For \(0\le\delta\le1\) put \(\gamma(\delta)=\min\{\delta,\kappa(1-\delta)\}\). Since \(\eta\ge0\), we get an upper bound if we replace \(\kappa(1-\Delta)\) by \(\gamma=\gamma(\Delta)\) in the last term. Then use \(\eta=1-X-Y-d\,k\ell\). The coefficient of \(d\,k\ell\) becomes \(\gamma-2\mu\Delta-2\Delta/z\), which is not positive because \(\gamma\le\Delta\) and \(z\le1\). The terms with \(X\) are
\[
 (\gamma-\Delta v)X-\frac\Delta z(X-a_p)_+\ \le\ a_p\,(\gamma-\Delta v)_+\ \le\ z(1-u)(\gamma-\Delta v)_+ .
\]
Indeed the slope in \(X\) beyond \(a_p\) is at most \(\Delta-\Delta/z\le0\), and \(a_p\le w_p=z(1-u)\). Similarly the terms with \(Y\) are at most \(z(1-v)(\gamma-\Delta u)_+\). For \(\delta,u,v\in[0,1]\) define
\[
 \begin{aligned}
 \Theta_z(\delta,u,v)={}&\delta(u+v+1-2z)-\gamma(\delta)\\
  &+z\big[(1-u)(\gamma(\delta)-\delta v)_++(1-v)(\gamma(\delta)-\delta u)_+\big].
 \end{aligned} \tag{12}
\]
We have shown that
\[
 J-\frac Vz-2\mu F-\kappa(F-I)\ \le\ \int\big[\Theta_z(\Delta,\omega_p,\omega_q)-(2\mu+1-2z)\Delta\big]\frac1d . \tag{13}
\]
We use \(\Theta_z\ge0\) for the product in Section 4, the density bound in Section 5 and rounding up in Section 6.

**Properties in \(\delta\).** Let \(0\le z\le1/2\) and fix \(u,v\in[0,1]\). If \(\gamma\) is regarded as an independent variable in \([0,1]\), the right side of (12) is convex in \((\delta,\gamma)\). It is nonincreasing in \(\gamma\), since the slope is at most \(-1+z(2-u-v)\le0\). The function \(\gamma(\delta)\) is concave. So \(\Theta_z\) is convex in \(\delta\). For \(\delta\le\kappa/(1+\kappa)=4/9\) we have \(\gamma(\delta)=\delta\) and
\[
 \Theta_z(\delta,u,v)=\delta\big[(1-2z)(u+v)+2zuv\big]. \tag{14}
\]
Thus \(\Theta_z\) vanishes at \(\delta=0\) and has a nonnegative slope there. By convexity it is nonnegative and nondecreasing in \(\delta\) on \([0,1]\).

**The mixture.** By the argument of [C, §3], at almost every point of \(\mathcal R\) the function \(\Delta\) of \(p,q\) is an average of functions \(e^{-t(1/p-1)}\) and \(e^{-t(1/q-1)}\), \(t\ge0\), and the zero function. The weights do not depend on \(p,q\), and their total is one. The integrand in (13) is \(1/d\) times a convex function of \(\Delta\) that vanishes at \(\Delta=0\). It is bounded by a constant times \(1/d\). By Jensen's inequality, Fubini's theorem and the symmetry of \(\Theta_z\) in \(u,v\), it is enough to prove that the integral over the marks is nonpositive when \(\Delta\) is replaced by \(e^{-t(1/p-1)}\), for every \(t\ge0\). So Proposition 3 follows from the next lemma.

**Lemma 4.** For \(0\le z\le1/2\), \(t\ge0\) and \(\varepsilon=e^{-t(1/p-1)}\) put
\[
 N_z(t)=\iint\Theta_z(\varepsilon,\omega_p,\omega_q)\,\frac{dp\,dq}d,\qquad
 E(t)=\iint\varepsilon\,\frac{dp\,dq}d .
\]
Then
\[
 N_z(t)\ \le\ \big(2\mu(z)+1-2z\big)\,E(t)\qquad(t\ge0). \tag{15}
\]

**Three values of \(z\).** By (12), \(\Theta_z\) is affine in \(z\), and so is \(N_z(t)\). By (6) the right side of (15) is affine in \(z\) on \([0,1/4]\) and on \([1/4,1/2]\). So it is enough to prove (15) for \(z=0\), \(1/4\) and \(1/2\). The value \(z=0\) is used only here, since (10) is stated for \(z>0\). At these values the factor \(2\mu(z)+1-2z\) is
\[
 \frac{1940}{1000},\qquad \frac{1448}{1000},\qquad \frac{972}{1000}.
\]
Section 6 checks at 814 values of \(t\) that
\[
 N_z(t)\le c_z\,E(t),\qquad c_0=\frac{1939}{1000},\quad c_{1/4}=\frac{1447}{1000},\quad c_{1/2}=\frac{971}{1000}. \tag{16}
\]
These values of \(t\) are \(0\) and the points that divide each interval \([2^j,2^{j+1}]\), \(-19\le j\le9\), into 28 equal parts. Section 5 shows that this implies (15) for \(0\le t\le1024\), and proves (15) for \(t\ge1024\).

## 4. Convexity in each variable

We need that the integrand of \(N_z(t)\) is convex in each of the variables \(\xi=1/p-1\) and \(\zeta=1/q-1\). In \(\xi\) both \(\varepsilon\) and \(\omega_p\) vary, so convexity of \(\Theta_z\) in each argument is not enough. We also need the sign of a mixed difference.

**Lemma 5.** Let \(0\le z\le1/2\) and \(\delta,u,v\in[0,1]\).

1. \(\Theta_z\) is convex and nondecreasing in each of its three arguments, and \(0\le\Theta_z(\delta,u,v)\le3\delta\).
2. If \(\delta_0\le\delta_1\) and \(u_0\le u_1\), then
\[
 \Theta_z(\delta_0,u_1,v)+\Theta_z(\delta_1,u_0,v)\ \le\ \Theta_z(\delta_0,u_0,v)+\Theta_z(\delta_1,u_1,v).
\]

*Proof.* The statements on \(\delta\) in part 1, with \(\Theta_z\ge0\), were proved in Section 3. For fixed \(\delta,v\), (12) is an affine function of \(u\) plus \(z(1-v)\ge0\) times \((\gamma(\delta)-\delta u)_+\). So it is convex in \(u\). Let \(\delta>0\) and \(0\le u<1\). The right derivative in \(u\) is
\[
 \partial_u^+\Theta_z=\delta-z\,(\gamma(\delta)-\delta v)_+-z\,\delta\,(1-v)\,\mathbf 1_{\{\gamma(\delta)>\delta u\}}\ \ge\ \delta(1-2z)\ \ge\ 0 . \tag{17}
\]
The first inequality holds because \(\gamma(\delta)\le\delta\) and \(v\ge0\). So \(\Theta_z\) is nondecreasing in \(u\), and by symmetry the same holds for \(v\). Monotonicity in \(u\) and \(v\) gives
\[
 \Theta_z(\delta,u,v)\le\Theta_z(\delta,1,1)=\delta(3-2z)-\gamma(\delta)\le3\delta .
\]

For part 2 we show that (17) is nondecreasing in \(\delta\) for fixed \(u\in[0,1)\) and \(v\). If \(0<\delta\le4/9\), then \(\gamma(\delta)=\delta>\delta u\) and (17) equals \(\delta[1-2z(1-v)]\), which is nondecreasing. Let \(\delta\ge4/9\). Then \(\gamma(\delta)=\kappa(1-\delta)\) is decreasing, so the second term of (17), with its sign, is nondecreasing. The indicator can only change from 1 to 0 as \(\delta\) grows. Between changes the sum of the first and third terms has slope at least \(1-z>0\), and the jump at the change is nonnegative. At \(\delta=4/9\) both descriptions give the same value, since \(\gamma(\delta)=\delta>\delta u\) there. At \(\delta=0\) the function \(\Theta_z\) is zero for all \(u\), and its derivative is zero. Integrate (17) over \(u\) from \(u_0\) to \(u_1\). The value at \(u=1\) does not matter. The result is that \(\Theta_z(\delta,u_1,v)-\Theta_z(\delta,u_0,v)\) is nondecreasing in \(\delta\). \(\square\)

**Lemma 6.** Let \(\delta(x)\) and \(u(x)\) be nonincreasing convex functions on an interval, with values in \([0,1]\), and let \(v\in[0,1]\). Then \(\Theta_z(\delta(x),u(x),v)\) is nonincreasing and convex.

*Proof.* It is nonincreasing by Lemma 5. Let \(x=\theta x_0+\theta'x_1\) with \(x_0<x_1\), \(\theta,\theta'\ge0\) and \(\theta+\theta'=1\). Write \(\delta_i=\delta(x_i)\), \(u_i=u(x_i)\) and \(\Theta_{ij}=\Theta_z(\delta_i,u_j,v)\). Then \(\delta(x)\le\theta\delta_0+\theta'\delta_1\) and \(u(x)\le\theta u_0+\theta'u_1\). Use these bounds by monotonicity, then convexity in \(\delta\) and in \(u\) in turn.
\[
 \Theta_z(\delta(x),u(x),v)\le\theta^2\Theta_{00}+\theta\theta'(\Theta_{01}+\Theta_{10})+\theta'^2\Theta_{11}.
\]
Since \(\delta_1\le\delta_0\) and \(u_1\le u_0\), part 2 of Lemma 5 gives \(\Theta_{01}+\Theta_{10}\le\Theta_{00}+\Theta_{11}\). So the right side is at most \(\theta\Theta_{00}+\theta'\Theta_{11}\). \(\square\)

**The integrand.** In the variables \(\xi,\zeta\in(0,\infty)\) we have \(\varepsilon=e^{-t\xi}\) and, by [C, (12)],
\[
 \frac{dp\,dq}d=d\nu:=\frac{d\xi\,d\zeta}{(1+\xi)(1+\zeta)(1+\xi+\zeta)},\qquad
 \omega_p=\frac{2+3\xi}{2(1+\xi)^2}. \tag{18}
\]
On \([0,\infty)\) the function \(\omega_p\) of \(\xi\) is positive, decreasing and convex, with second derivative \(3\xi/(1+\xi)^4\). The function \(\varepsilon\) of \(\xi\) is nonincreasing and convex. By Lemma 6, \(\Theta_z(\varepsilon,\omega_p,\omega_q)\) is nonincreasing and convex in \(\xi\) for fixed \(\zeta\). For fixed \(\xi\) only \(\omega_q\) varies with \(\zeta\), and the same conclusion follows from part 1 of Lemma 5. Both functions are nonnegative. The density of \(\nu\) is a product of positive, decreasing and convex factors in each variable. As in [C, §5], a product of nonnegative, nonincreasing and convex functions has the same properties. So the integrands of \(N_z(t)\) and \(E(t)\) with respect to \(d\xi\,d\zeta\) are convex in \(\xi\) and in \(\zeta\) separately.

For fixed marks \(\varepsilon\) is also nonincreasing and convex in \(t\). By part 1 of Lemma 5, \(N_z(t)\) is nonincreasing and convex in \(t\). It is finite, since \(\Theta_z\le3\) and \(\nu\) has finite mass. By dominated convergence \(N_z\) and \(E\) are continuous on \([0,\infty)\).

## 5. The ends and the interpolation

Let \(z\) be \(0\), \(1/4\) or \(1/2\). We assume (16) at the 814 nodes.

**Small values.** Let \(0\le t\le2^{-19}\). By [C, §4], \(E(0)\ge1\) and \(E(0)-E(t)<1/3000\). So \(E(t)\ge\frac{2999}{3000}E(0)\), and by (16) at \(t=0\)
\[
 N_z(t)\le N_z(0)\le c_z\cdot\frac{3000}{2999}\,E(t)<\Big(c_z+\frac1{1000}\Big)E(t).
\]
The last step holds because \(c_z<2.999\).

**Between two nodes.** Let \(t_0<t_1\) be consecutive positive nodes. Then \(t_1-t_0\le t_0/28\). On \([t_0,t_1]\) the convex function \(N_z\) is at most its linear interpolation, and by (16) this is at most \(c_z\) times the linear interpolation \(\overline E\) of \(E\). The proof in [C, §4] uses only properties of \(E\) and gives
\[
 0\le\overline E(t)-E(t)\le\frac{(t_1-t_0)^2}8\cdot\frac{2}{t_0^2}\,E(t_0)\le\frac{1}{4\cdot28^2}\,E(t_0),\qquad
 E(t_0)\le\frac t{t_0}E(t)\le\frac{29}{28}E(t).
\]
Therefore
\[
 N_z(t)\le c_z\Big(1+\frac{29}{4\cdot28^3}\Big)E(t)<\Big(c_z+\frac1{1000}\Big)E(t)\qquad(t_0\le t\le t_1),
\]
because \(1.939\cdot29/(4\cdot28^3)<1/1000\). Since \(c_z+1/1000=2\mu(z)+1-2z\), this proves (15) for \(0\le t\le1024\).

**Large values.** Let \(t\ge1024\). By [C, §4],
\[
 tE(t)\ge1-\frac2t\ge\frac{1022}{1024}.
\]
In the variables \(\xi,q\) the measure \(\nu\) has density \(1/[(1+\xi)(1+q\xi)]\le1\). In \(N_z(t)\) bound this density by 1, bound \(\omega_p\) by 1, which is allowed by Lemma 5, and put \(s=t\xi\). By (12), and since \(\gamma(\delta)\le\delta\),
\[
 \Theta_z(\delta,1,\omega_q)=\delta(2+\omega_q-2z)-\gamma(\delta).
\]
We have \(\int_0^1\omega_q\,dq=7/12\). With \(\delta=e^{-s}\) and \(\gamma(\delta)=\delta\) for \(\delta\le4/9\),
\[
 \int_0^\infty\gamma(e^{-s})\,ds=\int_0^1\frac{\gamma(\delta)}\delta\,d\delta
  =\frac49+\frac45\Big(\ln\frac94-\frac59\Big)=\frac45\ln\frac94 .
\]
Hence
\[
 tN_z(t)\ \le\ \frac{31}{12}-2z-\frac45\ln\frac94 . \tag{19}
\]
For the logarithm use the lower bound \(2\sum(5/13)^i/i\) over odd \(i\) from 1 to 15. The resulting bounds for (19), divided by \(1022/1024\) and rounded up to a multiple of \(10^{-9}\), are \(1.938375059\), \(1.437396586\) and \(0.936418112\) for \(z=0\), \(1/4\) and \(1/2\). They are less than \(1.940\), \(1.448\) and \(0.972\). This proves (15) for \(t\ge1024\).

## 6. The finite check

At each of the 814 nodes we need upper bounds for \(N_z(t)\), \(z=0,1/4,1/2\), and a lower bound for \(E(t)\). By Section 4, on any rectangle in \(\xi,\zeta\) the average of the integrand over the four vertices bounds its mean above, and the value at the centre bounds it below. We use vertices for \(N_z(t)\) and centres for \(E(t)\).

**The tail.** We integrate over \([0,H]^2\) with \(H=2^{32}\). For \(E(t)\) the rest is dropped. As in [C, §5],
\[
 \nu(\xi>H)\le\frac{\ln(2H)+1}H<\frac{24}H ,
\]
and the same holds for \(\zeta>H\). Indeed \(\ln(2H)=33\ln2\) and \(\ln2<347/500\), since the terms of degree at most 5 in the series of \(e^{347/500}\) have a sum greater than 2. So \(33\ln2+1<23.902\). By Lemma 5 the integrand of \(N_z(t)\) with respect to \(\nu\) is at most 3. The two parts outside the square together contribute at most \(3\cdot2\cdot24/H\), so we add \(144/H\) to the upper bound for \(N_z(t)\).

**The grid.** In \(\xi\) divide \([0,1/1024]\) and each interval \([2^j,2^{j+1}]\), \(-10\le j\le31\), into 32 equal parts. In \(\zeta\) divide \([0,1]\) and each interval \([2^j,2^{j+1}]\), \(0\le j\le31\), into 32 equal parts. These are 1376 and 1056 intervals. The grid points are multiples of \(2^{-15}\).

**Rounding.** The weights of the vertices are rounded up and those of the centres down to multiples of \(2^{-80}\), as in [C, §5]. The bounds for \(\varepsilon=e^{-t\xi}\) are also those of [C, §5], with 36 squarings and the cutoff at \(t\xi=80\). For \(N_z(t)\) round \(\varepsilon\), \(\omega_p\) and \(\omega_q\) up. This gives an upper bound because \(\Theta_z\) is nondecreasing in its three arguments. Then (12) is evaluated exactly at the rounded arguments. In particular \(\gamma(\delta)\) is computed from the rounded \(\delta\). For given \(\delta\) and \(u\), (12) is affine in \(v\) on each of the two sets \(\delta v<\gamma(\delta)\) and \(\delta v\ge\gamma(\delta)\). So the programs add the terms of a line of the grid exactly from partial sums of the weights and of the weights times \(v\).

The largest quotients of the upper bound for \(N_z(t)\) by the lower bound for \(E(t)\), and those at the last node, are as follows. They are rounded up to multiples of \(10^{-9}\).

| \(z\) | Largest quotient | \(t\) | Quotient at \(t=1024\) | \(c_z\) |
|---:|---:|---:|---:|---:|
| \(0\) | 1.936940416 | \(29/114688\) | 1.935617581 | 1.939 |
| \(1/4\) | 1.445083833 | \(15/448\) | 1.435437220 | 1.447 |
| \(1/2\) | 0.969114440 | \(15/112\) | 0.935256859 | 0.971 |

So (16) holds at all 814 nodes. This proves Lemma 4 and with it Propositions 3 and 1.

## 7. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 70 rows in this order.

1. The 25 rows of Proposition 1 with
\[
 z_j=\frac j{60},\qquad \beta_j=\frac{2(1-\mu(z_j))\,z_j}{1+\frac95z_j}\qquad(1\le j\le25). \tag{20}
\]
Here \(z_j\le5/12\). By (6) the first expression for \(\mu\) applies for \(j\le15\) and the second for \(j\ge15\). End the outer sum in (7) at \(n=18\) and round the result up to a multiple of \(10^{-14}\). The values \(\sigma_j\) are in the table below.
2. The rows in positions 4 to 19 of the table in [T, §4], in that order. They are the rows [T, (12)] with \(\nu=12,10,8,6,5\) for row 55, \(\nu=12,10,8,6,5,4,3\) for row 40 and \(\nu=16,12,10,8\) for row 25.
3. The 14 rows [B, (8)] with the values of \(t\) and \(\lambda\) in the second table of [B, §8].
4. The 15 rows [B, (13)] for the pair [B, (11)], with the values of \(m\) and \(x\) in the third table of [B, §8].

Items 3 and 4 keep the fourth coordinate \(L\) of each row and follow the order of [B, §8]. Only these 29 rows have \(a>0\). For them [SB, Lemma 7] needs (G+) only for regular corridors, and this is what [B] proves. The rows of items 1 and 2 have \(a=0\) and hold for all corridors, as the lemma requires.

| \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 4758439959 | 10 | 365071039934 | 19 | 1057458427478 |
| 2 | 18428355978 | 11 | 430249814837 | 20 | 1145767617846 |
| 3 | 40177520460 | 12 | 498977156318 | 21 | 1235697247240 |
| 4 | 69264024740 | 13 | 570956443432 | 22 | 1327109295716 |
| 5 | 105024483610 | 14 | 645916917858 | 23 | 1419876137935 |
| 6 | 146864039346 | 15 | 723610998268 | 24 | 1513879629074 |
| 7 | 194247852941 | 16 | 803811921464 | 25 | 1609010284849 |
| 8 | 246693830651 | 17 | 886311664829 | | |
| 9 | 303766381609 | 18 | 970919111749 | | |

The 71 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 69072,\ 120479,\ 156260,\ 185710,\ 211433,\ 234695,\ 256145,\ 276195,\\
 295139,\ 313164,\ 330417,\ 347020,\ 363049,\ 378578,\ 393670,\ 413213,\\
 428369,\ 443271,\ 457944,\ 472395,\ 486663,\ 500774,\ 514733,\ 528557,\\
 542265,\ 551736,\ 570453,\ 583927,\ 598182,\ 610284,\ 615530,\ 626319,\\
 640222,\ 652662,\ 662115,\ 670061,\ 679149,\ 680331,\ 687278,\ 702295,\\
 704241,\ 709071,\ 712159,\ 719543,\ 726302,\ 732418,\ 737956,\ 742981,\\
 747594,\ 754149,\ 760820,\ 767566,\ 774362,\ 781210,\ 788163,\ 795318,\\
 796034,\ 798594,\ 801081,\ 803468,\ 805747,\ 807907,\ 809940,\ 811832,\\
 813574,\ 815154,\ 816557,\ 817769,\ 818775,\ 819361,\ 820378 .
 \end{gathered} \tag{21}
\]
The first is \(d_0\). Start with \(u=W=d_0\), \(I_W=d_0^2/3\) and \(H=0\). For the row used between consecutive values \(l<r\), put \(R=(r/l)^m\). With \(W\) at the start of the interval,
\[
 \begin{aligned}
  \Delta u&=(1+a)(r-l), &\qquad \Delta I_W&=(1+a)Wl\,\frac{(r/l)^2R-1}{2+m},\\
  \Delta H&=\frac{\sigma W(R-1)}{ml\ln2}, &\qquad W_{\mathrm{new}}&=W(r/l)R .
 \end{aligned}
\]
In this section \(u\), \(H\) and \(\Delta\) have these meanings and not those of Sections 1 to 6. The final value of \(u\) is
\[
 e_0=\frac{10807179771286037}{10936380000000000}<1 ,
\]
as the lemma requires. If \(W\) is the final value and \(\rho=0.820378\), then [SB, (36)] is
\[
 c\ \ge\ \frac{I_W+(1-e_0)W}{H+W/\rho}. \tag{22}
\]
We use lower bounds in the numerator and upper bounds in the denominator, with the enclosures of the powers and the rounding of [P, §4]. The resulting lower bound for (22), multiplied by \(10^{16}\) and rounded down, is \(3972461239671347\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B excess/quadrature.py
python3 -I -B excess/verify.py
python3 -I -B excess/independent/quadrature.py
python3 -I -B excess/independent/check.py
```

The first program checks the numerical inequalities of Section 5 and makes the finite check of Section 6, with integers and fractions. The second computes the 70 rows, the endpoint \(e_0\) and the final quotient. For the rows of [T] and the powers it uses the functions of `logarithm/verify.py`, and for the rows of [B] those of `boundary/verify.py`.

The third program repeats Sections 5 and 6 on other grids. It divides each doubling of \(t\) into 29 parts and each doubling of \(\xi\) and \(\zeta\) into 36, which gives 843 nodes and \(1548\times1188\) rectangles. It rounds to multiples of \(2^{-92}\). It bounds \(e^{-t\xi/4096}\) by its Taylor polynomials of degrees three and four, and then squares 12 times. The bounds for \(t\xi\ge96\) are 0 and \(2^{-92}\). It evaluates (12) for \(z=0\) and \(z=1/2\) and takes the arithmetic mean of the two sums for \(z=1/4\), since \(\Theta_z\) is affine in \(z\). Rounded up to nine places, the largest quotients are \(1.936785209\), \(1.444959769\) and \(0.969022313\), at \(t=15/59392\), \(31/928\) and \(31/232\). For (19) it takes odd powers up to 21 and obtains \(1.938375050\), \(1.437396576\) and \(0.936418102\).

The fourth program computes the partial sums of \(\Sigma\) by integrating exact polynomials. With the sums that end at \(n=24\) and \(n=25\) as upper and lower bounds, it confirms the 25 numerators of the table. It integrates \(K\) of [SB, Lemma 7] directly. For the other rows and the powers it uses the functions of `boundary/independent/check.py` and `logarithm/independent/check.py`. It confirms \(e_0\) and obtains the same values of \(\sigma\) in all 70 rows. Its sharper enclosures give \(39724612396713561240\) for the lower bound in (22) multiplied by \(10^{20}\) and rounded down.

These programs do not repeat the checks of the tables for the rows of [T] or of the subdivision trees for the rows of [B]. The new rows replace those of [C], and the finite check of [C, §5] is no longer needed. We still use the identities and the integration along the sections in [C, §§1–2], the reduction to mixtures in [C, §3], the estimates for \(E(t)\) in [C, §4] and the rules for the weights and for \(e^{-t\xi}\) in [C, §5]. The elementary bound \(\zeta(2)<329/200\) used in [B, §1] is also retained. It is proved in [C, §6]. No program checks the proofs of Sections 1 to 6 beyond the finite computations named above. See `excess/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [SB], [S], [U], [T] and [B]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.8.0/sharper-bounds/sharper-bounds.pdf), release 2.8.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.8.0/supplement/supplement.pdf), release 2.8.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.8.0/updates/updates.pdf), release 2.8.0.

[P] A. Perez-Valseca. [*Entry profiles and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.8.0/profiles/profiles.pdf), release 2.8.0.

[T] A. Perez-Valseca. [*A truncated logarithm and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.8.0/logarithm/logarithm.pdf), release 2.8.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.8.0/boundary/boundary.pdf), release 2.8.0.

[C] A. Perez-Valseca. [*A mark-dependent cutoff and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.8.0/marks/marks.pdf), release 2.8.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
