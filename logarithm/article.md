# A truncated logarithm and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [P] in release 2.4.0 gives \(c\ge0.3951126253039397\). We prove
\[
  c\ \ge\ 0.3960023296403324\ >\ 0.396 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.396<c<0.44320\). The proof of (1) does not use the upper bound. All decimals in inequalities are exact.

**What changes.** The lower bounds in [SB], [U] and [P] combine rows of a growth inequality (G+). A row without widening (\(a=L=0\)) bounds \(I(P)=D_{\mathrm{tot}}(P)-F(P)\), where \(F(P)=\ln C(P)\), by a multiple of \(F(P)\) plus a charge per unit length. We add two kinds of rows. Sections 1 to 3 prove a family of rows by hand, using a truncated logarithm as a multiplier. We use 33 of them for the smallest sides. Their coefficients of \(F\) lie between 0.802 and 0.994. Section 4 gives two more tables for the pointwise inequality [SB, (32)], with \(m=11/20\) and \(m=1/4\). Their finite check is that of [SB, §9]. Section 5 combines these rows with others from [SB], [P] and [U].

## 1. Separating the two directions

We use the notation of [SB, §§6–7]. For a corridor \(P\) in a box with sides \(A,B\) put \(T=A+B\). Integrals over \(p\) and \(q\) are over \((0,1)\), and \(d=p+q-pq\). Write
\[
 X=(1-p)k(p),\qquad Y=(1-q)\ell(q),\qquad s=1-f(p),\qquad t=1-h(q).
\]
Then \(k,\ell,X,Y,s,t\ge0\). Since \(k=u/(1-pu)\) with \(0\le u\le1\), we have \(X\le1\), and similarly \(Y\le1\). By [SB, (20) and (22)–(24)],
\[
 \begin{gathered}
  \Delta=1-s-t\ge0,\qquad \mathcal D\ge0,\qquad d\,\mathcal D=1-X-Y-d\,k\ell,\\
  b_p=\frac{1-p}{d}+\ell(q),\qquad b_q=\frac{1-q}{d}+k(p),\qquad
  F-I=\int_{\mathcal R}\iint\mathcal D(s+t)\,dp\,dq\,dx\,dy .
 \end{gathered} \tag{2}
\]
The last formula follows from [SB, (21) and (24)], which give \(F=\int\mathcal D\) and \(I=\int\mathcal D\Delta\).

**The multiplier.** Fix \(\alpha\in(0,1)\) with \(z=-\ln(1-\alpha)\le1\), and put
\[
 \begin{gathered}
 \kappa=\frac1{1+z},\qquad h_0=1-\kappa=\kappa z,\\
 G(x)=\min\big(h_0,\,-\kappa\ln(1-x)\big)\quad(0\le x<1),\qquad G(1)=h_0 .
 \end{gathered} \tag{3}
\]
So \(G\) is continuous and nondecreasing on \([0,1]\), with \(G(0)=0\), and it is constant from \(x=\alpha\) on. Since \(z\le1\), also \(G\le h_0\le\kappa\).

**Proposition 1.** In every corridor in a box with \(A,B>0\),
\[
 F-I\ \ge\ \int_{\mathcal R}\iint\mathcal D\,\big[G(X)+G(Y)\big]\,dp\,dq\,dx\,dy . \tag{4}
\]

*Proof.* For \(0\le k\le1/(1-p)\) let
\[
 \Psi_p(k)=\int_0^k\big[\kappa-G((1-p)w)\big]\,dw\ \ge\ 0 .
\]
For \(0\le x<1\) other than \(x=\alpha\) we have \((1-x)G'(x)\le\kappa\), hence \(\frac{d}{dx}[(1-x)G(x)]\le\kappa-G(x)\). Substitute \(x=(1-p)w\) and integrate from 0 to \(X\) to get \((1-p)\Psi_p(k)\ge(1-X)G(X)\). By (2), \(d\,\mathcal D\le1-X\). Therefore
\[
 b_p\Psi_p(k)\ \ge\ \frac{1-p}{d}\,\Psi_p(k)\ \ge\ \mathcal D\,G(X). \tag{5}
\]

Fix \(p\). On almost every vertical section [SB, (20) and (23)] give
\[
 \partial_ys=\int b_p\Delta\,dq,\qquad -\partial_yk=\int\mathcal D\,dq .
\]
The function \(s\) vanishes at the lower end of the section, where \(f=1\), and \(k\) vanishes at the upper end. Both are absolutely continuous on the section by [SB, §§6.2 and 7.1], and \(\Psi_p\) is continuously differentiable. So the integral of \(\partial_y[s\,\Psi_p(k)]\) over the section is zero. Integrate also over \(x\) and \(p\) and use (5). With \(\int\) for the integral over \(\mathcal R\) and over \(p,q\),
\[
 \int\mathcal D\,s\,[\kappa-G(X)]=\int\Delta\,b_p\Psi_p(k)\ \ge\ \int\mathcal D\Delta\,G(X). \tag{6}
\]
For a given box \(k\) and \(\ell\) are bounded, so the integrands are at most a constant times \(1/d\), which is integrable. Exchanging the axes gives (6) with \(t,Y\) in place of \(s,X\). Since \(\kappa+h_0=1\), adding the two inequalities to \(h_0\int\mathcal D(s+t)\) gives
\[
 \begin{aligned}
  F-I&\ge\int\mathcal D\,\big[s(h_0+G(X))+t(h_0+G(Y))+\Delta(G(X)+G(Y))\big]\\
     &\ge\int\mathcal D\,(s+t+\Delta)\big[G(X)+G(Y)\big].
 \end{aligned}
\]
The second line uses \(h_0\ge G(Y)\) in the first term and \(h_0\ge G(X)\) in the second. Finally \(s+t+\Delta=1\). \(\square\)

## 2. The constant profile

The right side of (4) depends only on the fields where the sections begin. Put
\[
 J_p(k)=\int_0^kG((1-p)w)\,dw .
\]
Since \(-\partial_yk=\int\mathcal D\,dq\) and \(k=0\) at the upper end \(y=b(x)\), the term with \(G(X)\) in (4) equals the integral over \(x\in(0,A)\) and \(p\) of \(J_p(k(p))\) at the lower end \(y=l(x)\). The term with \(G(Y)\) is the analogous integral over \(y\in(0,B)\) at the left end \(x=a(y)\). Sections of length zero contribute zero, and there \(k=0\) or \(\ell=0\).

For \(w\ge0\) let \(U=1-e^{-w}\) and \(k_*(p)=U/(1-pU)\). Then \(\int k_*(p)\,dp=-\ln(1-U)=w\). Define
\[
 H(w)=\int_0^1J_p(k_*(p))\,dp .
\]

**Proposition 2.** The function \(H\) is convex on \([0,\infty)\), \(H(0)=0\), and
\[
 H'(w)=R(U),\qquad R(U)=\int_0^1G(Uv)\,dv . \tag{7}
\]
In every corridor in a box with \(A,B>0\),
\[
 F-I\ \ge\ T\,H(2F/T). \tag{8}
\]

*Proof.* We have \(\partial_wk_*=(1-U)/(1-pU)^2\), which is bounded locally in \(w\). Differentiate under the integral and substitute \(v=(1-p)/(1-pU)\), for which \(dv/dp=-(1-U)/(1-pU)^2\) and \((1-p)k_*=Uv\). This gives (7). Since \(G\) is nondecreasing, so is \(R\), and \(U\) increases with \(w\). So \(H\) is convex.

Consider the lower end of the vertical section at \(x\), and take \(w=\int k(p)\,dp\) there. It is finite because \(k\) is bounded. By [P, Lemma A], for almost every \(x\) the function \(u(p)=k(p)/(1+pk(p))\) is nonincreasing in \(p\). At fixed \(p\), \(k\) increases with \(u\), and \(k_*\) corresponds to the constant value \(u=U\). So \(k-k_*\) is first nonnegative and then nonpositive as \(p\) increases, and its integral is zero. The function \(J_p\) is convex with derivative \(G((1-p)k)\), so
\[
 \int_0^1\big[J_p(k)-J_p(k_*)\big]dp\ \ge\ \int_0^1G((1-p)k_*)\,(k-k_*)\,dp\ \ge\ 0 .
\]
For the last step, \((1-p)k_*=(1-p)U/(1-pU)\) is nonincreasing in \(p\), hence so is \(G((1-p)k_*)\). Subtract from it its value at a point where \(k-k_*\) changes sign. This leaves the integral unchanged and makes the integrand nonnegative. If there is no change of sign, then \(k=k_*\) almost everywhere.

So almost every vertical section contributes at least \(H(w)\) to (4). The integral of \(w\) over \(x\in(0,A)\) is \(F\) by [P, (6)]. The same holds for the horizontal sections and \(y\in(0,B)\). The two kinds of sections together form a set of measure \(T\) on which \(w\) has integral \(2F\). Jensen's inequality and (4) give (8). \(\square\)

## 3. A family of rows

A row \((m,a,\sigma,L)\) satisfies (G+) of [SB, §10.1] if \(I\le mF+a\mathcal B+\sigma T+LE\). For \(a=0\) the derivative term is omitted and the inequality is required for all corridors. For \(a>0\) it is required only for regular corridors.

**Proposition 3.** Let \(0<\beta<1\) and \(\tau=\beta/2\), and let \(\alpha,z,\kappa,h_0\) be as in (3). Put \(\delta=h_0-\kappa\alpha\) and suppose that
\[
 \tau<h_0,\qquad \alpha<U_*:=\frac{\delta}{h_0-\tau}<1 . \tag{9}
\]
Then the row \((1-\beta,0,\sigma,0)\) satisfies (G+) for every \(\sigma\ge\sigma_*\), where
\[
 \sigma_*=(\tau-\kappa)z+\kappa\operatorname{Li}_2(\alpha)
   +(\tau-\kappa\alpha)\ln\frac{1-\alpha}{1-U_*}+\delta\ln\frac{U_*}{\alpha},
 \qquad \operatorname{Li}_2(\alpha)=\sum_{j\ge1}\frac{\alpha^j}{j^2}. \tag{10}
\]

*Proof.* If one side of the box is zero, then \(C(P)=1\) under every dilation and \(I=F=0\). Otherwise suppose that \(\sigma\ge\tau w-H(w)\) for all \(w\ge0\). At \(w=2F/T\) this and (8) give \(F-I\ge\beta F-\sigma T\), which is the desired row. It remains to show that the maximum of \(\tau w-H(w)\) is \(\sigma_*\).

Integrating (3) in (7) gives
\[
 R(U)=\begin{cases}
  \kappa\,[\,U+(1-U)\ln(1-U)\,]/U, &\quad 0<U\le\alpha,\\
  h_0-\delta/U, &\quad \alpha\le U<1 .
 \end{cases} \tag{11}
\]
Here \(\delta=\kappa(z-\alpha)>0\). So \(R\) is continuous and nondecreasing, strictly increasing for \(U\ge\alpha\), and \(R(U_*)=\tau\) with \(\alpha<U_*<1\). Since \(H'(w)=R(U)\), the maximum is at \(w=-\ln(1-U_*)\). With \(dw=dU/(1-U)\) its value is
\[
 \sigma_*=\int_0^{U_*}\frac{\tau-R(U)}{1-U}\,dU .
\]
On \((0,\alpha)\) the integrand is \((\tau-\kappa)/(1-U)-\kappa\ln(1-U)/U\), which gives the first two terms of (10). On \((\alpha,U_*)\) it is
\[
 \frac{\tau-h_0+\delta/U}{1-U}=\frac{\tau-\kappa\alpha}{1-U}+\frac{\delta}{U},
\]
since \(h_0-\delta=\kappa\alpha\). This gives the last two terms. \(\square\)

The condition \(U_*<1\) is equivalent to \(\tau<\kappa\alpha\), so the coefficients of \(z\) and of the first logarithm in (10) are negative.

**The rows used.** For \(1\le j\le33\) take \(\beta_j=6j/1000\) and \(\alpha=\alpha_j\) from the table, and let \(\sigma_j\) be the upper bound for (10) described in Section 6. This gives the rows \((1-\beta_j,0,\sigma_j,0)\).

| \(j\) | \(10^6\alpha_j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^6\alpha_j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^6\alpha_j\) | \(10^{14}\sigma_j\) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 5711 | 905854763 | 12 | 63205 | 139777440388 | 23 | 118228 | 550912116404 |
| 2 | 11228 | 3646582753 | 13 | 68252 | 165080832884 | 24 | 123201 | 603795290994 |
| 3 | 16639 | 8256839103 | 14 | 73288 | 192667230779 | 25 | 128172 | 659478436109 |
| 4 | 21972 | 14771456018 | 15 | 78311 | 222578570916 | 26 | 133143 | 718015567753 |
| 5 | 27249 | 23225617399 | 16 | 83323 | 254857683246 | 27 | 138116 | 779462080696 |
| 6 | 32476 | 33654957901 | 17 | 88327 | 289548328269 | 28 | 143090 | 843874804398 |
| 7 | 37666 | 46095633473 | 18 | 93323 | 326695235391 | 29 | 148062 | 911312061028 |
| 8 | 42823 | 60584377078 | 19 | 98315 | 366344142310 | 30 | 153041 | 981833726786 |
| 9 | 47951 | 77158546494 | 20 | 103298 | 408541835258 | 31 | 158021 | 1055501296639 |
| 10 | 53055 | 95856167208 | 21 | 108279 | 453336191474 | 32 | 163004 | 1132377951292 |
| 11 | 58139 | 116715972266 | 22 | 113256 | 500776221867 | 33 | 167992 | 1212528628668 |

## 4. Two more tables for the pointwise inequality

For a potential \(\Phi\) as in [SB, §8], inequality [SB, (32)] implies a row of (G+). We use it for two new values of \(m\), with \(\epsilon=\eta=1/20000\). The data are in `logarithm/row55.json` and `logarithm/row25.json`, in the format of [SB, §9.1] with the same sizes of the bases and the same subdivisions. The field `terms` lists the corrections \((a,k,c_0)\) of [SB, §8.1].

| File | \(m\) | Corrections \((a,k,c_0)\) | \(\sigma\) |
|---|---:|---|---:|
| `row55.json` | \(11/20\) | \((0,1,1),\ (1,1,1),\ (0,2,2/5)\) | \(27055435027660137/(5\cdot10^{17})\) |
| `row25.json` | \(1/4\) | \((0,1,0),\ (0,2,0),\ (1,2,0)\) | \(396037302658244707/(3\cdot10^{18})\) |

The last column is the integral \(\int_0^1\Phi(p,1,0)\,dp\) of [SB, (28)]. The conditions in [SB, §§8–9] hold for these tables as follows.

1. In `row55.json` the three corrections are of the second type. The two with \(k=1\) have \(c_0=1\). The cut \(c_0=2/5\) is a knot in \(e\) and has \(k=2\), so the derivative is continuous there. In `row25.json` the three corrections are of the first type, as in the rows \(m=2/5\) and \(m=1/10\) of [SB].
2. The degrees of the polynomials stay within the bounds of [SB, §9.2]. In [SB, (35)] the degree in \(p\) is at most \(a+3\le4\), where \(a\) is the first index of the correction.
3. Here \(\beta=1-m\) as in [SB]. In the first table \(\beta(e+r)\le9/10\) on the whole pair of unit cubes. In the second, the cells to be checked have \(e+r\le11/10\), so \(\beta(e+r)\le33/40\). The program checks \(\beta(e+r)\le1\) for each pair of cells.

The finite check of [SB, (32)] is that of [SB, §§9.2–9.3], and we use the same program `pairs.cpp`. The numbers of ordinary and crossing pairs are 329,452,500 and 115,622,250 for the first table, and 160,027,950 and 66,894,750 for the second. Each crossing pair requires two tests. All lower bounds are nonnegative. So [SB, (32)] holds for both tables, and with it [SB, (33)].

**Entry profiles.** The proof of [P, Lemma B] uses [SB, (33)] and the nonnegativity of the potential in [SB, §8], and that of [P, Lemma C] uses only the form of the spline. Both apply to the two new tables. For \(\lambda=\nu/2000\) they give rows
\[
 (m_\nu,0,\sigma_\lambda,0),\qquad m_\nu=m+\frac1{20000}+\frac{\nu}{1000}, \tag{12}
\]
where \(\sigma_\lambda\) is computed as in [P, §3] and rounded up to a multiple of \(10^{-10}\). We use the following 22 rows. Those marked 70 and 40 come from the tables `row70.json` and `row40.json` of [SB]. The number of the row is \(100m\).

| Row | \(\nu\) | \(20000\,m_\nu\) | \(10^{10}\sigma_\lambda\) | Row | \(\nu\) | \(20000\,m_\nu\) | \(10^{10}\sigma_\lambda\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 70 | 4 | 14081 | 252707329 | 40 | 6 | 8121 | 871551856 |
| 70 | 3 | 14061 | 254090121 | 40 | 5 | 8101 | 874238178 |
| 70 | 2 | 14041 | 255712476 | 40 | 4 | 8081 | 876992840 |
| 55 | 12 | 11241 | 512369885 | 40 | 3 | 8061 | 879828179 |
| 55 | 10 | 11201 | 516305706 | 25 | 16 | 5321 | 1269657760 |
| 55 | 8 | 11161 | 520436128 | 25 | 12 | 5241 | 1281288500 |
| 55 | 6 | 11121 | 524778440 | 25 | 10 | 5201 | 1287378877 |
| 55 | 5 | 11101 | 527042018 | 25 | 8 | 5161 | 1293505498 |
| 40 | 12 | 8241 | 856556794 | 25 | 6 | 5121 | 1299909405 |
| 40 | 10 | 8201 | 861335842 | 25 | 5 | 5101 | 1303126988 |
| 40 | 8 | 8161 | 866340238 | 25 | 4 | 5081 | 1306350654 |

## 5. The rows and the partition

Apply [SB, Lemma 7] with 57 rows in this order.

1. The 33 rows of Section 3, for \(j=1,\dots,33\).
2. The 22 rows of Section 4 in the order of the table, first the left half and then the right half.
3. The two rows with widening of [U, §5],
\[
 (m,a,\sigma,L)=(2494/10015,\ 1730/2003,\ 0,\ 1730/2003),\qquad(1/5,\ 7/4,\ 0,\ 7/4).
\]

The first of these last two is proved in [U, §§1–4], using the certificates of [S]. The second is in [SB, (36a)]. Both have \(L=a\). The 58 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 50844,\ 88467,\ 114670,\ 136283,\ 155190,\ 172315,\ 188140,\ 202967,\\
 217014,\ 230426,\ 243302,\ 255731,\ 267783,\ 279512,\ 290953,\ 302143,\\
 313116,\ 323901,\ 334516,\ 344977,\ 355302,\ 365510,\ 375616,\ 385629,\\
 395559,\ 405414,\ 415207,\ 424949,\ 434645,\ 444300,\ 453920,\ 463516,\\
 473093,\ 474128,\ 482548,\ 520796,\ 551845,\ 571023,\ 584202,\ 599628,\\
 609039,\ 615881,\ 626731,\ 640142,\ 652664,\ 664144,\ 670133,\ 676554,\\
 680373,\ 688150,\ 698968,\ 706705,\ 715916,\ 723687,\ 725752,\ 726781,\\
 805565,\ 822339 .
 \end{gathered} \tag{13}
\]
The first is \(d_0\). The weights are evaluated with the formulas of [P, §4]. The final value of \(u\) is \(e_0=3684476801/4006000000<1\), as the lemma requires.

## 6. Rounding

All bounds use integers and fractions. For \(1\le v\le2\) take the two bounds of [P, §4] for \(\ln v\), with the sum up to \(j=29\) and its remainder.

**The constants of Section 3.** Enclose \(z=\ln(1/(1-\alpha))\) and round outward to multiples of \(10^{-20}\). Obtain enclosures of \(\kappa,h_0,\delta\) and \(U_*\) from
\[
 \kappa=\frac1{1+z},\qquad h_0=1-\kappa,\qquad \delta=h_0-\kappa\alpha,\qquad U_*=\frac{\delta}{h_0-\tau},
\]
taking for each the endpoint in the required direction. The program checks (9) and \(\tau<\kappa\alpha\) with these enclosures. For the dilogarithm,
\[
 \operatorname{Li}_2(\alpha)\le\sum_{j=1}^{24}\frac{\alpha^j}{j^2}+\frac{\alpha^{25}}{625(1-\alpha)} .
\]
In (10) the coefficients \(\tau-\kappa\) and \(\tau-\kappa\alpha\) are negative. Bound them above and multiply them by lower bounds for \(z\) and for the logarithm, the latter at the lower end of \(U_*\). In the other two terms use upper bounds, with the upper end of \(U_*\) in the last logarithm. Round the sum up to a multiple of \(10^{-14}\). This gives the numerators in the table of Section 3.

**The final quotient.** Enclose the powers \(R=v^m\) and propagate the bounds as in [P, §4]. The resulting lower bound for [SB, (36)], multiplied by \(10^{16}\) and rounded down, is \(3960023296403324\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository.

```sh
python3 -I -B logarithm/local.py
python3 -I -B logarithm/verify.py
python3 -I -B logarithm/independent/local.py
python3 -I -B logarithm/independent/check.py
```

The first and third programs check [SB, (32)] for the two new tables and need a C++17 compiler. The first uses the method of [SB, §9] and also needs `__int128`. The third runs the separate checker of [SB, Lemma 6] on the new data. That checker evaluates the coefficients in double precision with a proved error bound, and exactly if the bound does not decide the sign.

The second and fourth programs use only the Python standard library. They compute the 55 values of \(\sigma\) in Sections 3 and 4, the endpoint \(e_0\) and the final quotient. The fourth was written before its author read the second, from the formulas, the data and the 55 numerators. It takes the spline coefficients and the enclosures of the powers from `profiles/independent/check.py`. It regroups (10) as
\[
 \sigma_*=\kappa\operatorname{Li}_2(\alpha)-(1-\alpha)\kappa z+(\kappa\alpha-\tau)\ln(1-U_*)+\delta\ln\frac{U_*}{\alpha},
\]
and encloses each logarithm and the dilogarithm by 64 terms of its power series and a geometric tail. It confirms the 55 numerators and \(e_0\). Its sharper enclosures give \(39600232964033296553\) for the lower bound in [SB, (36)] multiplied by \(10^{20}\) and rounded down.

No program checks the proofs of Sections 1 to 3. See `logarithm/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [SB], [S] and [U]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument, the data and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.4.0/sharper-bounds/sharper-bounds.pdf), release 2.4.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.4.0/supplement/supplement.pdf), release 2.4.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.4.0/updates/updates.pdf), release 2.4.0.

[P] A. Perez-Valseca. [*Entry profiles and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.4.0/profiles/profiles.pdf), release 2.4.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
