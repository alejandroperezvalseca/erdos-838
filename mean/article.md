# The mean mark and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** The note [T] in release 2.5.0 gives \(c\ge0.3960023296403324\). We prove
\[
  c\ \ge\ 0.3961136913617790\ >\ 0.39611 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.39611<c<0.44320\). The proof of (1) does not use the upper bound. All decimals in inequalities are exact.

**What changes.** The proof in [T] uses rows of a growth inequality (G+). For the smallest sides it takes 33 rows from a truncated logarithm, and it estimates them with a constant profile. We keep the inequality [T, (4)] behind those rows and add a bound for the mean of the two parameters \(p,q\) under the density \(\mathcal D\). The estimate at the start of a section is then an explicit minimum for each \(p\), and it needs no information on the shape of the profile. This gives 17 rows with simple coefficients that replace the 33 rows of [T, §3]. Sections 1 to 3 prove the bound for the mean, which uses a finite check with integers. Section 4 derives the rows. The other rows are those of [T].

## 1. A bound for the mean mark

We use the notation of [SB, §§6–7] and call the parameters \(p,q\in(0,1)\) marks. Integrals over \(p\) and \(q\) are over \((0,1)\), and \(d=p+q-pq\). For a corridor \(P\) in a box with sides \(A,B>0\) write \(F=\ln C(P)\) and \(I=D_{\mathrm{tot}}(P)-F\). An integral sign without limits stands for the integral over \(\mathcal R\) and over \(p,q\). Put
\[
 M=\frac{p+q}2,\qquad \mu=\frac{79}{200},\qquad \theta=\frac{11}{10} .
\]

**Proposition 1.** In every corridor in a box with \(A,B>0\),
\[
 \int(M-\mu)\,\mathcal D\ \le\ \theta\,(F-I). \tag{2}
\]

*Proof.* By [SB, (21) and (24)], \(F-I=\int(1-\Delta)\mathcal D\), where \(\Delta=f(p)+h(q)-1\). We derive a second formula. On almost every vertical section [SB, (20) and (23)] give
\[
 \partial_y\big[(1-f)k\big]=k\int b_p\Delta\,dq-(1-f)\int\mathcal D\,dq .
\]
The product \((1-f)k\) vanishes at both ends of the section, since \(f=1\) at the lower end and \(k=0\) at the upper end. It is absolutely continuous by [SB, §§6.2 and 7.1]. So \(\int(1-f)\mathcal D=\int\Delta\,b_pk\). With the axes exchanged, \(\int(1-h)\mathcal D=\int\Delta\,b_q\ell\). The integrands are at most a constant times \(1/d\) for a given box. Adding the two formulas, and using \((1-f)+(1-h)=1-\Delta\) and
\[
 b_pk+b_q\ell=\frac{(1-p)k+(1-q)\ell}{d}+2k\ell=\frac1d-\mathcal D+k\ell ,
\]
which follows from [SB, (20)], we get
\[
 F-I=\int(1-\Delta)\mathcal D=\int\Delta\Big(\frac1d-\mathcal D+k\ell\Big). \tag{3}
\]
Write \(\theta(F-I)\) as \(\theta-\mu\) times the first expression in (3) plus \(\mu\) times the second. Then
\[
 \begin{aligned}
 \int(M-\mu)\mathcal D-\theta(F-I)
  &=\int\Big[(M-\theta+\theta\Delta)\,\mathcal D-\mu\Delta\Big(\frac1d+k\ell\Big)\Big]\\
  &\le\int\big[(M-\theta+\theta\Delta)_+-\mu\Delta\big]\,\frac1d.
 \end{aligned} \tag{4}
\]
The inequality uses \(0\le\mathcal D\le1/d\), which holds by [SB, (20) and Lemma 4], and \(\Delta k\ell\ge0\).

Almost every point of \(\mathcal R\) is interior to a rectangle of [SB, §6]. Fix such a point. In [SB, (22)], put \(t=|S|\). Ties have probability zero. Thus \(\Delta\) is a mixture of \(e^{-t(1/p-1)}\) for \(S<0\) and \(e^{-t(1/q-1)}\) for \(S>0\). The mixing measures do not depend on \(p,q\). Their masses are at most \(1-P_0\) and \(P_0\), respectively, by the proof of [SB, Lemma 5]. Add the zero function with the remaining mass. For given \(p,q\) the last integrand in (4) is a convex function of \(\Delta\), and it is zero at \(\Delta=0\) because \(M<\theta\). By Jensen's inequality its integral over \(p,q\) is at most the average of its values at the functions of the mixture. By the symmetry in \(p,q\) it is therefore enough that this integral is nonpositive for \(\Delta=e^{-t(1/p-1)}\) and every \(t\ge0\). This is Lemma 2. \(\square\)

**Lemma 2.** For \(t\ge0\) put
\[
 N(t)=\iint\big[M-\theta+\theta e^{-t(1/p-1)}\big]_+\frac{dp\,dq}{d},\qquad
 E(t)=\iint e^{-t(1/p-1)}\,\frac{dp\,dq}{d}.
\]
Then
\[
 N(t)\le\mu E(t)\qquad(t\ge0). \tag{5}
\]

Section 2 proves (5) for \(t\le1/10000\) and for \(t\ge100\), and Section 3 for the remaining \(t\). Both functions are finite and nonincreasing in \(t\).

## 2. Small and large values of \(t\)

**Small values.** We have \(\int dq/d=-\ln p/(1-p)\). At \(t=0\) this gives \(E(0)=\zeta(2)\). By symmetry we can replace \(M\) by \(p\) in \(N(0)\), so \(N(0)=\zeta(2)-1\). Let \(0\le t\le u=1/10000\). Then \(N(t)\le N(0)\). In \(E(0)-E(t)\) bound \(1-e^{-t(1/p-1)}\) by 1 for \(p\le u\) and by \(u(1-p)/p\) for \(p\ge u\). This gives
\[
 E(0)-E(t)\le\frac{u(1-\ln u)}{1-u}+\frac u2(\ln u)^2\le\frac{11}{9999}+\frac{50}{10000}.
\]
Here \(-\ln u<10\), since \(e>8/3\) and \((8/3)^{10}>10^4\). The first 100 terms of \(\zeta(2)\) plus \(1/100\) give \(\zeta(2)<1.645\). Therefore
\[
 (1-\mu)\,\zeta(2)+\mu\Big(\frac{11}{9999}+\frac{50}{10000}\Big)<1 ,
\]
which implies \(\zeta(2)-1\le\mu E(t)\), and (5) follows.

**A change of variable.** Put \(\xi=1/p-1\). Then
\[
 \frac{dp\,dq}{d}\ \text{ becomes }\ \frac{d\xi\,dq}{(1+\xi)(1+q\xi)},\qquad
 M=\frac12\Big(\frac1{1+\xi}+q\Big),\qquad \xi>0,\ 0<q<1 . \tag{6}
\]

**Large values.** Let \(t\ge100\). Since \((1+\xi)(1+q\xi)\le(1+\xi)^2\) and \((1+\xi)^{-2}\ge1-2\xi\),
\[
 E(t)\ge\int_0^\infty e^{-t\xi}(1-2\xi)\,d\xi=\frac1t\Big(1-\frac2t\Big).
\]
In \(N(t)\) bound the weight in (6) by 1 and \(M\) by \(m_q=(1+q)/2\). Integrate in \(\xi\) up to the point where \(\theta e^{-t\xi}=\theta-m_q\), and then in \(q\). With \(a=\theta-1/2=3/5\) and \(b=\theta-1=1/10\) this gives
\[
 \begin{aligned}
 tN(t)&\le\int_0^1\Big[m_q+(\theta-m_q)\ln\frac{\theta-m_q}\theta\Big]dq\\
  &=\frac34-a^2\Big(\ln\frac\theta a+\frac12\Big)+b^2\Big(\ln\frac\theta b+\frac12\Big).
 \end{aligned}
\]
The last expression is less than \(\mu(1-2/100)\). To see this use \(\ln(\theta/b)=\ln11<5/2\), which follows from \((8/3)^5>121\), and the lower bound of Section 3 for \(\ln(\theta/a)=\ln(11/6)\). This proves (5) for \(t\ge100\).

## 3. A finite check for the remaining values

Integrate over \(q\) in (6) and write \(N(t)=\int_0^\infty N(t,\xi)\,d\xi\) and \(E(t)=\int_0^\infty E(t,\xi)\,d\xi\). For \(\xi>0\) let \(v=e^{-t\xi}\), \(r=2\theta(1-v)-1/(1+\xi)\) and \(r_+=\max(0,r)\). Then
\[
 \begin{aligned}
 E(t,\xi)&=\frac{v\ln(1+\xi)}{\xi(1+\xi)},\\
 N(t,\xi)&=\frac{1}{2\xi(1+\xi)}\Big[1-r_+-\Big(r+\frac1\xi\Big)\ln\frac{1+\xi}{1+r_+\xi}\Big]\quad(r<1),
 \end{aligned} \tag{7}
\]
and \(N(t,\xi)=0\) if \(r\ge1\). The second formula is the integral of \((q-r)/[2(1+\xi)(1+q\xi)]\) over \(q\in(r_+,1)\). At \(\xi=0\) we have \(N(t,0)=3/4\).

**Convexity.** For fixed \(q\) and \(t\) the integrand of \(N(t)\) in \(\xi\) is the product of the factors
\[
 \Big[\frac12\Big(\frac1{1+\xi}+q\Big)-\theta+\theta e^{-t\xi}\Big]_+,\qquad \frac1{1+\xi},\qquad\frac1{1+q\xi}.
\]
Each is nonnegative, nonincreasing and convex. A product of two such functions has the same properties. For convexity, note that both factors are nonincreasing, so the product of their linear interpolations between two points is at most the interpolation of the product. The same applies to the integrand of \(E(t)\). So \(N(t,\xi)\) and \(E(t,\xi)\) are nonincreasing and convex in \(\xi\). On any interval the trapezoidal rule bounds the integral of \(N(t,\xi)\) above, and the midpoint rule bounds that of \(E(t,\xi)\) below. An upper bound for \(v\) that is at most 1 gives an upper bound for \(N(t,\xi)\) in (7).

**The grids.** For given \((g_0,g,g_1)\) form a sequence that starts at \(g_0\). While its last term \(w\) is less than \(g_1\), append \(gw\) rounded down to a multiple of \(10^{-12}\). The sequence includes the first term that reaches \(g_1\). For \(t\) use \((1/10000,\,103/100,\,100)\). For \(\xi\) use \((1/5000,\,11/10,\,30000)\) and put the point 0 in front. This gives 468 intervals in \(t\) and 199 in \(\xi\). For every interval \([t_0,t_1]\) of the first grid we check
\[
 \text{trapezoidal sum for}\ N(t_0)\ <\ \mu\cdot\text{midpoint sum for}\ E(t_1). \tag{8}
\]
At the last point of the second grid the upper bound for \(N(1/10000,\xi)\) is already zero. By monotonicity \(N(t,\xi)\) is then zero beyond that point for all \(t\ge1/10000\). The part of \(E\) beyond it is nonnegative and can be dropped. Since \(N\) and \(E\) are nonincreasing in \(t\), (8) gives (5) on the whole interval \([t_0,t_1]\).

**Rounding.** The grid points and midpoints are exact fractions. Logarithms, exponentials and the values in (7) are bounded by multiples of \(10^{-24}\) as follows.

1. For a lower bound of \(\ln w\) with \(w\ge1\), write \(w=2^jv\) with \(1\le v<2\) and add bounds for \(\ln v\) and \(j\ln2\). For an argument \(y\in[1,2]\) let \(b=\lfloor10^{24}(y-1)/(y+1)\rfloor\) and start with \(s=b\). For \(i=1,3,\dots,29\) add \(\lfloor2s/i\rfloor\) to the sum and replace \(s\) by \(\lfloor sb^2/10^{48}\rfloor\). The sum divided by \(10^{24}\) is a lower bound for \(\ln y\), since all terms of the series are nonnegative.
2. For the exponential use \((1-w/H)^H\le e^{-w}\le(1+w/H)^{-H}\) with \(H=2^{28}\) and \(0\le w\le H\). Round \(1-w/H\) down and \(1/(1+w/H)\) up. Then square 28 times, rounding in the same direction each time.
3. For \(N(t,\xi)\) use the upper bound for \(v\) and the lower bound for the logarithm, and round up. This is valid because \(r+1/\xi>0\). For \(E(t,\xi)\) use both lower bounds and round down.

The sums in (8) are then computed with integers, since the widths in \(\xi\) are multiples of \(10^{-12}\). The largest quotient of the trapezoidal sum by the midpoint sum, rounded up to a multiple of \(10^{-9}\), is \(0.392640697\). It occurs on the first interval in \(t\). It is less than \(\mu=0.395\). This proves (8), and with it Lemma 2 and Proposition 1.

## 4. Seventeen rows

A row \((m,a,\sigma,L)\) satisfies (G+) of [SB, §10.1] if \(I\le mF+a\mathcal B+\sigma T+LE(P)\), where \(T=A+B\). For \(a=0\) the derivative term is omitted and the inequality is required for all corridors. For \(a>0\) it is required only for regular corridors.

**Proposition 3.** Let \(0<z\le1\) and put
\[
 \beta=\frac{2(1-\mu)z}{1+(1+2\theta)z},\qquad
 \sigma_*=\frac{1}{1+(1+2\theta)z}\sum_{i\ge2}\frac{(-z)^i}{i\cdot i!}. \tag{9}
\]
Then the row \((1-\beta,0,\sigma,0)\) satisfies (G+) for every \(\sigma\ge\sigma_*\).

*Proof.* If one side of the box is zero, then \(C(P)=1\) under every dilation and \(I=F=0\), while \(\sigma_*\ge0\) because the series is alternating with decreasing terms. Otherwise take \(\alpha=1-e^{-z}\) in [T, (3)], so that
\[
 \kappa=\frac1{1+z},\qquad h_0=\kappa z,\qquad G(x)=\min\big(h_0,-\kappa\ln(1-x)\big),\qquad G(1)=h_0 .
\]
Let \(X=(1-p)k(p)\) and \(Y=(1-q)\ell(q)\). By [T, Proposition 1], \(F-I\ge\int\mathcal D[G(X)+G(Y)]\). Add \(2h_0\) times (2) to obtain
\[
 (1+2\theta h_0)(F-I)\ \ge\ \int\mathcal D\,\big[G(X)+h_0p+G(Y)+h_0q-2\mu h_0\big]. \tag{10}
\]
Since \(-\partial_yk=\int\mathcal D\,dq\) and \(k=0\) at the upper end of almost every vertical section, the terms \(G(X)+h_0p\) contribute the integral over \(x\in(0,A)\) and \(p\) of
\[
 J_p(k)+h_0pk,\qquad J_p(k)=\int_0^kG((1-p)s)\,ds,
\]
where \(k=k(p)\) is taken at the lower end. Put \(w=z(1-p)\). We claim that for \(0\le k\le1/(1-p)\)
\[
 J_p(k)+h_0pk\ \ge\ h_0k-\kappa\,\frac{w-1+e^{-w}}{1-p}. \tag{11}
\]
Indeed \(h_0(1-p)k-J_p(k)\) has derivative \(h_0(1-p)-G((1-p)k)\) in \(k\). Since \(h_0(1-p)=\kappa w\le h_0\), this derivative changes sign from positive to negative at \((1-p)k=1-e^{-w}\), where the function has its maximum. Integrating \(-\ln(1-s)\) up to \(1-e^{-w}\) gives the last term of (11) for its value.

Now integrate (11) over \(p\). With \(s=1-p\) and the series of the exponential, which converges absolutely,
\[
 \int_0^1\frac{zs-1+e^{-zs}}{s}\,ds=\sum_{i\ge2}\frac{(-z)^i}{i\cdot i!}=:\Sigma .
\]
The integral of \(k\) over \(p\) and over \(x\in(0,A)\) at the lower ends is \(F\) by [P, (6)]. So the vertical sections contribute at least \(h_0F-\kappa\Sigma A\) to (10). The horizontal sections similarly contribute at least \(h_0F-\kappa\Sigma B\). Finally \(\int\mathcal D=F\) by [SB, (21)]. Therefore
\[
 (1+2\theta h_0)(F-I)\ \ge\ 2(1-\mu)h_0F-\kappa\Sigma T .
\]
Multiply by \(1+z=1/\kappa\) and use \(h_0=\kappa z\). This gives \([1+(1+2\theta)z](F-I)\ge2(1-\mu)zF-\Sigma T\), that is, \(F-I\ge\beta F-\sigma_*T\). \(\square\)

**The rows used.** For \(1\le j\le17\) take
\[
 \beta_j=\frac j{100},\qquad z_j=\frac{\beta_j}{2(1-\mu)-(1+2\theta)\beta_j}=\frac{5j}{605-16j}. \tag{12}
\]
These numbers satisfy (9) and \(0<z_j\le85/333<1\). The terms of the series in (9) alternate in sign and decrease in absolute value, so ending at the even index \(i=18\) gives an upper bound. Use it in (9) and round up to a multiple of \(10^{-14}\). The results \(\sigma_j\) are as follows.

| \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) | \(j\) | \(10^{14}\sigma_j\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 1750614858 | 7 | 101078591359 | 13 | 424243384369 |
| 2 | 7183696302 | 8 | 136064470406 | 14 | 510470045106 |
| 3 | 16592746761 | 9 | 177646988142 | 15 | 608822612658 |
| 4 | 30303275858 | 10 | 226471336182 | 16 | 720772823263 |
| 5 | 48677280428 | 11 | 283269529692 | 17 | 848039909697 |
| 6 | 72118497655 | 12 | 348875491111 | | |

## 5. Evaluating the lower bound

Apply [SB, Lemma 7] with 41 rows in this order.

1. The 17 rows \((1-\beta_j,0,\sigma_j,0)\) of Section 4, for \(j=1,\dots,17\).
2. The 22 rows of [T, (12)] in the order of the table in [T, §4]. They come from the entry profiles of [P] and four tables for the inequality [SB, (32)].
3. The two rows with widening of [U, §5],
\[
 (m,a,\sigma,L)=(2494/10015,\ 1730/2003,\ 0,\ 1730/2003),\qquad(1/5,\ 7/4,\ 0,\ 7/4).
\]

The first of these last two is proved in [U, §§1–4], using the certificates of [S]. The second is in [SB, (36a)]. Both have \(L=a\). The 42 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 54797,\ 96429,\ 126848,\ 153048,\ 177050,\ 199864,\ 222000,\ 243838,\\
 265663,\ 287660,\ 310012,\ 332922,\ 356545,\ 381028,\ 406565,\ 433348,\\
 461575,\ 472193,\ 482237,\ 520446,\ 551580,\ 570788,\ 583962,\ 599415,\\
 608840,\ 615687,\ 626510,\ 639966,\ 652533,\ 663941,\ 669986,\ 676429,\\
 680231,\ 688012,\ 698821,\ 706592,\ 715801,\ 723577,\ 725652,\ 726670,\\
 805489,\ 822269 .
 \end{gathered} \tag{13}
\]
The first is \(d_0\). The weights are evaluated with the formulas and the rounding of [P, §4]. The final value of \(u\) is \(e_0=460544943/500750000<1\), as the lemma requires. The resulting lower bound for [SB, (36)], multiplied by \(10^{16}\) and rounded down, is \(3961136913617790\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository. They use only the Python standard library.

```sh
python3 -I -B mean/quadrature.py
python3 -I -B mean/verify.py
python3 -I -B mean/independent/quadrature.py
python3 -I -B mean/independent/check.py
```

The first program checks the numerical inequalities of Section 2 and all intervals in (8). The second computes the rows of Section 4, the endpoint \(e_0\) and the final quotient. It computes the 22 rows of [T, §4] with the functions of `logarithm/verify.py`.

The third program repeats the checks of Sections 2 and 3 with other grids and other series. Both grids start at \(1/10000\), with 0 in front for \(\xi\), and end at the first term that reaches 100 and 30000. Each step is \(1/40\) of the previous term for \(t\) and \(1/12\) for \(\xi\), rounded up to a multiple of \(10^{-9}\). There are 560 and 245 intervals. Values are bounded by multiples of \(10^{-30}\). For \(1\le y\le2\) the bound for \(\ln y\) uses 80 terms of the series in \(1-1/y\). For \(e^{-w}\) with \(w<64\), the program takes the Taylor polynomial of degree 14 for \(e^{w/128}\) and twice the next term as a bound for the remainder. It then takes the reciprocal and squares seven times. For \(w\ge64\) it uses the interval \([0,2^{-64}]\). The largest quotient, rounded up, is \(0.392373761\), again on the first interval.

The fourth program bounds the series in (9) by its partial sums up to \(i=24\) and \(i=25\), and checks the 17 numerators. It computes the 22 rows and the enclosures of the powers with the functions of `logarithm/independent/check.py`. It confirms \(e_0\), and its sharper enclosures give \(39611369136177943618\) for the lower bound in [SB, (36)] multiplied by \(10^{20}\) and rounded down.

No program checks the proofs of Sections 1, 2 and 4 or the convexity in Section 3. See `mean/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the computer-checked inequalities of [SB], [S], [U] and [T]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.5.0/sharper-bounds/sharper-bounds.pdf), release 2.5.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.5.0/supplement/supplement.pdf), release 2.5.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.5.0/updates/updates.pdf), release 2.5.0.

[P] A. Perez-Valseca. [*Entry profiles and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.5.0/profiles/profiles.pdf), release 2.5.0.

[T] A. Perez-Valseca. [*A truncated logarithm and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.5.0/logarithm/logarithm.pdf), release 2.5.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
