# Quadrature margins and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

30 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** This note continues [TP], which gives \(c\ge0.4007740732429933\) in release 2.12.0. We prove
\[
  c\ \ge\ 0.4008016101093405\ >\ 0.4008 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.4008<c<0.44320\). A simpler variant, which takes from the finite check of [TP] only its printed table, gives
\[
  c\ \ge\ 0.4008003873218346 . \tag{2}
\]
The proofs of (1) and (2) do not use the upper bound. Both deduce the bound from the rows with intermediate steps of the unrefereed manuscript [H], through [SB, §§2–3 and Lemma 7]. All decimals in inequalities are exact.

**What changes.** For each of its 22 rows, [TP] proves \(N(t)\le E(t)\) for two functions of \(t\ge0\). The finite check gives slightly more, since all the quotients in its table are less than 1. We keep the weights and the finite check of [TP] and use these margins. Section 1 finds a \(\delta>0\) for each row with \(N(t)\le(1-\delta)E(t)\) for all \(t\). Section 2 shows that the term \(\delta E(t)\) lowers both parameters \(m\) and \(\sigma\) of the row. Section 3 evaluates the bounds. The other 27 rows, the partition points and the quadrature of [TP] do not change.

We use the notation of [PM] and [TP]. A row with parameter \(\beta\) has \(m=1-\beta\) and the cost \(\sigma\) in the table of [TP, §3]. Let \(X\) be its largest quotient at a node and \(Y\) its quotient for \(t\ge2^{20}\), as printed in the third and fifth columns of that table. They are rounded up, so \(N(t)\le X\,E(t)\) at the 1682 nodes of [PM, §4] and \(N(t)\le Y\,E(t)\) for \(t\ge2^{20}\).

## 1. A margin for all \(t\)

**A lower bound for \(V\).** Let \(M_q\) be the constant in [TP, (4)] and put
\[
 \beta_*=\beta-\max_J\,(1-q_J)\,M_J , \tag{3}
\]
where \(J\) runs over the 55 intervals of the partition, \(q_J\) is the lower end of \(J\) and \(M_J\) is the value of \(M_q\) on \(J\). For the variant (2) put instead
\[
 \beta_*=\max\Big\{0,\ \beta-\frac14\Big\}. \tag{4}
\]
By [PM, (6)] and [TP, (4)], \(M_q\le\beta\) and \(M_q\le\alpha_q\lambda_q/2\le1/[2(2-q)]\) on each interval. Hence \((1-q)M_q\le1/4\). So the value (3) is at least the value (4), and in both cases \(0\le\beta_*\le\beta\). The table gives \(\beta<X\), so \(X-\beta_*>0\).

In [TP, (6)] the terms with \(\gamma_q\kappa_q\) and \(\theta_q\omega_q\) are not positive. Therefore
\[
 \Pi_2\ \le\ \varepsilon\,\big[m+(1-q)M_q\big]\ \le\ \varepsilon\,(1-\beta_*),
 \qquad\text{and so}\qquad V(p,q,\varepsilon)\ \ge\ \varepsilon-\Pi_2\ \ge\ \beta_*\,\varepsilon ,
\]
where \(V\) is the function of [TP, §2]. When \(\beta_*=0\), the bound also follows from \(V\ge0\) by [PM, Lemma 4] as extended in [TP, §2]. For fixed marks \(V-\beta_*\varepsilon\) is convex in \(\varepsilon\), nonnegative, and zero at \(\varepsilon=0\). So it is nondecreasing. As \(\varepsilon=e^{-t\xi}\) with \(\xi=1/p-1\) is convex and nonincreasing in \(t\), the function
\[
 N_*(t)=N(t)-\beta_*E(t)=\iint\big(V-\beta_*\varepsilon\big)\,d\nu
\]
is convex and nonincreasing in \(t\). At the nodes \(N_*(t)\le(X-\beta_*)E(t)\).

**Lemma 1.** For all \(t\ge0\)
\[
 N(t)\ \le\ (1-\delta)\,E(t),\qquad \delta=1-\max\Big\{Y,\ X+\frac{X-\beta_*}{6560}\Big\}. \tag{5}
\]

*Proof.* For \(t\ge2^{20}\) this follows from the definition of \(Y\). Let \(0\le t\le2^{-22}\). By the estimate for small values in [PM, §4], \(E(0)-E(t)<E(0)/28000\), so \(E(0)\le(1+1/27999)E(t)\). Hence
\[
 N_*(t)\ \le\ N_*(0)\ \le\ (X-\beta_*)\,E(0)\ \le\ (X-\beta_*)\Big(1+\frac1{27999}\Big)E(t).
\]
Add \(\beta_*E(t)\) to both sides and use \(1/27999<1/6560\).

Now let \(t_0<t_1\) be consecutive positive nodes, and let \(t=\vartheta_0t_0+\vartheta_1t_1\) with \(\vartheta_0,\vartheta_1\ge0\) and \(\vartheta_0+\vartheta_1=1\). As in [PM, §4] let \(g(\xi)=\int_0^1[(1+\xi)(1+q\xi)]^{-1}dq\) be the density of \(\nu\) integrated over \(q\). It decreases from 1 to 0, and \(E(t)=\int_0^\infty g(\xi)e^{-t\xi}\,d\xi\). By Tonelli's theorem with the positive measure \(-dg\),
\[
 t\,E(t)=\int_0^\infty\big(1-e^{-tz}\big)\,\big(-dg(z)\big).
\]
So \(tE(t)\) is nondecreasing and concave in \(t\). Put \(B_i=t_iE(t_i)\). Since \(B_0\le B_1\) and \(1/t_0>1/t_1\), Chebyshev's inequality for sums and the concavity give
\[
 \begin{aligned}
 \vartheta_0E(t_0)+\vartheta_1E(t_1)
 &\le\big(\vartheta_0B_0+\vartheta_1B_1\big)\Big(\frac{\vartheta_0}{t_0}+\frac{\vartheta_1}{t_1}\Big)
 \le t\,E(t)\Big(\frac{\vartheta_0}{t_0}+\frac{\vartheta_1}{t_1}\Big)\\
 &=E(t)\Big[1+\vartheta_0\vartheta_1\frac{(t_1-t_0)^2}{t_0t_1}\Big]\ \le\ \Big(1+\frac1{6560}\Big)E(t).
 \end{aligned} \tag{6}
\]
In the last step \(\vartheta_0\vartheta_1\le1/4\) and \(t_1/t_0\le41/40\). Since \((r-1)^2/r\) is nondecreasing for \(r\ge1\), \((t_1-t_0)^2/(t_0t_1)\le1/1640\). The convex function \(N_*\) is at most its linear interpolation between \(t_0\) and \(t_1\), so \(N_*(t)\) is at most \(X-\beta_*\) times the left side of (6). Add \(\beta_*E(t)\). \(\square\)

For the 22 rows and for both values of \(\beta_*\), \(0<\delta<2m\). The programs check this with fractions.

## 2. The improved rows

**Proposition 2.** Let \(\beta\) be one of the 22 values, with \(m\), \(\sigma\) and \(\delta\) as above. Then the row \((m',0,\sigma',0)\) with
\[
 m'=\frac{2m-\delta}{2+\delta},\qquad \sigma'=\frac{2\sigma}{2+\delta} \tag{7}
\]
satisfies (G+) of [SB, §10.1], in all corridors.

*Proof.* If one side of the box is zero, then \(I=F=0\) and the inequality holds. Otherwise take the conventions of [PM, §1], so that an integral sign without limits stands for the integral over \(\mathcal R\) and over \(p,q\).

**The term that remains.** In [PM, §2] the integral on the left of [PM, (11)] is written as the integral of \(1/d\) times the expression [PM, (12)]. This expression is affine in the fields of the past, and at almost every point of \(\mathcal R\) it is an average of its values at pure pairs. For a pair of the first kind with \(t<\infty\) it is \(\Pi\), with the functions of [TP]. By [TP, Lemma 2] and the definition of \(V\), \(\Pi\ge\varepsilon-V\). So its integral over the marks with respect to \(d\nu=dp\,dq/d\) is at least
\[
 E(t)-N(t)\ \ge\ \delta\,E(t)=\delta\iint\Delta\,\frac{dp\,dq}d ,
\]
because \(\Delta=\varepsilon\) for this pair. For the pairs of the second kind exchange the axes. If \(t=\infty\), then \(\Delta=0\) and \(\Pi\ge0\). Since \(\Delta\) is also affine in the fields of the past, the average of these inequalities holds with the \(\Delta\) of the corridor. Integrate over \(\mathcal R\). With the cost estimate of [PM, §2] and [TP, (5)], and \(F-I=\int\mathcal D(e_p+r_q)\),
\[
 mF-I+\sigma T\ \ge\ \int\mathcal D\,\big[e_p+r_q-\beta+G_p(k)+G_q(\ell)\big]\ \ge\ \delta\int\frac\Delta d . \tag{8}
\]

**A lower bound for the last integral.** Take \(\varphi_p(k)=k\) in [PM, (3)] and in the identity with the axes exchanged. This gives
\[
 F-I=\int\mathcal D\,(e_p+r_q)=\int\big(\Lambda_pk+\Lambda_q\ell\big)\frac\Delta d .
\]
By [PM, (2)], \(\Lambda_pk+\Lambda_q\ell=1-\eta+d\,k\ell\), and \(I=\int\mathcal D\Delta=\int\eta\,\Delta/d\). Hence \(F=\int(1+d\,k\ell)\Delta/d\). Add \(I\) once more and use [PM, (2)] again,
\[
 F+I=\int\big[2-(1-p)k-(1-q)\ell\big]\frac\Delta d\ \le\ 2\int\frac\Delta d . \tag{9}
\]
From (8) and (9), \(mF-I+\sigma T\ge\delta(F+I)/2\). This is \(I\le m'F+\sigma'T\). \(\square\)

## 3. Evaluating the lower bounds

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 49 rows. The first 22 are the rows (7), in increasing order of \(\beta\). The other 27 are those of [TP, §4], in the same order and with their positive fourth coordinate. We keep the 50 partition points [TP, (10)]. The endpoint does not change, since it depends only on these points and on the second coordinates of the rows,
\[
 e_0=\frac{720507482334986011}{729092000000000000}<1 .
\]
Compute the quotient [PM, (25)] by the recursion of [PM, §8], with the same enclosures and rounding. Its lower bound, multiplied by \(10^{16}\) and rounded down, is

- \(4008016101093405\) with \(\beta_*\) as in (3),
- \(4008003873218346\) with \(\beta_*\) as in (4).

This proves (1) and (2). For (3) one also needs the constants \(M_J\), which are computed from the coefficients in `thirds/rows.json`. For (4) the 22 rows depend only on the table of [TP, §3].

The next table gives the constants for the choice (3). The columns \(\beta_*\) and \(\delta\) are rounded down, and \(m'\) and \(\sigma'\) are rounded up. The evaluation uses the exact fractions.

| \(100\beta\) | \(\beta_*\) | \(\delta\) | \(m'\) | \(\sigma'\) |
|---:|---:|---:|---:|---:|
| 3 | 0.029204867 | 0.000525120529 | 0.969482892051 | 0.00014373358228 |
| 6 | 0.056221164 | 0.000445999180 | 0.939567477248 | 0.00055187208902 |
| 9 | 0.081640849 | 0.000375436786 | 0.909641525161 | 0.00125387390351 |
| 12 | 0.105355246 | 0.000324538477 | 0.879694983326 | 0.00226208015197 |
| 15 | 0.127472994 | 0.000285998697 | 0.849735489030 | 0.00359174534279 |
| 18 | 0.148006918 | 0.000232876295 | 0.819788107244 | 0.00525840073793 |
| 21 | 0.167132586 | 0.000177584921 | 0.789841075607 | 0.00727706515311 |
| 24 | 0.184919671 | 0.000260054523 | 0.759771181772 | 0.00967289238771 |
| 27 | 0.201640355 | 0.000223330422 | 0.729806840754 | 0.01244089870368 |
| 30 | 0.217349651 | 0.000258874185 | 0.699779985421 | 0.01560704449304 |
| 33 | 0.236952201 | 0.000209823447 | 0.669824815801 | 0.01919225727239 |
| 36 | 0.259020922 | 0.000164390143 | 0.639865211161 | 0.02321399665905 |
| 39 | 0.283031586 | 0.000333633543 | 0.609731469793 | 0.02771561877111 |
| 42 | 0.307510180 | 0.000332041225 | 0.579737730975 | 0.03266182997072 |
| 45 | 0.333022590 | 0.000337983625 | 0.549738106949 | 0.03808168849511 |
| 48 | 0.359797226 | 0.000357853530 | 0.519728079971 | 0.04398598135467 |
| 51 | 0.388154572 | 0.000411079750 | 0.489693808521 | 0.05038299840297 |
| 54 | 0.416053485 | 0.000608270040 | 0.459556097877 | 0.05730972101594 |
| 57 | 0.443467686 | 0.000678718134 | 0.429514881163 | 0.06468715703593 |
| 60 | 0.469018043 | 0.000726498695 | 0.399491635577 | 0.07254573382387 |
| 63 | 0.493742660 | 0.000753040162 | 0.369484361637 | 0.08086868274973 |
| 66 | 0.520202476 | 0.000769570576 | 0.339484586038 | 0.08963825309325 |

**What the rows need.** The 22 rows depend on the analytic part of [PM] and [TP] and on the finite check of [TP, §3]. The table is the output of `thirds/quadrature.py`. The dependencies of the other 27 rows are those stated in [TP, §4] and [PM, §8]. Their proofs are in [B, §§1–6]. They use the estimate (A) of [U, §§1–4] with the certificates of [S], the reductions of [SB, §10], the finite check of [B, §5] with its subdivision trees and the bound \(\zeta(2)<329/200\).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B margins/verify.py
python3 -I -B margins/independent/check.py
```

The first program takes the values \(\sigma\), \(X\) and \(Y\) from `thirds/quadrature.py`, which stops if its results differ from them. It computes the 22 rows (7) for both choices of \(\beta_*\) with fractions and evaluates the two bounds with the functions of `thirds/verify.py`. The second program reads \(\sigma\), \(X\) and \(Y\) from the table in `thirds/article.md` and computes the constants of the intervals with `thirds/independent/quadrature.py`. It integrates \(K\) of [SB, Lemma 7] directly for both bounds, as in `thirds/independent/check.py`, with its own enclosures for the powers.

Neither program repeats the finite check of [TP]. For this run `thirds/quadrature.py`. They do not repeat the checks of the subdivision trees of [B] or of the certificates of [S] and [U], and they do not check the proofs of Sections 1 and 2. See `margins/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bounds (1) and (2) rely on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. They also rely on the analytic part of [PM] and [TP] and on the computer-checked inequalities of [TP], [S], [U] and [B]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[TP] A. Perez-Valseca. [*Three-piece weights and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.12.0/thirds/thirds.pdf), release 2.12.0.

[PM] A. Perez-Valseca. [*Paired marks and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.12.0/paired/paired.pdf), release 2.12.0.

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.12.0/sharper-bounds/sharper-bounds.pdf), release 2.12.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.12.0/supplement/supplement.pdf), release 2.12.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.12.0/updates/updates.pdf), release 2.12.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.12.0/boundary/boundary.pdf), release 2.12.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
