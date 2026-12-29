# Three-piece weights and the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. The constant of the title is \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bound.** This note continues [PM], which gives \(c\ge0.4001976159357835\) in release 2.11.0. We prove
\[
  c\ \ge\ 0.4007740732429933\ >\ 0.40077 . \tag{1}
\]
With the upper bound of [U, §6], which is unchanged, \(0.40077<c<0.44320\). The proof of (1) does not use the upper bound. The deduction of (1) from the rows uses intermediate steps of the unrefereed manuscript [H] through [SB, §§2–3 and Lemma 7]. All decimals in inequalities are exact.

**What changes.** The 22 rows of [PM] use a weight \(G_p(k)\) that decreases linearly to zero on \([0,\lambda_p]\). Here \(G_p\) is convex and piecewise linear, with possible changes of slope at \(\lambda_p/3\) and \(2\lambda_p/3\). This lowers the cost \(\sigma\) of all 22 rows. The main point is that the minimum over the two fields of the future can still be bounded using finitely many segments and two boundary estimates, although the slopes of \(G_p\) are no longer constant. Lemma 1 below gives the inequality that we need. The other 27 rows are those of [PM, §8], with all their dependencies.

We use the notation of [PM] throughout, and its analytic part. The finite check of [PM] is not used. Section 1 defines the weights, Section 2 finds the segments, Section 3 gives the constants and the finite check, and Section 4 evaluates (1).

## 1. Weights with three pieces

Fix \(0<\beta<1\) and put \(m=1-\beta\). Divide \((0,1)\) into finitely many intervals. On each interval choose constants \(\alpha_p,\lambda_p,\gamma_p,\theta_p\) that satisfy [PM, (6)], and two more constants \(u_p,v_p\) with
\[
 u_p,v_p\ge0,\qquad u_p+v_p<1,\qquad \alpha_p\Big(1+2u_p+\frac{v_p}2\Big)\le1 . \tag{2}
\]
The same constants are used for \(q\). Write \(w(x)=\max\{0,1-x\}\). In place of the function \(G_p\) in [PM, (7)] we take
\[
 G_p(k)=\alpha_p\Big[(1-u_p-v_p)\,w\Big(\frac k{\lambda_p}\Big)+u_p\,w\Big(\frac{3k}{\lambda_p}\Big)+v_p\,w\Big(\frac{3k}{2\lambda_p}\Big)\Big]. \tag{3}
\]
The functions \(\Gamma_p(k)=\int_0^kG_p\), \(\varphi_p=mk+\Gamma_p\) and \(\psi_p=\gamma_pk+\theta_p\Gamma_p\) are defined from \(G_p\) as in [PM, (7)], and \(\chi\) and \(\Pi\) as in [PM, (8)]. For \(u_p=v_p=0\) we recover the functions of [PM].

The function \(G_p\) is continuous, convex and nonincreasing. It is linear on each third of \([0,\lambda_p]\), and zero for \(k\ge\lambda_p\). Hence \(\Gamma_p\) is concave and nondecreasing, and for \(k\ge\lambda_p\) it is equal to
\[
 M_p:=\frac{\alpha_p\lambda_p(3-2u_p-v_p)}6\ \le\ \frac{\alpha_p\lambda_p}2\ \le\ \beta . \tag{4}
\]

**The criterion.** [PM, Proposition 2] holds for these functions with
\[
 \sigma\ge\sigma_*:=\int_0^1M_p\,dp \tag{5}
\]
in place of [PM, (10)]. Its proof uses the form of \(G_p\) only through these facts. The functions \(\varphi_p,\psi_p\) are continuously differentiable with bounded derivatives \(m+G_p\) and \(\gamma_p+\theta_pG_p\), and they vanish at 0. So [PM, Lemma 1] applies. In the estimate of the cost, \(\Gamma_p\) at the lower end of a section is at most \(M_p\).

## 2. Twenty-four segments

Fix \(p,q\in(0,1)\) and \(0<\varepsilon\le1\). As in [PM, §3] let \(\mathcal K\) be the region \(k,\ell\ge0\), \(\eta\ge0\), and let \(\mathcal Q=[0,\lambda_p]\times[0,\lambda_q]\subset\mathcal K\). The lines \(k=i\lambda_p/3\) and \(\ell=j\lambda_q/3\) with \(0\le i,j\le3\) divide \(\mathcal Q\) into nine rectangles. Let \(\mathcal S\) be the union of their sides. It consists of 24 segments, and on each of them \(\Pi\) is a quadratic function of \(k\) or of \(\ell\). Put
\[
 \begin{aligned}
 \Pi_1&=\varepsilon\Big[m+\gamma_p(1-\varepsilon-\varepsilon\kappa_p)+M_p\Big(\bar p+\theta_p\big((1-\varepsilon)\bar p-\varepsilon\,\omega_p\big)\Big)\Big],\\
 \Pi_2&=\varepsilon\Big[m-\gamma_q\kappa_q+M_q\big(\bar q-\theta_q\,\omega_q\big)\Big].
 \end{aligned} \tag{6}
\]
These are the values [PM, (14)] with \(\alpha_p\lambda_p/2\) and \(\alpha_q\lambda_q/2\) replaced by \(M_p\) and \(M_q\).

**Lemma 1.** Let \(0<\ell<\lambda_q\) with \(\ell\ne\lambda_q/3,\,2\lambda_q/3\), and put \(s=-G_q'(\ell)\). Then \(s>0\) and
\[
 0\ \le\ G_q(\ell)\,\big[\Gamma_q(\ell)-\ell\,G_q(\ell)\big]\ \le\ \frac{s\,\ell^2}2 . \tag{7}
\]

*Proof.* By (2) and (3), \(s\ge\alpha_q(1-u_q-v_q)/\lambda_q>0\). The tangent to the convex function \(G_q\) at \(\ell\) is at most \(G_q(\lambda_q)=0\) at the point \(\lambda_q\). So \(G_q(\ell)\le s(\lambda_q-\ell)\le s\lambda_q\). The largest value of \(-G_q'\) is the one on the first third, which is \(\alpha_q(1+2u_q+v_q/2)/\lambda_q\le1/\lambda_q\) by (2). Integration by parts gives
\[
 0\ \le\ \Gamma_q(\ell)-\ell\,G_q(\ell)=\int_0^\ell z\,\big(-G_q'(z)\big)\,dz\ \le\ \frac{\ell^2}{2\lambda_q}.
\]
Multiply the two bounds. \(\square\)

**Lemma 2.** On \(\mathcal K\)
\[
 \Pi\ \ge\ \min\Big\{\Pi_1,\ \Pi_2,\ \min_{\mathcal S}\Pi\Big\}.
\]

*Proof.* **Reduction to \(\mathcal Q\).** The first two steps of the proof of [PM, Lemma 3] apply. On the curve \(\eta=0\) they use that \(\Gamma_p\) is concave and that \(\Gamma_p(1/\bar p)=M_p\), which gives \(\Gamma_p(k)\ge\bar pk\,M_p\) for \(0\le k\le1/\bar p\), and the same for \(q\). Outside \(\mathcal Q\) they use that \(G_p=0\) for \(k\ge\lambda_p\) and \(G_q=0\) for \(\ell\ge\lambda_q\).

**Inside the nine rectangles.** We show that \(\Pi\) has no local minimum in the interior of any of them. There \(G_p\) and \(G_q\) are linear. Put \(s_p=-G_p'(k)>0\), \(s_q=-G_q'(\ell)>0\) and \(\mu=1+(1-\varepsilon)\theta_p\). The derivatives in the proof of [PM, Lemma 3] keep their form with these slopes, so
\[
 \begin{gathered}
 0<\Pi_{kk}\le\varepsilon(1+\theta_p)\,s_p\Lambda_p,\qquad 0<\Pi_{\ell\ell}\le2\,s_q\Lambda_q,\\
 \Pi_{k\ell}=\varepsilon\mu\,s_p\Lambda_q+s_q\Lambda_p+d\,J,\qquad J=\varepsilon(1+m)-(1-\varepsilon)\,G_q(\ell).
 \end{gathered} \tag{8}
\]

*The case \(J\ge0\).* The first two terms of \(\Pi_{k\ell}\) in (8) are positive. By the arithmetic–geometric mean inequality,
\[
 \Pi_{k\ell}^2\ \ge\ 4\,\varepsilon\mu\,s_ps_q\Lambda_p\Lambda_q\ \ge\ 2\,\varepsilon(1+\theta_p)\,s_ps_q\Lambda_p\Lambda_q\ \ge\ \Pi_{kk}\Pi_{\ell\ell},
\]
since \(2\mu\ge2\ge1+\theta_p\). If the second step is an equality, then \(\mu=\theta_p=1\), so \(\varepsilon=1\) and \(J=1+m>0\). In that case the first step is strict. So \(\Pi_{k\ell}^2>\Pi_{kk}\Pi_{\ell\ell}\).

*The case \(J<0\).* Then \(\varepsilon<1\). Suppose that \(\Pi_k=0\). As in [PM, §3] this gives
\[
 \varepsilon\varphi_p'+\varepsilon(1-\varepsilon)\psi_p'-\chi\ \ge\ -\frac{\varepsilon\,d\,\varphi_q}{\Lambda_p},
 \qquad\text{and so}\qquad
 J\ \ge\ \varepsilon\Big(\varphi_q'-\frac{d\,\varphi_q}{\Lambda_p}\Big),
\]
because \(J\) is the left side of the first inequality plus \(\varepsilon\varphi_q'\). We have \(\varphi_q=\ell\varphi_q'+\Gamma_q-\ell G_q\), \(\varphi_q'\ge0\) and \(d\ell\le\Lambda_p\). With (7) and \(G_q(\ell)>0\),
\[
 d\,J\ \ge\ -\frac{\varepsilon\,d^2\,\big[\Gamma_q(\ell)-\ell\,G_q(\ell)\big]}{\Lambda_p}\ \ge\ -\frac{\varepsilon\,s_q\,(d\ell)^2}{2\,\Lambda_p\,G_q(\ell)}\ \ge\ -\frac{\varepsilon\,s_q\Lambda_p}{2\,G_q(\ell)}\ \ge\ -\frac{1-\varepsilon}2\,s_q\Lambda_p .
\]
The last step holds because \(J<0\) gives \((1-\varepsilon)G_q(\ell)>\varepsilon(1+m)>\varepsilon\). Therefore
\[
 \Pi_{k\ell}\ \ge\ \varepsilon\mu\,s_p\Lambda_q+\frac{1+\varepsilon}2\,s_q\Lambda_p>0,\qquad
 \Pi_{k\ell}^2\ \ge\ 2\,\varepsilon\mu(1+\varepsilon)\,s_ps_q\Lambda_p\Lambda_q\ >\ \Pi_{kk}\Pi_{\ell\ell},
\]
since \(\mu(1+\varepsilon)-(1+\theta_p)=\varepsilon(1-\varepsilon\theta_p)>0\).

So the Hessian has negative determinant at every critical point inside a rectangle, and none is a local minimum. The minimum of \(\Pi\) on each rectangle is on its sides. \(\square\)

**The function \(V\).** At \(\varepsilon=0\), both values in (6) are zero and \(\Pi=\eta G_q(\ell)\ge0\), with equality at \(\ell=\lambda_q\) on \(\mathcal S\). Define \(V\) by [PM, (15)] with the values (6) and with \(\mathcal S\) in place of \(\partial\mathcal Q\). Then [PM, Lemma 4] holds. In its proof the coefficients of \(\varepsilon^2\) keep their form and sign, with \(M_p\) in place of \(\alpha_p\lambda_p/2\), and (4) gives \(\Pi_2\le\varepsilon(m+\beta)=\varepsilon\). As in [PM, §3], the criterion follows from \(N(t)\le E(t)\) for all \(t\ge0\), where \(N\) is defined with the new \(V\) and \(E\) is unchanged. [PM, §4] only uses the properties of \(V\) in [PM, Lemma 4], so it also applies.

## 3. The 22 rows and the finite check

**The constants.** The rows have the same values \(\beta=0.03,\,0.06,\,\dots,\,0.66\) and the same 55 intervals [PM, (18)] as in [PM, §5]. The file `thirds/rows.json` has one list for each row, with \(100\beta\) and six groups of six integers. Its SHA-256 digest is

`60caf63630621c80bfebdbf80926277eb81e92a0ef359ac8db6a4a2e82bb3600`

Each group gives the Bernstein coefficients of a polynomial of degree at most five in units of \(10^{-7}\), as in [PM, §5]. Evaluate the six polynomials at the same point \(z\) as there, which is the midpoint of the interval, or 1 for the last interval if \(100\beta\ge54\). Divide the second value by \(2-z\) and round the results to multiples of \(10^{-7}\) as in [PM, (19)]. This gives \(\alpha_p,\lambda_p,\gamma_p,\theta_p,u_p,v_p\), in this order. They satisfy [PM, (6)] and (2). Let \(\sigma\) be the integral in (5) rounded up to a multiple of \(10^{-14}\).

**Proposition 3.** For each of the 22 values of \(\beta\) the row \((1-\beta,0,\sigma,0)\) with this \(\sigma\) satisfies (G+), in all corridors.

The proof is the finite check of [PM, §§6–7] with the new function \(V\). The results are in the next table, with the same columns as in [PM, §5].

| \(100\beta\) | \(10^{14}\sigma\) | Largest quotient at a node | \(t\) | Quotient for \(t\ge2^{20}\) |
|---:|---:|---:|---:|---:|
| 3 | 14377132100 | 0.999326995 | 0 | 0.973022046 |
| 6 | 55199515626 | 0.999410222 | 43/41943040 | 0.990065710 |
| 9 | 125410927870 | 0.999484648 | 41/167772160 | 0.987816980 |
| 12 | 226244721799 | 0.999539153 | 0 | 0.997979970 |
| 15 | 359225896003 | 0.999581058 | 57/2621440 | 0.998473709 |
| 18 | 525901301637 | 0.999637302 | 11/655360 | 0.997911649 |
| 21 | 727771130163 | 0.999695500 | 59/5242880 | 0.996806317 |
| 24 | 967415012742 | 0.999615754 | 3/524288 | 0.996449602 |
| 27 | 1244228791926 | 0.999655021 | 0 | 0.996293359 |
| 30 | 1560906462350 | 0.999621877 | 0 | 0.998264785 |
| 33 | 1919427076517 | 0.999673908 | 0 | 0.997632767 |
| 36 | 2321590473517 | 0.999722698 | 79/20480 | 0.997417617 |
| 39 | 2772024220116 | 0.999557140 | 0 | 0.998259393 |
| 42 | 3266725250774 | 0.999562463 | 7/640 | 0.998449659 |
| 45 | 3808812398867 | 0.999560410 | 11/512 | 0.998455670 |
| 48 | 4399385162403 | 0.999544624 | 7/256 | 0.998469447 |
| 51 | 5039335411818 | 0.999495728 | 51/1280 | 0.998624205 |
| 54 | 5732715090910 | 0.999302820 | 352/5 | 0.999100945 |
| 57 | 6470910920921 | 0.999236561 | 29/640 | 0.998934365 |
| 60 | 7257208601435 | 0.999192682 | 51/1280 | 0.998263183 |
| 63 | 8089913143273 | 0.999169913 | 1/20 | 0.997489219 |
| 66 | 8967274457428 | 0.999157418 | 51/640 | 0.996744908 |

The quotients are rounded up to multiples of \(10^{-9}\). The table gives the largest \(t\) attaining the rounded maximum among the nodes. Those at the nodes are at most \(0.999825\), as [PM, (17)] requires, and those for \(t\ge2^{20}\) are less than 1.

**What changes in the check.** For fixed constants and fixed \(k,\ell\), the numbers \(G_p(k)\), \(\Gamma_p(k)\), \(G_q(\ell)\), \(\Gamma_q(\ell)\), \(M_p\) and \(M_q\) do not depend on the marks. So \(\varepsilon-\Pi\), \(\varepsilon-\Pi_1\) and \(\varepsilon-\Pi_2\) depend on the marks as in [PM, §6], and [PM, (20), Lemma 6 and (21)] apply with \(\mathcal S\) in place of \(\partial\mathcal Q\). By [PM, (13)], \(\eta\ge0\) on \(\mathcal Q\). Only the tables of \(\widehat V\) in [PM, §7] have to be computed in a new way.

At \(k=0,\ \lambda_p/3,\ 2\lambda_p/3,\ \lambda_p\) the values of \(G_p\) are
\[
 \alpha_p,\qquad \frac{\alpha_p\,(4-4u_p-v_p)}6,\qquad \frac{\alpha_p\,(1-u_p-v_p)}3,\qquad 0 . \tag{9}
\]
At the midpoints of the thirds they are the means of two successive values. The trapezoidal rule with step \(\lambda_p/6\) gives the exact values of \(\Gamma_p\) at the seven points \(i\lambda_p/6\). For each vertex, and for \(\varepsilon=j/48\) with \(1\le j\le48\), the program evaluates \(\Pi\) at the ends and the midpoint of each of the 24 segments. With \(\Theta=64000^2\) and the four numbers of [PM, (20)] rounded up to multiples of \(1/\Theta\), these values and \(\Pi_1,\Pi_2\) are integers after multiplication by
\[
 864\cdot48^2\cdot\Theta\cdot10^{35}.
\]
The minimum on each segment is found from its three values by the rule of [PM, §7], with the same check of convexity, and is rounded down. Subtracting the least of the 24 results and the two boundary values from \(\varepsilon\) gives an upper bound for \(\widehat V\). The bound is rounded up to a multiple of \(2^{-84}\), and the program checks that it is between 0 and 4.

Everything else is as in [PM, §7]. This includes the grids with \(2617\times1857\) cells, the weights, the bounds for the exponentials, the 1682 nodes, the sums in base \(2^{176}\), the two strips and the bound [PM, (23)] for \(t\ge2^{20}\). This proves Proposition 3.

## 4. Evaluating the lower bound

We retain the local inequality (A) with the certificates of [S] and [U]. Apply [SB, Lemma 7] with 49 rows. The first 22 are those of Proposition 3, in the order of the table. The other 27 are the rows in items 2 and 3 of [PM, §8], in the same order. They are the last 12 of the 14 rows [B, (8)] and the 15 rows [B, (13)], and they keep their positive fourth coordinate \(L\).

**What the 27 rows need.** Their dependencies are those stated in [PM, §8]. Their proofs are in [B, §§1–6]. The 12 rows use the estimate (A) of [U, §§1–4] for a scaled past, with the certificates of [S]. The 15 rows use the reductions of [SB, §10] and the finite check of [B, §5] with its subdivision trees. Both groups use the calculations at the gates in [SB, §10.3] and the bound \(\zeta(2)<329/200\), which is verified in [PM, §8]. As in [PM], these rows are proved for regular corridors, which is enough for [SB, Lemma 7] because they have \(a>0\). The new rows have \(a=0\) and hold for all corridors.

The 50 successive values of \(\rho\) at the partition points, in millionths, are
\[
 \begin{gathered}
 91171,\ 153354,\ 200771,\ 240187,\ 275365,\ 307751,\ 338097,\ 367701,\ 394501,\ 421184,\\
 447309,\ 472856,\ 499399,\ 522407,\ 545807,\ 568600,\ 590757,\ 613676,\ 632139,\ 651254,\\
 669069,\ 685673,\ 734812,\ 736605,\ 742680,\ 748182,\ 753174,\ 757760,\ 764273,\ 770907,\\
 777618,\ 784380,\ 791197,\ 798121,\ 805247,\ 805960,\ 808510,\ 810988,\ 813366,\ 815637,\\
 817789,\ 819814,\ 821701,\ 823437,\ 825011,\ 826409,\ 827618,\ 828621,\ 829205,\ 830219 .
 \end{gathered} \tag{10}
\]
With these values the recursion of [PM, §8] gives
\[
 e_0=\frac{720507482334986011}{729092000000000000}<1 ,
\]
as [SB, Lemma 7] requires. The final value of \(\rho\) is \(0.830219\). The lower bound for the quotient [PM, (25)], with the same enclosures and rounding, multiplied by \(10^{16}\) and rounded down, is \(4007740732429933\). This proves (1).

**Reproduction.** Run the following commands from the root of the repository. They need Python 3.10 or later with its standard library.

```sh
python3 -I -B thirds/quadrature.py
python3 -I -B thirds/verify.py
python3 -I -B thirds/independent/quadrature.py
python3 -I -B thirds/independent/check.py
```

The first program makes the finite check of Section 3 with integers and fractions. It also checks [PM, (6)] and (2) for all intervals and the sums \(\sigma\). It stops if a value differs from the table of Section 3. The second computes the 49 rows, the endpoint \(e_0\) and the final quotient. It assumes the 22 new rows once the first program has checked them. For the 12 rows [B, (8)] it repeats the calculations of [B, §4].

The third program is a separate version of the finite check, adapted from the one of [PM]. It uses \(2966\times2113\) cells, tables with 52 steps in \(\varepsilon\) and the step \(1/144\) in [PM, (23)]. It computes its own tables and weights. The fourth is a separate evaluation. It integrates \(K\) of [SB, Lemma 7] directly, with functions of `boundary/independent/check.py`. It confirms \(e_0\) and obtains the same values of \(\sigma\) in all 49 rows. See `thirds/independent/README.md` for the methods of both programs.

These programs do not repeat the checks of the subdivision trees for the rows of [B] or of the certificates of [S] and [U]. No program checks the proofs of Sections 1 and 2, or those of [PM, §§1–6], beyond the finite computations named above. See `thirds/README.md` for the inputs and for the earlier checks on which the result relies.

**Status.** The bound (1) relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript, as described in [SB, §§1–2]. It also relies on the analytic part of [PM] and on the computer-checked inequalities of [S], [U] and [B]. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument and the programs. Claude (Opus 5.6) wrote this note from that argument. No human expert has reviewed this work. The improvement is not formalized in Lean. The exact value of \(c\) remains open.

## References

[PM] A. Perez-Valseca. [*Paired marks and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.11.0/paired/paired.pdf), release 2.11.0.

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.11.0/sharper-bounds/sharper-bounds.pdf), release 2.11.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.11.0/supplement/supplement.pdf), release 2.11.0.

[U] A. Perez-Valseca. [*Updated bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.11.0/updates/updates.pdf), release 2.11.0.

[B] A. Perez-Valseca. [*Boundary terms and the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.11.0/boundary/boundary.pdf), release 2.11.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
