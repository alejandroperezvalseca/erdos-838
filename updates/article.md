# Updated bounds for the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

29 December 2026

Let \(f(n)\) be the least number of subsets in convex position that a set of \(n\) points in the plane with no three collinear can have. We include the empty set, singletons and pairs. Write \(c=\lim_{n\to\infty}\log_2 f(n)/(\log_2 n)^2\).

**Bounds.** The two articles [SB] and [S] in release 2.2.0 give \(0.395009<c\le0.44326\). We prove
\[
  0.39504 < c < 0.44320 .
\]
For the lower bound we use the margins in the numerical checks of [S] to strengthen the fourth row of the growth inequality. We then adjust the partition points. For the upper bound we replace the schedule in [SB, §16]. Neither argument uses the other bound. All decimals in inequalities are exact.

## 1. The fourth row and the margins in the controls

We prove (G+) of [SB, §10.1] for the row
\[
 (m,a,\sigma,L)=(2494/10015,1730/2003,0,1730/2003).
\]
Throughout the energy calculation retain the original \(a=0.865,\ \epsilon=0.0015,\ m_0=0.2485\) and polynomial \(Z\) of [S]. Locally put \(F=\iint D,\ P=\iint Dh,\ B=\iint h/d\). Write \(\mathcal E^0=\mathcal E-\epsilon B\) with \(\mathcal E\) as in [S, (1)]. For a lower bound on \(\mathcal E^0\) we may drop the remaining nonnegative term \(\epsilon\iint k\ell h\), as in [S, §4]. Our target for each pair of cutoffs is
\[
 \mathcal E\ge\Delta F+\epsilon P,\qquad \Delta=0.0006. \qquad\text{(A)}
\]
The right side is affine in each profile separately, so [S, §2] transfers (A) to the original profiles. Spatial integration takes \(F\) to \(\ln C\) and \(P\) to \(I=D_{\mathrm{tot}}-\ln C\). By the divergence identity and the flux and jump calculation in [S, §1],
\[
 (1+\epsilon)I\le(1/4-\Delta)\ln C+a\mathcal B+aE .
\]
Division gives the stated row. Since \(P\le B\), the stronger estimate \(\mathcal E^0\ge\Delta F\) also suffices for (A).

**Quadrature.** Use units of \(10^{-6}\) per unit mass. In [S, §5] subtract \((550+d')10^{-6}D\) before estimating the error, for \(0\le d'\le290\). The affine coefficient is still bounded by 2 in the complex estimate and by 1 on the real axis. Expanding in powers of \(1-e\) at each endpoint gives sums of absolute coefficients below 24 for \(Z\) and 76 for \(\zeta\). With \(|1-e|\le1\) and \(|p|+|1-p|\le\sqrt 2\) this gives 34 and 108. The majorant before the factors of 36 is \(2+69\cdot53/2+34\cdot40+108\cdot15/2<4100\), so the frequency error is less than 22 units.

In [S, §5.2] a shift \(z\in[0,h_x]\) to the right retains at least \(e^{-2z}\) of each mass with its Jacobian. Integrating before comparing with the cell replaces \(e^{6h_x}\) by \([2h_x/(1-e^{-2h_x})]^3\). On the same triple of marks the factor of \(b_p L\) is \(((a-Z)h_p^2-Zh_ph_z)/2\), of modulus at most \(a/2\). The two orientations together give \(a\cdot380000+30\cdot6000<510000\). The contribution of the six strips is less than 20 units. The total loss is below 42 units of continuous mass.

**Controls.** In each of the 139 first-pass tables of [S, §13], take the recorded binary minimum over strong controls and splits at each weak index \(j\). Subtract the applicable debit in [S, (12)] before minimizing over each class. Read the hexadecimal minima as exact binary fractions. The table gives the floor of each minimum excess in millionths. The first pass covers 493 tangent controls and 71,978 pairs, with 2,621,138 lower bounds. Both sets of audited tables give the same three floors. To verify the underlying bounds, recompute the rows as in [S, §13].

| Capacity \(g\) | Weak indices | Floor of excess |
|---:|---:|---:|
| \(1\) | \(j=0\) | 324 |
| \(1\) | \(j\ge68\) | 1587 |
| \(1/40\) | all | 4129 |

None of the six pairs in [S, §12.3] belongs to these classes. Elsewhere we use the original checks, including the supplementary pass for those pairs.

## 2. Combining the two densities

By [S, (11)–(12)], \(F_I/F>0.996\) since \(\mathcal L\ge0.7515(F-F_I)\) and \(d_b\le2620\). Omit zero masses throughout. On the 205 marks this leaves 320 extra units per full mass in the first class and 1500 in the other two, beyond the 555 units and reserves in (12). The allowance in [S, §6.2] still covers the extension in [S, §8].

In each orientation, as in [S, §7.1], keep \(g=1/40\) throughout mixing and interpolation when \(\gamma\le1/40\), and use \(g=1\) otherwise. For each interpolating weak control of scale \(0<t<10^{-6}\) retain 310 extra units from the zero endpoint for either cap. Even with the strong reserve the target is at most \((555+310+1900)10^{-6}=0.002765\). Replacing \(0.7525\) by \(0.754265\) in [S, §7.2] gives \(126.139210925<128\). This step concerns individual controls only. The strong interpolation in [S, §7.2] preserves the smaller of the two gains at the endpoints. Mass is affine and the cost per unit decrease in mass is at most \(m_0\) for any nonnegative target.

For \(g=1/40\) at least 310 units remain uniformly. In [S, §7.1] with \(i\le120\), both ends have 320 if \(j=0\) or \(j\ge68\). Otherwise \(t_j<0.1\), so \(1-f(y)\le y\) bounds the mixed mass by 1.0025 times that at zero. Use \(320(39/40)>310\cdot1.0025\). Controls 121–124 have more, and omitting 125 when applicable costs at most \((128+0.001)/11!<4\cdot10^{-6}\).

For \(g=1\) use only the original margin for \(0<v<0.1\) before interpolation. The exponential mixture in [S, §6] retains 320 at weak scale \(v=0\) and 1500 for \(v\ge0.1\) before interpolation, since \(10^{-6}e^{72H}<0.1\) forces \(j\ge68\) in the latter case. We use only 1000 in the latter case. The step from 551 to 550 in §6.2 allows the same extra up to 1500 on both sides. Relative mass variation is at most \(1.5\cdot10^{-10}\), with change below \(120e^{-50}\) at infinity, and the real linear coefficient still has modulus at most 1.

**Box and faces.** For the first component of the second split in [S, (4)], write \(A=\alpha e^{-s\gamma}S_s\) for its discrete mass at weak scale zero and \(F_A\) for its actual mass, where \(S_s=\sum w_pw_q e^{-s\mu_p}/d(p,q)\). Primes interchange axes. Measure extras above 550.

For \(t\ge0.1\), including infinity, the extra is at least \(290F_A\). For \(g=1\) there is an atom of weight \(\alpha\) at zero. On the remaining part of weight \(\gamma\), \(v=\min(t,T)\) for \(T\) exponential of rate \(\alpha\). With conditional probability at least 0.9 we have \(v\ge0.1\) and mass at least \(A\). Below 0.1 the mass is at most \(1.1A\) by \(U\le1+v\). Use \(0.9(1000-310)>0.1\cdot1.1\cdot310\). Replacing infinity by 2000 preserves this split. For \(t<0.1\) retain \(290\alpha A\) from the atom or the uniform gain, with \(A\le F_A\le1.1A\).

On a face the only remaining component has infinite weak scale. In the box subtract \(100F_A\), leaving at least \((290\alpha-110)A\). Take \(\alpha\ge1/2\). A deficit in the other component requires \(s<0.1,\ 290\gamma<110\). Then \(A\ge0.14\alpha S_0,\ A'\le\gamma S_0\). Indeed \(S_s\ge0.999\sum w_q/(s+2)\) by [S, §6.2], while \(d\ge\max(p,q)\) gives \(S_0\le2.4\sum w_p\) since \(\sum_{j\le i}w_j\le p_i h_x/(1-e^{-h_x})<1.2p_i\) by cell integration. Now
\[
 0.14(1-\gamma)[29(1-\gamma)-11]+\gamma(29\gamma-11)>0
\]
since the discriminant is negative. After quadrature \(\mathcal E^0/F\) is thus at least \(0.000608\) in the box and \(0.000798\) on the faces outside the tail.

## 3. Beyond the box, outside the tail

If \(s\gamma\ge9\) and \(t\alpha\ge9\), use [S, §4] with \(m_0-\Delta>0\) and \(2e^{-9}(1+\epsilon+0.741(3.72+3))<\epsilon\). If only \(s\gamma\ge9\), up to symmetry, set \(l=e^{-s\gamma}<0.000124\) and use a star for \(s=\infty\). Then \(D_R=D-(1-l)D_*\in[0,l/d]\) and \(\Delta J=\int(k_*-k)\le l(\alpha/\gamma)\int e^{-s\mu_p}dp\le l/9\).

Subtract \(1-l\) times the face value of \(\mathcal E^0-\Delta F\), reserving at least \((1-l)0.00019F_*\). In the first part of \(H_q\) this leaves the current \(b_q\) with \(T_R=\int D_R\,dp\), at cost at most \(0.4325\Delta J F_*\) by [S, (10)]. In the transpose the term with the new density is exact. The \(\epsilon\iint k\ell h\) remainder is nonnegative since \(k\ge(1-l)k_*\). The \(K,K',\zeta\) remainders are nonnegative by \(K_*=0,\ b_q\ge(1-l)b_{q,*},\ D\ge D_*\). In the \(Z\) term \(X-V_q\) increases by \(h_p\Delta J\) and its transpose is unchanged. Retain both \(Z\) terms with the current fields and the residual density \(D_R\).

Complete the squares as in [S, (5)] with \(D_R\), dropping \(X\ge0\). Use
\[
 (\int D_R h)^2\le T_R\int D_R h^2,\qquad V_q^2\le(J-\ln q)\int b_q h^2 .
\]
Monotonicity on 100 intervals of \(r\) at both endpoints of \(q\) gives \(Z(q,r)^2(1-r)/(2(a+Z(q,r)))\le0.045\). By the logarithmic estimate in [S, §4], the loss including \(-\iint D_R h\) is at most \(c_1 B\), where \(c_1=0.000124[1+0.045(5.2+0.7+3)]\). In the other orientation the corresponding infinite face has integral at most \(\ln 2\) when the weak profile goes to infinity.

Since \(P\le\min(B,(1-l)F_*+lB)\) and \(\epsilon(1-l)>c_1\), splitting at \(B=F_*\) gives \(\epsilon(B-P)-c_1B\ge-c_1 F_*\). Finally \(c_1+0.4325\cdot0.000124/9<(1-0.000124)0.00019\), within the reserve.

## 4. The tail

Split the extra target \(\Delta D+\epsilon Dh\) as in the first identity of [S, (4)]. For \(D_2\) all 4,096 cubic Bernstein coefficients in [S, §3.1] exceed \(0.0049>\Delta+\epsilon\). For \(D_1\) and \(\eta\ge8\), [S, §3.2] leaves \(m_0-c_*\) per unit mass. Otherwise divide by \(MR\) at fixed \(q\). Use [S, §§3.2–3.4] with \(U=0.01,\ g=1.0004,\ A_*=0.975,\ c_*=0.0062\). Here \(B(v)=1/(1+v)\), \(b=\int B(v)\,d\lambda(v)\) and \(b/g\le\bar b=\int Wh/R\le b\). We need \(\Delta+\epsilon\bar b\). For \(\vartheta=0\) the constant suffices. Infinite cutoffs follow by limits as in [S, §2].

**Small means.** Put \(w=B(v),\ L(v)=-\ln(1-0.9946w),\ K=0.4+0.3Z\). The positive semidefinite kernel of [S, §3.2] satisfies
\[
 R_0(0)<3.4,\qquad R_0(v)\ge K L(v),\qquad R_0(v+u)\ge0.4B(v)B(u).
\]
Indeed, with \(\ell_*=-\ln(1-w/1.02)\),
\[
 gR_0(v)=\tfrac12[0.975(a+Z)+(a-Z)w]\ell_*+w[Z\ln(1/w)-0.0062].
\]
The ratio \(\ell_*/L\) decreases because the ratio of the derivatives decreases. On the three intervals with endpoints \(0,0.4,0.9,1\) use lower bounds \(0.966,0.93,0.75\), the left endpoint in the coefficient of \(\ell_*\), and \(L\ge0.994w\). Check \(Z=0,0.741\). The last inequality uses \(\ell_*\ge w/1.02\) and \(B(v+u)\ge B(v)B(u)\).

For \(Zb\le0.15\) retain only \(-Zb(\ell-P_0)\) in [S, (6)] as a lower bound. By [S, §3.3],
\[
 \ell-P_0\le UI+\ln((1+v)/(v+(14/25)U/1.02))\le UI+L ,
\]
and \(ZbU\le\epsilon\). Use \(R_\eta\ge R_0\). Apply Cauchy with the atom at zero to a fraction \(0<t\le1\) of the kernel. With \(Y=\int R_0(v)\,d\lambda(v)\) this gives
\[
 tY^2/3.4-ZbY/K\ge-3.4(Zb/(2K))^2/t .
\]
The remaining kernel contributes \(0.4(1-t)b^2\), so it suffices that
\[
 m_0-(1+\epsilon)b+[0.4(1-t)-3.4(Z/(2K))^2/t]b^2>\Delta .\qquad\text{(B)}
\]

**Large means.** In [S, §3.4], all \(642\cdot27\cdot1474=25\,550\,316\) bounds exceed \(0.00008467\). The independent tail checker of [S] verified this strict inequality on 642 leaves, 27 Bernstein positions per leaf and 1,474 intervals per position, covering both signs. Bernstein averaging and averaging under \(\lambda/\vartheta\) preserve that margin. Add the following gains from three separate steps, writing \(j_*=\min(1/39,\eta/97.5)\).

1. In [S, (5)] use \(0.171(0.01+j_*)\) instead of \(c_*\), since \(j\le-\ln\alpha\le\gamma/\alpha\) and \(\gamma\le\eta/100\). Multiply the difference by \((b/g)^2\) using Cauchy.
2. Keep \(\alpha\) until \(\Gamma\ge\alpha\pi c(x+\eta)\) in [S, §3.2]. Before replacing the remaining measure by the exponential measure, use \(e^x c(x+\eta)\ge c(\eta),\ R\ge1/1.02\) and \(\alpha-A_*\ge(0.025-0.01\eta)_+\). The gain is
   \[
    (a+Z)(0.025-0.01\eta)_+c(\eta)(b/g)^2/(2\cdot1.02) .
   \]
3. In [S, §3.3] the available coefficient of \(\int\pi h\) is \(\epsilon e^\eta(1-\gamma q)/(\alpha R)\). Since \(1-\gamma q\ge\alpha,\ R\le1\) and \(\int\pi h\ge\int Wh=R\bar b\), the gain is at least
   \[
    \epsilon(e^\eta/R-1)\int\pi h\ge\epsilon(e^\eta-R)\bar b\ge\epsilon(e^\eta-1)b/g .
   \]

Thus the expression to test for large means is
\[
 \begin{aligned} &0.00008467-\Delta+\epsilon\big((e^\eta-1)/g-1\big)b
 \\ &\qquad+\left[c_*-0.171(0.01+j_*)+\frac{(a+Z)(0.025-0.01\eta)_+}{2\cdot1.02}c(\eta)\right](b/g)^2 .\end{aligned}
\]

**Joining the estimates.** Divide \([0,0.741]\) into 149 intervals, all of length 0.005 except the last. At the upper endpoint \(z\) take \(t=\min(1,2.92z/(2K(z)))\) in (B). Use bisection to find the largest multiple \(b_0\) of \(10^{-5}\) in \([0.19,0.30]\) passing (B) with \(zb_0\le0.15\). Monotonicity of \(Z/K\) and decrease in \(b\) cover \(b\le b_0\).

For \(b\ge b_0\) use the lower endpoint of \(Z\) in the second gain and check positivity of the displayed expression. After division by \(b\) the resulting function is increasing because the quadratic coefficient is nonnegative and the constant term is negative. It suffices to test \(b_0\). For \(\eta\ge1.5\) the third gain alone suffices with \(b\ge0.19\). Below 1.5 use \(c(\eta)\ge1-\eta/2+\eta^2/6-\eta^3/24\) and \(e^\eta-1\ge\eta+\eta^2/2+\eta^3/6\). Exact rational arithmetic gives degree-four Bernstein coefficients strictly above \(11\cdot10^{-6}\) on all 24 intervals of length \(1/16\) for each interval of \(Z\). This completes the proof of (A).

## 5. Evaluating the lower bound

Apply Lemma 7 of [SB] with the rows of [S, §14], replacing row four as in §1. The six knots in the \(\rho\) coordinate, in units of \(10^{-12}\), are
\[
 384851315781,\ 590173790123,\ 715648891795,\ 721006739045,\ 802827457964,\ 819617795544 .
\]
For consecutive knots \(x,y\), put \(v=y/x,\ m=i/j,\ N=10^{23}\). Check \(k^j\le N^jv^i<(k+1)^j\) by integer products. The lower numerators \(k\) in row order are

| Row | Exponent \(m\) | Lower numerator \(k\) |
|---:|---:|---:|
| 1 | \(14001/20000\) | 134893226985284649639097 |
| 2 | \(8001/20000\) | 108017027014201381267826 |
| 3 | \(2001/20000\) | 100074653265195158674450 |
| 4 | \(2494/10015\) | 102712967282269032015910 |
| 5 | \(1/5\) | 100414824214016081752769 |

In [S, §14] use \(k/N\) for \(v^m\) when bounding \(W,I\) below and \((k+1)/N\) when bounding \(W,H\) above. In the denominator of the increment of \(H\) use \(2\sum_{r=0}^{29}1/((2r+1)3^{2r+1})\) as a lower bound on \(\ln 2\). The endpoint is \(u=1842098619006797/2003000000000000<1\). The rational lower quotient \(Q\) satisfies
\[
 39504034506101266040 < 10^{20}Q < 39504034506101266041 .
\]
With (A) established, the lemma gives \(c\ge Q>0.39504\).

## 6. A replacement schedule

We retain the lemmas of [SB, Part II] and the verification algorithm of [SB, §16]. The new file `updates/schedule.json` has \(H=2880,\ W=10^{14}\), 234 phases, 61,737 nonempty rule records, 809 schedule entries and 7,714 distinct endpoints including 0 and 1. The SHA-256 digest is

`d01d41558f4f8b0310ee00f7d1a82d736c652a0ec884f46aa4df420936a6eed5`

The launcher `updates/verify.py` checks the digest and calls either verifier from release 2.2.0. Both checked the rules, flows, entropy claims and \(F(x)\le x\) at every endpoint. Linearity covers the intervening intervals. Both gave
\[
 F(1)=287999999999678267548548442669/288000000000000000000000000000 .
\]
With \(\sum z(b^2-a^2)=735215157058759046566\), formula (48) of [SB] gives the cost
\[
 \begin{aligned} \frac{\sum z(b^2-a^2)}{2WH^2}+1-F(1)
 &=\frac{1148773682907206602322439015979}{2592000000000000000000000000000}
 \\ &<0.443199723344<0.443199724<0.44320 .\end{aligned}
\]
In both runs the launcher checked equality with this fraction and a cost strictly below \(443199723344/10^{12}\). This bounds the upper limit directly. We do not claim optimality.

**Reproduction.** With the audited 95-mark outputs and tail checks of [S], run the commands below from the repository root. See `updates/README.md` for the inputs and `updates/independent/README.md` for the second implementation of the new lower-bound calculations.

```sh
python3 -I -B updates/margins.py
python3 -I -B updates/margins.py --independent
python3 -I -B updates/estimates.py
python3 -I -B updates/evaluate.py
python3 -I -B updates/verify.py
python3 -I -B updates/verify.py --independent
```

**Status.** The lower bound relies on the construction and intermediate proof steps of Howe, Huffman, Kohlmeyer and Kruer [H] in an unrefereed manuscript. The upper-limit argument is independent of it. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the arguments, text, programs and certificates for this update and carried out internal checks. No human expert has reviewed this work. Neither improvement is formalized in Lean. The exact value of \(c\) remains open.

## References

[SB] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.2.0/sharper-bounds/sharper-bounds.pdf), release 2.2.0.

[S] A. Perez-Valseca. [*A stronger lower bound for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.2.0/supplement/supplement.pdf), release 2.2.0.

[H] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026.
