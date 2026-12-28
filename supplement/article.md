# A stronger lower bound for the convex subset constant in Erdős problem 838

Alejandro Perez-Valseca

Supplement to *Sharper bounds*, version 2.1.0 [1] · 28 December 2026

Let \(f(n)\) be the least number of subsets in convex position of a set of \(n\) points in the plane with no three collinear. We count the empty set, singletons and pairs. A subset is in convex position if none of its points lies in the convex hull of its other points.

**Theorem.** The convex subset constant satisfies
\[
 c=\lim_{n\to\infty}\frac{\log_2 f(n)}{(\log_2 n)^2}>0.395009 .
\]
Part I of [1] gave \(c>0.393634\). Its proof bounds the growth of a mass on families of paths in a corridor as the scale changes and the gates of the corridor open. Each row of (G+) gives a trade-off between these two operations. In the list of five rows used in [1, §10.10], we replace the fourth row \((3/10,11/10,0)\) by \((1/4,173/200,0)\) and adjust the partition points. The proof is independent of the upper bound in Part II of [1]. The exact value of \(c\) remains open.

**Method.** In the energy argument of [1, §10.3] we add two currents, one for each axis. We weight each by a polynomial in the past deficit, retaining information about the past when we bound the contribution from the future. We reduce the resulting inequality to a grid of 95 marks on each axis. A single random variable rounds both lists of deficits while preserving their order. Transfers between the two orientations then let us minimize one row at a time by dynamic programming.

**Reading guide.** In [1], Lemma 6 is in §§8–9, (G+), (36a) and Lemma 7 in §10.1, (36d) and (36e) in §10.3, Lemma 7A in §10.4 and (36j) and (36k) in §10.6. In Section 1, equation numbers 19 through 26 refer to §§6–7 of [1]. In Sections 11 and 12, (19) and (20) refer to the formulas in this supplement.

**Status.** The proof uses Part I of [1] and the construction of Howe, Huffman, Kohlmeyer and Kruer [2], including steps inside the proofs in their unrefereed manuscript. Two separately written programs verified the inequalities on the 95 marks. Section 13 reports the results and the scope of the checks. Alejandro Perez-Valseca chose the problem and directed the research. OpenAI Codex (GPT-6.3-Astra) developed the argument, wrote the text and programs, and carried out the internal review of this supplement. No human expert has reviewed this work. The proof has not been formalized in Lean.

## 1. Input and sufficient criterion

We assume the corridor results of Sections 4 to 8 of the lower bound in [1], together with the first variation formula for a gate, the energy inequality before discarding the remaining outflows, the law of the future and the weight lemma with widening in Section 10 of [1]. We specify what we use and give the additional identities. All decimals in inequalities are rational. Logarithms are natural except in the definition of the constant and in entropies measured in bits.

We prove (G+) for the row
\[
 m=1/4,\quad a=173/200,\quad \sigma=0,\quad L=a .
\]
That is, in regular corridors,
\(D_{\rm tot}-F\le mF+a\mathcal B+aE\), where \(F=\ln C\), \(\mathcal B\) is the derivative of \(F\) when both walls move outwards by half a unit per unit of the parameter, and \(E\) is the sum of the extreme lengths on the four sides. Put
\[
 \epsilon=3/2000,\qquad m_0=m-\epsilon=497/2000.
\]
The polynomial \(Z(p,e)\) interpolates linearly in \(p\) between the following two rows of degree-five Bernstein coefficients in \(e\), in increasing order of index,
\[
 10^{-5}\begin{pmatrix}0&26299&26299&26299&74073&74073\\
 0&22868&22868&50527&74073&74073\end{pmatrix}.
\]
Write \(\zeta=\partial_e Z\). We have \(0\le Z\le0.74073<a,\ 0\le\zeta\le2.4\).

The marks are \(0<p,q<1\). The initial measure is Lebesgue measure in each mark. Let
\[
 \mu_p=(1-p)/p,\quad d(p,q)=1-(1-p)(1-q),\quad x_p=\ln(p/(1-p)).
\]
In the open rectangles the past deficits have the representations
\[
 e_p=\int(1-e^{-T\mu_p})\,d\nu(T),\qquad
 r_q=\int(1-e^{-T\mu_q})\,d\nu'(T),\qquad h_{pq}=1-e_p-r_q ,
\]
with positive measures of masses \(\theta,1-\theta\), respectively, on \([0,\infty]\). In (22) we use the subdistributions of the past multiplied by \(V/Z_{\rm total}\), bringing their masses up to \(1-P_0,P_0\) by adding an atom at infinity to each. Thus \(h\) is nondecreasing in each mark and \(0\le h\le\min(1-e_p,1-r_q)\). Write \(f=1-e_p\) and \(f'=1-r_q\) for the two fields of (22). Here a prime on a field interchanges the axes.

The future profiles are \(k(p),\ell(q)\). Define
\[
 b_p=(1-p)/d+\ell(q),\quad b_q=(1-q)/d+k(p),\quad
 D=\frac{1-(1-p)k(p)-(1-q)\ell(q)}{d}-k(p)\ell(q).
\]
Each of \(b_p,b_q\) depends on both marks. Write
\(S_p=\int D\,dq,\ T_q=\int D\,dp,\ J=\int k,\ j=\int\ell\).
For fixed \(q\) use \(\langle\ \rangle=\int_0^1 dp\), \(h_p=h_{pq}\),
\(Z_q=Z(q,r_q),\ \zeta_q=\zeta(q,r_q)\) and
\[
 \begin{split}
 L(p,z)&=(k(z)-k(p))/(p-z)+k(p)k(z),\qquad K_p=\int L(p,z)\,dz,\\
 X(p)&=\int(h_p-h_z)\big[1/(p-z)-k(z)\big]\,dz,\qquad V_q=\langle b_qh_p\rangle .
 \end{split}
\]
Quotients on a diagonal are evaluated by taking limits. We have \(K_p=\partial_x k(p)\ge0\) in spatial coordinates \((x,y)\) by (36d). Also \(X=\partial_x f\ge0\). To see the identity, extending the past of \(X\) infinitesimally adds a duration \(w\). If that arrival was ahead by \(T\), the term in \(Y_p\) survives as long as \(w<T\). On applying (19) with an exponential of mean \(z\), its new contribution is
\[
 \int_0^T e^{-\mu_z w-\mu_p(T-w)}\,dw/z
 =p(e^{-\mu_p T}-e^{-\mu_z T})/(p-z).
\]
Subtracting \(Y_p\) and dividing by \(z\) gives
\((Y_p-Y_z)/(p-z)-Y_z/z\). By (26) with the axes interchanged, the crossing contributes to \((P_0)_x\) the integral of \((V/Z_{\rm total})(1+zk(z))Y_z/z\). We also use \(V_x=-JV\) for the future mass. This gives the formula for \(X\). The singularities are controlled as in (25) and (26), using the last segment of the past to bound the integral of \(|\ln T|\) near zero. The sign follows from \(k(z)\le1/(1-z)\) and the monotonicity of \(h\).

To reach the traces it suffices to apply this equality on compact subsets of each open segment of a horizontal section. For each mark the integral of \(X=\partial_x f\) over any such compact interval is at most one, since \(X\ge0\) and \(0\le f\le1\). Taking an increasing limit gives the same bound on the whole segment. In the integral involving \(D h\) we can then use \(D h\le1/d\), which is integrable in the marks. The argument on vertical sections is the same. Thus the divergence can be integrated up to the sides without requiring the local bounds on logarithmic moments to be uniform there.

The required local test, with the transposed row \(H_p\) defined by also interchanging the deficits, is
\[
\begin{split}
 H_q={}&\tfrac12(a+Z_q)T_q\langle b_q h^2\rangle
   +\tfrac12(a-Z_q)\langle b_p K_p h^2\rangle
   +\tfrac12\zeta_q V_q\langle D h^2\rangle
   + Z_q\langle D h(X-V_q)\rangle,\\
 \mathcal E={}&\iint [(m_0-h)D+\epsilon(1/d+k\ell)h]
           +\int H_q\,dq+\int H_p\,dp\ \ge 0.                    \tag{1}
\end{split}
\]
Count the part affine in \(h\) once.

### Why the criterion suffices

In (36e) start with \(a\) times the divergence of the currents for \(P_2(f)=f(1-f)\) and \(P_2(f')\). Add
\[
 \partial_y\iint DZ(p,e_p)h^2+\partial_x\iint DZ(q,r_q)h^2 .
\]
By (20) and (23) we have
\(\partial_y D=b_p S_p-b_q K'_q\),
\(\partial_y e_p=\int b_p h\,dq\) and \(\partial_y f'=X'(q)\). Adding both orientations and integrating in the marks, the regular part of the new divergence is \(2\int H_q+2\int H_p\). On a jump line of \(k\) the singular density is \(b_p(a-Z_q)h^2\) times the nonnegative jump. On a jump line of \(f\) the only addition is the change in \(D Z_q h^2\), which is nonnegative. Indeed, when \(X\) is released after a gate from \(Y\), the past arrival time of \(X\) rises at most to the time of the earlier point of \(Y\) that imposes the wait. If it changes, it remains below the current arrival time of \(Y\). The sign and total time are preserved and the exponential factor in (22) increases. Treat the transposed jumps in the same way. Regularity separates lines of the same axis, and the piecewise integration in (36e) precludes additional point masses.

The inflows of the added currents are subtracted and are nonnegative. On a horizontal outflow segment the cost is at most \(aS_p(P_2(f)+f^2)=aS_p f\) since \(h\le f\). At the final corner \(a k(p\mid x+,y) f\) suffices for the line term. These are the contributions of the first variation. At the outer outflows \(a\zeta(2)E\) suffices, where \(\zeta(2)\) here denotes the value of the zeta function. Thus the integrated sum of the \(H\) terms is at most \(a\mathcal B+aE\). The correction
\[
 (1/d+k\ell)h-D=(k b_p+\ell b_q)h-(e_p+r_q)D
\]
has spatial integral zero after integration in the marks. It is the divergence of \(k e_p,\ell r_q\) in \(y,x\), with zero data at both ends of each section. By (21) and (24), \(\int D=F\) and \(\int D h=D_{\rm tot}-F\) when the spatial variables are also integrated. This gives (G+) from (1).

## 2. Reduction to two cutoff parameters

In the row with \(q\) fixed put \(C_p=(1-q)/d(p,q)\), so that \(b_q=C_p+k(p)\), and put \(D_p=D(p,q)\). The symmetric kernel
\[
 N_{pz}=b_p L(p,z)+D_p(C_z+k(z))
     =\frac{D_p-D_z}{p-z}+D_p C_z+D_z C_p
\]
follows by substitution. It is nonnegative. The following form avoids differentiating the past profiles in the quadrature.
\[
 \langle D h(X-V_q)\rangle
  =\int D_p h_p^2(x_p-J)\,dp-\tfrac12\iint N_{pz}h_p h_z\,dp\,dz .       \tag{2}
\]
Indeed \(X-V_q=\int(h_p-h_z)/(p-z)\,dz-J h_p-\int C_z h_z\,dz\). Excluding \(|p-z|<\delta\) in the difference, symmetrizing the cross term and using the principal value \(x_p\) gives (2). The truncated value is dominated by \(-\ln(p(1-p))\). We use monotonicity of \(h\) in the original difference. The same identity holds for a partial density in place of \(D\), forming \(N\) by its second expression, provided the symmetrized quotient is integrable and we can pass to the limit in the truncation. We justify this below for (4). The sign of the partial kernel plays no role in the identity.

With \(B_z=C_z+k(z)\), \(C_0=\int C_z\,dz\), \(Z=Z_q,\zeta=\zeta_q\), we obtain
\[
\begin{split}
 2H_q={}&\iint N_{pz}\big[(a-Z)h_p^2-Zh_ph_z\big]\\
 &+(a+Z)\iint D_p B_z(h_z^2-h_p^2)
      +2Z\int D_p(x_p+C_0)h_p^2+\zeta\iint D_p B_z h_p^2 h_z .          \tag{3}
\end{split}
\]
This formula is linear in the density for fixed fields \(k,\ell\). Take the principal value giving \(x_p\) in (2) in the continuum, before discretizing. Apply quadrature to the already symmetrized expression. When regrouping the sums to obtain the weighted version of (3), evaluate both \(J\) and \(C_0\) with the same rule. The diagonal entry is \(N_{pp}=\partial_pD_p+2D_pC_p\), with \(q\) fixed, differentiating the dependence of the density on the mark before applying the weight. Direct discretization of the original definition of \(X\) would introduce a derivative of \(h\) on the diagonal and does not give this rule.

By Lemma 7A, for some \(0<\alpha<1,\ \gamma=1-\alpha\) the actual profiles are averages of
\[
 E_p=e^{-s(\mu_p+\gamma)},\quad E'_q=e^{-t(\mu_q+\alpha)},\quad
 k_s(p)=\frac{\alpha(1-E_p)}{1-\alpha p},\quad
 \ell_t(q)=\frac{\gamma(1-E'_q)}{1-\gamma q}.
\]
It suffices to prove (1) for all pairs \(s,t\ge0\). Indeed, as \(k\) varies with \(\ell\) fixed, \(D_p\) has slope \(-b_p\), \(N\) is affine by (2), and in the transposed row everything is affine in \(k\). The coefficient of \(k(p)k(z)\) in twice the row is
\[
 -b_p[(a+Z)(h_z^2-h_p^2)+\zeta h_p^2 h_z].
\]
After adding both orders it is nonpositive, since \(b_p\) decreases in \(p\). As \(k_s(p),k_s(z)\) increase with \(s\), their covariance is nonnegative. The energy of the average dominates the average energy. Then apply the same argument to the other axis. For each \(\gamma>0\) the single-cutoff kernel \(L\) is dominated by \(1/(\gamma\max(p,z))+1/\gamma^2\) by the integral formula in Section 5 of this supplement. This bound suffices for integration and for the divided differences when separating the products. We also use \(D\le1/d\) and the integrability of \(1/d\) with the logarithms. Even for cutoffs of infinite mean we need no interchange of limits without domination.

By symmetry assume \(\gamma\le1/2\) before splitting the densities. We will use the two identities
\[
 D=\frac{\alpha E_p/d+\gamma E'_q b_q}{1-\gamma q}
  =\frac{\alpha E_p(1+q\ell)+\gamma E'_q(1+p k)}{d},
 \qquad b_p=\frac{(1-\alpha p)/d-\gamma E'_q}{1-\gamma q}.              \tag{4}
\]
They follow from (36j). In the first split we also distribute the summands of \(b_p K_p\). We use the second split only after (3).

To check integrability in (2) it suffices, for fixed parameters \(0<\alpha,\gamma<1\), to write each summand in (4) as \(Y_p/d(p,q)\). Both \(Y_p\) and \(p\partial_pY_p\) are bounded uniformly in \(p,q\). Indeed the denominators \(1-\alpha p,1-\gamma q\) are bounded away from zero, \(p\partial_p E_p=(s/p)E_p\) is bounded by \(1/(\mathrm e\gamma)\) and we use the analogous estimate on the other axis. By the mean value theorem when \(p,z\) differ by a factor of at most two, and by boundedness elsewhere,
\[
 \left|\frac{Y_p-Y_z}{p-z}\right|\le \frac{C}{\max(p,z)} .
\]
Thus the second expression for \(N\) is bounded in absolute value by a constant times
\[
  \frac1{d(p,q)\max(p,z)}+\frac1{d(p,q)d(z,q)} .
\]
Both terms are integrable by \(\int_0^1 dp/d(p,q)=-\ln q/(1-q)\) and \(\int_0^1 dz/\max(p,z)=1-\ln p\). For the left side of (2) the law of the past gives \(p(1-p)|\partial_p h_p|\le1/\mathrm e\). On \(|p-z|\le p(1-p)/2\) this bounds the integral in \(z\) of \(|h_p-h_z|/|p-z|\) by a constant. Elsewhere \(0\le h\le1\) suffices and gives \(O(1+|\ln(p(1-p))|)\). These bounds allow passage to the limit in both orientations.

## 3. The tail \(s\ge100,\ \gamma\le1/40\)

Use the first split in (4), naming the terms \(D_1,D_2\) in that order. This section applies for arbitrary \(t\). We use
\[
 P(v)=\int_0^\infty \frac{e^{-vy}}{1+y}\,dy,\quad
 c(v)=\int_0^1e^{-vz}\,dz,\quad G(v)=\int_0^1\frac{1-e^{-vz}}z\,dz,\quad
 L_1(v)=\int_0^1\frac{e^{-v(1-z)}-e^{-v}}z\,dz.
\]
In \(P\) we require \(v>0\). Let \(\gamma_E\) be Euler's constant and put \(\eta=s\gamma,\ x=s\mu_p\). From (36k) and the estimate for \(K_p\) in [1, §10.7], which is independent of \(m,a\),
\[
\begin{split}
 J&=\ln s+\gamma_E-G(\eta)+e^{-\eta}P(s),\\
 K_p&=\frac{\alpha e^{-\eta}}{1-\alpha p}
     \big[L_1(x)+e^{-x}G(\eta)+(1-E_p)P(s)\big]\le(1+1/s)k(p).
\end{split}
\]
In the \(H_p\) orientation bound the two factors of the negative product by Cauchy's inequality and complete the square with the first term. This gives
\[
 H_p\ge-\frac{Z_p^2}{2(a+Z_p)}(-\ln p+j)\int D h^2\,dq,
 \qquad j\le-\ln\alpha\le1/39.                                         \tag{5}
\]
Charge this loss separately to \(D_1,D_2\). Reserve the term \(\epsilon\int h/d\) for \(D_1\) and omit the other positive term in \(\epsilon\).

### 3.1. The part proportional to \(b_q\)

Let \(r=r_q,\ L=-\ln q,\ C=J+L,\ b=V_q/C,\ F_2=\gamma E'_q/(1-\gamma q)\). Since \(J\) increases with \(\alpha,s\), it suffices for \(J>3.43\) to consider the corner \(39/40,40\), where \(J\ge\ln40-E_1(1)\), \(E_1(v)=e^{-v}P(v)\). We have \(E_1(1)\le(1+1/e)/(2e)\) by bounding \(1/(1+x)\) above by \(1-x/2\) on \([0,1]\) and by \(1/2\) thereafter. Define
\(Y=\max(Z(0,1-r),Z(1,1-r)),\ \chi=Y^2/(2(a+Y))\).
Thus (5) allows the factor \(\chi\) since \(e_p\le1-r\).
\[
 \int(-\ln p)b_q\,dp\le\zeta(2)+{\rm Li}_2(1-q)+L^2/2
 \le1.65+L+L^2/2 .
\]
Indeed \(k\le1/(1-p)\) and integration by parts in the other integral gives
\(\int_0^1\ln(1+(1-q)p/q)\,dp/p\), which we evaluate by differentiating in \(L\). The series for \({\rm Li}_2(1-q)\) is dominated by \(L\). By opposite monotonicity we may use the average of \(-\ln p\) under \(b_q/C\) when multiplying by \(h^2\). That average is \(\le1.65/J+L/2\).

Since \(D_2=F_2 b_q\), the corresponding term is \(-F_2 K_p\) in the product \(b_p K_p\). Use \(V_q^2\le C\langle b_q h^2\rangle\), \(X\ge0\) and the bound on \(K_p\). If \(F_2=0\) this part vanishes. Otherwise, after division by \(F_2 C\), we obtain the lower bound
\[
 m_0-b+\frac{\langle b_q h^2\rangle}{2C}
 \left[(a-Z)(C-1-1/s)+\zeta C b-2\chi(1.65/J+L/2+0.026)\right].
\]
To verify it take \(32\) equal subintervals of \(r\in[0,1]\). On each use \(Y\) at the left endpoint. Prove separately for each row of the polynomial, using \(Z\) at the right endpoint and the minimum of the restricted Bernstein coefficients for \(\zeta\), that \(a-Z-\chi\ge0\). Thus we may take \(L=0,\ C=J=3.43,\ 1/s=1/40\) in the brackets. Check that the expression there remains positive. Replace \(\langle b_q h^2\rangle/C\) by \(b^2\). The four Bernstein coefficients of the cubic on each of 16 equal parts of \([0,1-r_{\rm left}]\) must exceed \(0.0049\). The test uses rational arithmetic. The two rows suffice by affinity in \(q\) once the upper bound for \(\chi\) is fixed.

### 3.2. The part proportional to \(E_p/d\)

Here \(U=1/100,\ \delta=2U,\ g=1+\delta^2,\ A_*=39/40,\ c_*=31/5000,\ u=1/s\). For fixed interior \(q\),
\[
 \pi=[(1+ux)(1+uqx)]^{-1},\quad W=e^{-x}\pi,\quad
 R=\int_0^\infty W,\quad \tau=1+u(1+q),\quad M=\frac{u\alpha e^{-\eta}}{1-\gamma q}.
\]
Write the measures in \(x\) in the increasing direction. We have
\[
 \begin{split}
 D_1|dp|&=M W\,dx,\qquad
 b_q|dp|=\Gamma\,dx,\qquad
 \Gamma=\frac{\alpha c(x+\eta)}{1+ux}+u(1-q)\pi,\\
 \frac{(1-\alpha p)K_p|dp|}{d(1-\gamma q)}
 &=M\pi\big[L_1(x)+e^{-x}G(\eta)+(1-E_p)P(s)\big]\,dx .
 \end{split}
\]
In (5) the rational factor is \(<0.171\), and \(-\ln p\le ux\). Under \(e^{-x}dx\), \(\pi h^2\) is nonincreasing. It suffices to subtract \(c_*\int W h^2\) after division by \(M\), since \(0.171(U+1/39)<c_*\). For \(\eta\ge8\), \(\Gamma/\pi\le1+u\) and \(\int W h\le1\). The contribution of \(\epsilon\int h/d\) after this division is at least \(\epsilon e^\eta\int\pi h\) and covers \((1+Z V_q)\int W h\). At least \((m_0-c_*)R>0\) remains.

For \(0\le\eta\le8\), write \(h(x)=\int e^{-\tau v x}\,d\lambda(v)\) with \(\lambda\) of mass \(\vartheta=1-r\), mapping \(T\) to \(v=T/(s\tau)\) and adding the part independent of \(p\) at zero. If \(\vartheta=0\) the check is immediate. Let
\[
 B(v)=\frac1{1+v},\quad l(v)=\ln(1+1/v),\quad b=\int B\,d\lambda=\vartheta z,\quad
 \bar b=\frac1R\int W h,\quad
 U_\eta(v)=\int_0^1\frac{e^{-\eta t}}{v+t}\,dt,\quad A_\eta=l-U_\eta .
\]
At zero \(A_\eta(0)=G(\eta)\). For two independent exponentials \(E,E'\) of mean one, \(H=1+uE+uqE'\) gives \(W(x)=\mathbb E e^{-Hx}\), \(\mathbb E H=\tau\), \(R=\mathbb E(1/H)\). Thus
\[
 1\le\tau R=1+\mathbb E[(H-\tau)^2/H]/\tau\le g,\qquad b/g\le\bar b\le b .
\]
For the second bound Jensen's inequality gives \(\mathbb E[1/(H+\tau v)]\ge B(v)/\tau\), and \((1+v)\mathbb E[1/(H+\tau v)]\) decreases by the sign of its derivative \(\mathbb E[(H-\tau)/(H+\tau v)^2]\).

In (2) with \(D_1\) the measure of \(N/M\) has density
\[
 \frac{W(x)-W(y)}{y-x}-u q\left(\frac{W(x)}{1+uqy}+\frac{W(y)}{1+uqx}\right).
\]
The cross term of \(Z\langle D_1h(X-V_q)\rangle/(MR)\), excluding the diagonal term of (2), is bounded below by
\[
 Z\bar b\int\left[P_0(v)-\frac{l(v)}{1+v\bar b/\vartheta}\right]d\lambda(v),
 \qquad P_0(v)=P(\tau v/(u q)).                                       \tag{6}
\]
To see this, start with compact support in \((0,\infty)\). The second part of the kernel gives exactly the term in \(P_0\). In the first part, for fixed \(H\) and parameters \(v,w\), integrating the quotient of exponentials gives
\[
 \int_0^H\frac{dt}{(\tau v+t)(\tau w+H-t)}
  =\frac{\ln(1+H/(\tau v))+\ln(1+H/(\tau w))}{H+\tau(v+w)}.
\]
The logarithms have the same weight upon integration. Use covariance to separate the first from the reciprocal of the denominator and bound its mean by \(l(v)\). Jensen's inequality in \(\xi=1/(H+\tau w)\) for \(\xi/(1+\tau v\xi)\), with the probability \(\lambda/\vartheta\) and the law of \(H\), bounds the integral of the reciprocal over \(w,H\) above by \(R\bar b/(1+\tau Rv\bar b/\vartheta)\). This gives (6).

After division by \(M\), the weight of \(h^2\) in the diagonal terms, including the loss and excluding the product with \(\zeta\), is
\[
 \Omega=\frac{a+Z}2[R\Gamma+WG(\eta)]
 +\frac{a-Z}2\pi[L_1(x)+(1-E_p)P(s)]
 -W[Z(\ln x+\gamma_E+e^{-\eta}P(s))+c_*].
\]
With \(y=\tau x,\ t=y/(1+\delta)\), we have \(\Omega\ge W\,\Omega_*(y)\), where
\[
 \Omega_*(y)=\frac{a+Z}2
 \left[\frac{A_*}{1+\delta}e^t c(t+\eta)+G(\eta)\right]
 +\frac{a-Z}2 e^tL_1(t)-Z(\ln y+\gamma_E)-c_*.
\]
Use \(R\ge1/(1+\delta),\ \Gamma\ge\alpha\pi c(x+\eta)\), the increase of \(e^x c(x+\eta),e^x L_1(x)\) and \(P(s)=\mathbb E\ln(1+E/s)\le\ln\tau\). To check \(\Omega_*\ge0\), the sum \(e^t c(t+\eta)+G(\eta)\) dominates \(\int_0^1\min(e^{t(1-z)},1/z)\,dz\ge1+\max(0,\ln t)\). If \(t\ge1\) split at \(1/t\) and use \(t(1-z)\ge-\ln z\) on the right. We have \((a+Z)A_*/(2(1+\delta))\ge Z\) and the same factor exceeds \(Z(0.58+\delta)+c_*\) at both ends of \(Z\). Use \(\gamma_E<0.58\). Since \(\pi\ge e^{-(\tau-1)x}\), \(W dx/R\ge e^{-y}dy/g\). The diagonal part normalized by \(MR\) dominates \(\iint R_\eta(v+w)\,d\lambda(v)d\lambda(w)\), where
\[
 R_\eta(j)=\frac1g\left\{
  \frac{a+Z}{2}[A_*U_\eta(j_*)+G(\eta)B(j)]
  +\frac{a-Z}2 B(j)l(j_*)+B(j)[Z\ln(1+j)-c_*]\right\},
 \qquad j_*=(1+\delta)j+\delta .
\]
This is the transform of \(e^{-y}\Omega_*(y)/g\), as can be seen by integrating the exponentials and \(\ln y\). Hence the kernel of the sum is positive semidefinite and decreases in \(j\). It increases with \(\eta\) since differentiation gives \(B(j)-A_* t/(j_*+t)\ge0\) for \(0\le t\le1\).

### 3.3. Compensation at the endpoint and the sign test

For \(\eta\in[d_0,f_0]\) use \(R_{d_0}\). Define
\[
 d_1=\zeta b^2/(2g^2),\quad C=Z b-d_1,\quad
 I(v)=\int_0^\infty\pi e^{-\tau v x}\,dx,\quad J_0(v)=1/[(1+\delta)v+\delta].
\]
The product with \(\zeta\) contributes at least \(d_1 V_q\) by the Cauchy inequality. In (6), \(P_0(v)\le\ln(1+U/v)\le l(v)\), so the integrand including its prefactor is bounded below by
\(-Z b(l-P_0)+Z\vartheta z^2 v B l/g^2\). Moreover,
\[
 \Gamma=c(x+\eta)-\frac{uq}{1+uqx}+\frac{u e^{-x-\eta}}{1+ux},\qquad
 V_q\ge\int(l-P_0-A_{f_0}-\delta B)\,d\lambda .
\]
This uses \(A_\eta(\tau v)\le A_{f_0}(v)\) and \(l(v)-l(\tau v)\le\delta B(v)\). The part from \(\epsilon\) contributes at least \(\epsilon\int I\,d\lambda\), and \(I\ge J_0\). We shall check \(C\le3/20=\epsilon/U\). Use
\[
 U I+P_0\ge P(\tau v/U)\ge\ln\left(1+\frac{(14/25)U}{(1+\delta)v}\right).
\]
The first inequality follows from \(U\pi+uq/(1+uqx)\ge U/(1+Ux)\) by clearing denominators. The second follows from Jensen's inequality in \(\ln E\), with \(\mathbb E\ln E=-\gamma_E\) and \(e^{-\gamma_E}\ge14/25\). Put
\[
 L_+=U J_0+\ln\frac{1+v}{v+(14/25)U/(1+\delta)},\quad
 L_-=\ln\frac{1+v}{v+U},\qquad
 P_\pm=\epsilon J_0-C L_\pm+Z\vartheta z^2 v B l/g^2-d_1(A_{f_0}+\delta B).
\]
Indeed, for \(C\ge0\) use \((\epsilon-CU)I\ge(\epsilon-CU)J_0\), and for \(C<0\) use the upper bound on \(P_0\). The part allocated to \(D_1\), divided by \(MR\), dominates
\[
 m_0-b+\int\min(P_+,P_-)\,d\lambda+\iint R_{d_0}(v+w)\,d\lambda(v)d\lambda(w).
\]
Atoms at zero and infinity are now allowed by taking limits. For fixed finite \(s\) and interior \(q\), the quotient kernel of \(D_1\) in the marks is bounded and the weights of (2), (5) and \(\Omega\) are integrable. All the final functions are continuous and bounded, with \(v B l=0\) at both endpoints. The expression is concave in \(q\), so \(q=0,1\) suffice in this last test.

The witness on a box in \((\vartheta,z)\) consists of a real \(\xi\) and atoms \((v_i,s_i)\) with \(s_i\ge0\). For both signs with the same witness and for all \(v\in[0,\infty]\), check
\[
 m_0-b-\sum_{i,j}s_i s_j R_{d_0}(v_i+v_j)-\xi b
 +\vartheta\left[P_\pm(v)+2\sum_i s_i R_{d_0}(v_i+v)+\xi B(v)\right]\ge0. \tag{7}
\]
Integrate the minimum in \(\lambda/\vartheta\) and use positivity of the kernel in \(\lambda-\sum_i s_i\delta_{v_i}\).

### 3.4. Data for (7)

Read the witnesses from l29tail.json, whose SHA-256 digest is
`f51dc3aa2ea1313c2041f0eb6971007c0fb2799087f02b606bbc8bc73d2d6f74`.
The root contains \(64,3\) and a list of six pairs of trees. There is one pair for each consecutive interval in \(\eta\) with endpoints \(0,1/4,1/2,1,2,4,8\), in the order \(q=0,1\). Starting with the unit square, the node \([a,L,R]\) bisects the box along coordinate \(a=0,1\) corresponding to \(\vartheta,z\), placing the lower half first. A leaf \([n,[[i,m_i],\ldots]]\) means \(\xi=n/10^7,\ s_i=m_i/10^7>0\). The index \(i\) in the anchor list starts at zero. The list starts at 0, continues with \(2^k(1+j/3)\) for \(-15\le k<6,\ 0\le j<3\) in order and ends at \(64\).

The \(v\) axis starts at 0, continues with \(2^k(1+j/64)\) for \(-15\le k<8,\ 0\le j<64\) and ends at \(256,\infty\). For each interval \([l_0,h_0]\) bound \(R_{d_0}(v_i+v)\) below by its value at \(h_0\) before taking coefficients. Use the smaller endpoint value of \(\xi B(v)\), the upper bound at \(l_0\) for \(A_{f_0}(v)+\delta B(v)\) and the smaller endpoint value of \(v B(v) l(v)\), whose derivative is \(B^2(l-1)\). For the remaining part use the coefficients in the Bernstein basis of degrees \(8,2\) on the box for the eight polynomials
\[
 1,\ Z,\ \vartheta,\ \vartheta Z,\ b,\ \vartheta b Z,\ b^2 Z,\ \vartheta b^2\zeta
 \quad(r=1-\vartheta).
\]
All must be nonnegative. At each position denote by \(c,h_0'\) the coefficients of \(\vartheta,\vartheta C\), respectively. Check \(20h_0'\le3c\). If \(h_0'\ge0\), bound
\(c\epsilon J_0-h_0' L_\pm\) below by
\[
 (c\epsilon-h_0'U)J_0(h_0)
       -h_0'\ln[(1+l_0)/(l_0+(14/25)U/(1+\delta))].
\]
If \(h_0'<0\), use \(c\epsilon J_0(h_0)-h_0' L_-(h_0)\). These are the signs of the coefficient in question. For the terms in \(R\) it suffices to enclose the constant part and the coefficient of \(Z\) separately, using upper bounds when subtracting and conversely. Check positivity of the \(642\cdot27\cdot1474=25\,550\,316\) bounds. The earlier evaluation of these tail bounds gave values above \(0.00008467\).

One rational procedure for the functions is to reduce logarithms to \([1,2]\) and use the series \(2\operatorname{atanh}((x-1)/(x+1))\) with 192 terms and a geometric tail. For \(G,U\) use the Taylor expansion of the exponential through order 60 and bound the absolute remainder by the next term under the integral. The moments \(\int_0^1 t^j/(v+t)\,dt\) start at \(l(v)\) and follow the recurrence \(M_j=1/j-v M_{j-1}\). At zero use \(A_\eta(0)=G(\eta)\). Keep about 576 fractional bits in the recurrence and use outward bounds. Check \(\gamma_E<G(8)-3\ln2<\ln(25/14)<0.58\). Other methods enclosing the same expressions are valid.

## 4. Faces and bounded domain

This leaves the complement of the tail, with \(\gamma\le1/2\). There \(J<5.2,\ j<0.7\) by \(J\le-\ln\gamma\) if \(\gamma\ge1/40\), and in the other region by the limit of the formula for \(J\) at \(\alpha=1,s=100\). Under the probability measure proportional to \(dp\,dq/d\),
\[
 \mathbb E[h(-\ln p-\ln q)]\le(4\zeta(3)/\zeta(2))\mathbb E h<3\mathbb E h
\]
for \(h\) of positive mean. The ratio of the conditional densities of \(q\) for \(p_2>p_1\) is proportional to \(d(p_1,q)/d(p_2,q)\), increasing in \(q\). Hence \(\mathbb E[h\mid p]\) increases. Apply covariance in \(p\) and repeat in \(q\). The unnormalized marginal density is \(-\ln p/(1-p)\).

If \(s\gamma,t\alpha\ge9\), necessarily \(\gamma>1/40\), \(J+j<3.72\) and \(D\le2e^{-9}/d\) by the first identity in (4) or by monotonicity in both cutoffs and the boundary at infinity. In detail, setting \(k_*=\alpha/(1-\alpha p),\ell_*=\gamma/(1-\gamma q)\) gives \(D_*=0\). Moving both variables towards their zero-cutoff endpoints by fractions at most \(e^{-9}\) gives \(D\le2e^{-9}/d\) by affinity in each variable. With \(V_q\le J-\ln q\), \(X\ge0\) and the other orientation, \(2e^{-9}(1+0.741(3.72+3))<\epsilon\) suffices.

If only \(s\gamma\ge9\), fix \(\ell\), use a star for the profile \(k_*\) of \(s=\infty\) and put \(\lambda=e^{-s\gamma}\). By (4),
\[
 D\ge D_*,\quad b_q\ge(1-\lambda)b_{q,*},\quad
 0\le D-(1-\lambda)D_*\le\lambda/d .
\]
In (1), \(X-V_q\) increases relative to the face by \(h_p\int(k_*-k)\), the transposed term is unchanged and \(K_{p,*}=0\). The relevant positive products retain at least the factor \(1-\lambda\). It suffices to prove (1) on the face without the positive summand from \(\epsilon\). The loss in excess of that bound multiplied by \(1-\lambda\) is covered by \(\epsilon\int h/d\), since
\(\lambda[1+0.741(5.2+0.7+3)]<\epsilon\). If only \(t\alpha\ge9\), interchange the axes in this argument with \(j_*\le\ln2\). The case of zero height is immediate.

In what follows we always require (1) **without** the positive summand from \(\epsilon\), retaining \(m_0\). The domain consists of a box \(s\gamma,t\alpha\le9\), \(s\le360,\ t\le18\), with \(s\le100\) if \(\gamma\le1/40\), and the faces with one infinite cutoff and the other product at most 9, in the same complement. For \(s=\infty\) we require \(\gamma>1/40\). If \(\gamma=1/40\), the tail already covers \(s\ge100\).

## 5. Quadrature with the actual past profiles

Fix \(h_x=9/25,\ n=102,\ x_i=i h_x,\ \mu_i=e^{-x_i},\ p_i=1/(1+\mu_i),\ w_i=h_xp_i(1-p_i)\) for \(-n\le i\le n\). Use this rule in both orientations. From now on in the local tests \(F\) denotes the mass of \(D\) over the marks, without spatial integration. It suffices to check the bound \(0.00055 F\) in the quadrature, with \(F\) also discrete. We estimate the error on the integrand after this subtraction.

### 5.1. Justification by complex strips

In (2) and (1) first use \(N=b_p L+D_p B_z\). For \(\lambda_p=\mu_p+\gamma\) we have
\[
 L(p,z)=\frac{\alpha}{pz}
  \left[\int_0^s e^{-\lambda_p j-\lambda_z(s-j)}\,dj+
  \alpha\int_{\substack{0\le j,l\le s\\j+l\ge s}}
      e^{-\lambda_p j-\lambda_z l}\,dj\,dl\right].
\]
This follows by expanding the product and the divided difference of the integrals of \(k_s\). The infinite case gives \(L=0\). The formula gives positivity and avoids apparent poles. Moreover \(k\le\min(101,1/(1-p)),\ J<6\), and likewise on interchanging the axes.

For each density in the second decomposition of (4), its ratio to \(1/d\) increases in both marks. By the argument of Section 4, \(\mathbb E_{D/F}[-\ln p]<1.5\). For \(p\ge1/2\) the marginal density under the normalized first part is \(\le2e(1+s)<1990\) by bounding the integral below on \(p\ge s/(1+s)\). In the second it is \(\le204\). Integration by layers gives \(\mathbb E[-\ln(1-p)]\le1+\ln1990<8.6\). The same bounds hold in \(q\). Thus the mass of \(D_p B_z\) is \(\le7.5 F\) per orientation. Putting \(h=1\) in (2),
\[
 \iint b_p L(p,z)\,dp\,dz=2\int D_p x_p\,dp+(-\ln q-J)\int D_p\,dp .
\]
Summing over the orientations, the mass of \(b_p L\) is less than \(38 F\), that of \(N\) less than \(53 F\), and that of \(D J\) less than \(12F\).

At each nonzero frequency shift the corresponding logit variables by a height of absolute value \(\beta=1.4\) in the direction of decay. Shift all three variables simultaneously when applicable. The past data satisfy \(|h|\le1,\ |e|\le2,\ |1-e|\le1\) by their representation and \(\Re\mu>0\). By \(|p|+|1-p|\le2\) and Bernstein, \(|Z|<361,\ |\zeta|<389\). For the positive masses \(D,D_pB_z,D_z B_p^{\rm row},b_pL,D_p k(z)\), with \(B_p^{\rm row}=(1-q)/d(p,q)+k(p)\), include the logit Jacobians. For each shifted coordinate the modulus is bounded by \(\sec^2\beta<36\) times the real quantity with \(\mu\) replaced by \(\Re\mu\). Indeed,
\[
 1/d=(1+\mu_p)(1+\mu_q)/(1+\mu_p+\mu_q),\quad
 1+pk=1+\alpha\int_0^s e^{-(\mu_p+\gamma)t}dt.
\]
In \(b_p=(1+\mu_q)[\mu_p/(1+\mu_p+\mu_q)+\gamma\int_0^t e^{-(\mu_q+\alpha)z}dz]\) and the other expressions, after including \(\mu/(1+\mu)^2\) per variable, all that remains is numerators with powers 1 or 2 of each \(\mu\), denominators with positive real part and Laplace transforms of positive measures. The real value of each mass at \(x\) is also \(\le e^{2h_x}\) times that at any point of \([x,x+h_x]\) per coordinate. The extra logit factor adds at most \(\beta+\ln6+h_x<3.6\) to the real modulus. The integrated majorant before the factors of 36, in units of \(F\), is
\[
 2+362\cdot53/2+361\cdot53/2+361(28+12)+389\cdot15/2 <50000.
\]
Poisson summation gives an error on the infinite grid of at most
\[
 50000[(1+72/(e^{2\pi\beta/h_x}-1))^3-1]<0.000268 .
\]
Apply this to each term with its distinct integration variables. The shift gives absolute convergence of the frequency series. To justify the shift in the open strip, use the preceding domination and integrate in the remaining coordinates, choosing endpoints tending to infinity along which the boundary integral tends to zero. The periodization converges uniformly by the real tail bounds, which hold also for a real grid shift of up to one step.

### 5.2. Omitted strips

For each nonzero component of (4) in the second decomposition use its lower mass bound \(\alpha e^{-s\gamma-1}/(1+s)\) or the transposed bound. Thus \(D/F\le6000/\max(p,q)\), since \(1+q\ell\le2,\ 1+p k\le102\) and the finite cutoffs are at most 360 and 18 respectively. Put \(f_0(p)=\min(361,1/(1-p))\), whose integral is less than 7. On the segment in the formula for \(L\) factor out \(e^{-s\gamma}\) and integrate the factor of the smaller mark, giving at most \((1+s)\min(p,z)\) after extraction. On the triangle extract the same bound for the factor in \(\gamma\) and integrate over the larger square, using \(\min(s/p,1/(1-p))\le1+s\). Thus
\[
 L/F\le1000(361/\max(p,z)+f_0(p)f_0(z)).
\]
Let \(l_0=nh_x,\ t_0=e^{-l_0}\). Compare the tails with integrals over logit intervals extending to the right, at a cost of \(\le e^{6h_x}\). The omitted region is contained in the union of the strips of width \(t_0\) at either end of any of the variables.

The integral over each strip of \((101+1/\max(q,z))/\max(p,q)\) is at most \(t_0(l_0+105)^2\). In the lower strip of \(q\) we are left with \((1-\ln q)(102-\ln q)\). After integrating out the opposite leaf, interchanging leaf and centre shows that the bound still holds for \(p\) or \(z\), since the centre factor decreases. For the upper strips use monotonicity. In \(D\) with a logit use \((1-\ln p-\ln(1-p))/\max(p,q)\), which admits the same bound per strip. In the lower strip of \(p\) integrate \((2-\ln p)(1-\ln p)\), and in the upper strip use \(1/\max(p,q)\le2\). For the lower strip of \(q\) interchange the \(1-\ln p\) part as before and use \(\int_0^1-\ln(1-p)\,dp/p<2\) in the other part. The term in \(f_0(p)f_0(z)(101+1/\max(p,q))\) has integral per strip at most \(7\cdot361\,t_0(l_0+103)\). For the strip of \(z\), \(\int f_0(p)(102-\ln p)dp\le7\cdot103\) suffices by opposite monotonicities. Hence for \(b_p L/F\) the factor \(380000\) relative to \(t_0(l_0+105)^2\) suffices.

Counting occurrences in (1) and (2), \(4\cdot380000+30\cdot6000<2000000\) suffices since on the real axis \(Z\le0.741,\zeta\le2.4\). The loss per unit mass is at most
\[
 6 e^{6h_x-l_0}(l_0+105)^2\,2000000 <0.000236 .
\]
Together with the frequency error this is less than the margin \(0.00055\) used in the discrete sum. This estimate applies to the integrand with \(0.00055D\) already subtracted. From here on we allow arbitrary \(e_p,r_q\) decreasing in their respective marks and lying in the intervals \([0,\theta],[0,1-\theta]\).

## 6. Separating the two densities and constructing the scale grid

All integrals over marks now become sums with weights \(w_i\). In (3) use the second decomposition of (4), also in the quotient, including the derivative on the diagonal. For the first component factor out \(\alpha e^{-s\gamma}\). For the other interchange the axes, including the parameters, and proceed in the same way. Zero factors eliminate their component. We now allow any \(0<\alpha\le1\). The density and fields to check are
\[
 X_p=e^{-s\mu_p},\quad U_q=1+q\ell_q,\quad
 D=X_p U_q/d,\quad D^0=X_p/d,\quad
 k_p=\alpha\frac{1-e^{-s(\mu_p+\gamma)}}{1-\alpha p},\quad
 \ell_q=\gamma\frac{1-e^{-t(\mu_q+\alpha)}}{1-\gamma q}.
\]
Henceforth \(X_p\) denotes this exponential. Call the row with fixed \(q\) strong and the row with fixed \(p\) weak.

Multiply the strong row by \(U_q\). It is affine in \(k\). In the weak row put \(C_i=(1-p)/d(p,q_i)\), \(V_0=\sum C_i h_i,\ V_\ell=\sum\ell_i h_i,\ W=\sum D_i h_i^2,\ W_0=\sum D^0_i h_i^2\), with weights implicit. Replace the last product in twice the energy by
\[
                     \zeta(V_0 W+V_\ell W_0).                        \tag{8}
\]
This loses the nonnegative term \(\zeta V_\ell(W-W_0)\). The only remaining quadratic term in \(\ell\) is
\[
 (a+Z)X_p\sum_{i,j}q_i\ell_i\ell_j(h_j^2-h_i^2)/d(p,q_i).
\]
After symmetrization its coefficient is nonpositive because \(q_i/d(p,q_i)\) and \(h_i\) increase. The covariance argument of Section 2 therefore applies to any mixture of pointwise ordered profiles \(\ell\), with derivatives mixed linearly on the diagonals.

If the weak cutoff is infinite, then \(\alpha\ge1/40\). Replace it by 2000 before (8). Indeed \(U=1+\gamma\int_0^t e^{-(\mu_q+\alpha)u}du\). The changes in \(\ell,U,\partial_{x_q} U\) are \(\le120e^{-50}\) by integration of the tail, using \(v e^{-v}\le1\) for the derivative and \((1+\mu_q)/(\mu_q+\alpha)\le40\). The relative change in \(D\) is at most this amount, and for its derivatives in the sum norm relative to the mass the factors 78 and 2 suffice by Section 6.2. The calculation in that section with these errors gives a loss \(<10^{-14}\) per unit mass, including the target of \(0.00055\).

Take a cap \(g\ge\gamma\), with \(g=1\) or \(1/40\). The function \(\ell\) is the mean of
\[
                    \ell^g_v(q)=g(1-e^{-v\mu_q})/(1-q),\qquad 0\le v\le2000.
\]
With weight \(\gamma/g\) take \(v=\min(t,T)\) where \(T\) is exponential of rate \(\alpha\), and on the remaining part take \(v=0\). Integrating \(g e^{-u\mu_q}/q\) up to \(v\) proves equality, also for interior derivatives. The profiles are ordered. Continue with (8) for each, again writing \(t\) for the value of \(v\). In the orientation obtained by interchange the finite strong cutoff is at most 18. In either orientation \(s\le360,\ s\gamma\le9\), and for \(\gamma\le1/40\) it suffices to take \(s\le100\).

### 6.1. Interpolation controls

Use \(H=31/200\). Define the polynomial \(P\) of degree at most 18 by
\[
 e^{-y}P(y)=T(y\partial_y)e^{-y},\qquad
 T(v)=\left[(Hv/2)/\sinh(Hv/2)\right]^{12}\ \text{through degree 18}.
\]
Compute it by rational formal series, starting at 1 and applying \(P\mapsto y(P'-P)\) for each power of the operator. The profile \(f\) equals \(e^{-y}P(y)\) up to the first zero \(b_*\) and is zero thereafter. Check \(P(19.68)>0>P(19.682)\), and for \(Q=P,P-P'\) verify \(Q-Q'>0,\ (Q')^2-QQ''>0\) on \([0,19.682]\). For polynomials it suffices to convert to Bernstein form and bisect until all coefficients have the required sign. Also check \(0<-f'(0)<1\) and \(P-2P'+P''\le1+y\) on \([0,4]\). Thus \(f\) is decreasing, convex and log-concave on its support, and \(-f'\) is log-concave when extended by zero. In particular \(-yf'\ge f(1-f)\) by integrating \(-(\ln f)'\) and using \(-\ln f\ge1-f\). At the cutoff \(b_*\) we take the right derivative \(f'_+(b_*)=0\) by convention. The two one-sided derivatives differ there. At the marks we check strict signs.

For a positive scale between \(s_0\) and \(s_0 e^H\) put \(s=s_0 e^{uH},\ 0\le u\le1\). Do the same for \(t\), with independent phase. For \(y=Y e^{uH}\) replace \(e^{-y}\) by
\[
 \widetilde E(y)=\sum_{j=-5}^6 \omega_j(u) f(Y e^{jH}),\qquad
 \omega_j(u)=\frac1{11!}\sum_{l=0}^{12}(-1)^l {12\choose l}
                  (u-j+6-l)_+^{11}.
\]
These are translates of the density of the sum of twelve independent centred uniform variables of width one. They are nonnegative and sum to 1, which can also be checked by coefficients on \([0,1]\). Hold \(u\) fixed in the mark derivative. For the strong axis use the same weights in \(X_p\) and in the exponential of \(k_p\). Keep the zero scale exact.

The scalar function check is, for \(\phi(y)=\min(1,(24/y)^3)\) and \(\phi(0)=1\),
\[
 |\widetilde E-e^{-y}|\le A\min(1,y)\phi(y),\quad
 |y\partial_y(\widetilde E-e^{-y})|\le B_1\min(1,y)\phi(y),
 \quad A=1.14\cdot10^{-12},\quad B_1=2.58\cdot10^{-11}.              \tag{9}
\]
To reproduce it, on \([0,64]\) use 0, all half-integers \(1/2,3/2,\ldots,127/2\), 64 and both endpoints of an enclosure of each \(b_*e^{-jH}\). For the zero perform 64 bisections on \([19,20]\) and round the enclosure outwards to units of \(2^{-50}\). This gives 89 pieces. On an enclosure piece evaluate **both** possible branches throughout the piece. Elsewhere the choice is fixed. For \(Y>64\) all controls vanish because \(64e^{-5H}>19.682\), and the comparisons in (9) reduce to the maxima at 64 of \(y^3e^{-y}\) and \(y^4e^{-y}\).

Put \(z=2u-1,\ w=Y-C\) with \(C\) the centre of the piece except on the first, where \(C=0\). Truncate the target \(e^{-Y\exp((1+z)H/2)}\) at degree 22 in \(z\), then the full difference at degree 43 in \(w\). The control branches are already polynomials in \(z\). Use the operator \((C+w)\partial_w\) for the second test. Expand each coefficient of \(w^k\) in the same Bernstein basis of degree 30 on \(-1\le z\le1\), with coefficients \(b_{k,j}\). For \(R=\max|w|\) use
\[
                 \max_{0\le j\le30}\sum_k |b_{k,j}| R^k .
\]
Indeed, for each \(z\) we have a mean of the 31 polynomials in \(w\) with nonnegative weights summing to one, independent of \(k\). On the first piece both constant terms vanish exactly, so evaluate the bound divided by \(Y\) by lowering the exponent by one. Add \(10^{-18}\) for the remainder. Compare with \(A,B_1\) multiplied by \(\min(1,Y_{\rm left})/\max(1,(1.2Y_{\rm right}/24)^3)\), replacing the numerator by 1 on the first piece.

For the remainder, on the circle \(|z|=12\) the exponential factor of \(Y\) has positive real part and modulus \(<4\). For real \(Y\) the bounds on the target and its logarithmic derivative are \(1,256\), and on the first piece \(4Y,4Y\) suffice after subtracting the constant from the target. The tail costs \(256/(11\cdot12^{22})\). For real \(z\) and \(|w|=5\), the truncation in \(z\) is bounded by \((12/11)e^{20}\). For the controls use \(e^{30}\sum |P_i|i!<10^{21}-(12/11)e^{20}\) by \(e^{jH}<3,\ \sum|P_i|i!<10^5\) and \(t^i\le i! e^t\) on \(t\ge0\). By Cauchy's estimate the other tail, including the derivative or the initial division by \(Y\), costs at most \(10^{21}\cdot64\cdot2\cdot44/(5\cdot10^{43})\). The sum fits within \(10^{-18}\). For the series operations it suffices to use dyadic intervals with 214 fractional bits, evaluating the exponential after dividing the argument by 256 by Taylor expansion through degree 54 with remainder \(3/55!\) before eight squarings, when the original argument has modulus at most 256.

### 6.2. Error in the energy per unit mass

Use the sum norm of absolute values with all weights, and let \(F\) be the mass before interpolation. For each fixed \(q\)
\[
 \sum_i w_i\phi(s\mu_i)/d_i\le119\sum_i w_i X_i/d_i,\qquad
 \sum_i w_i|\partial_{x_i}X_i|/d_i\le77\sum_i w_i X_i/d_i .
\]
For the denominator \(\sum w_i X_i\ge0.999/(s+2)\) suffices. Indeed \((1+\mu)^{-2}\ge e^{-2\mu}\), and the infinite sum of \(h_x\mu e^{-(s+2)\mu}\) differs from \(1/(s+2)\) by a relative amount \(\le2\sec(1)/(e^{2\pi/h_x}-1)<10^{-6}\), by shifting to heights \(\pm1\). Bound the tails by comparing to the right with the integrals,
\(e^{h_x}(e^{-nh_x}+e^{-(s+2)e^{nh_x}}/(s+2))\).
For the first numerator use the smaller of \(36.9=\sum w_i/p_i\) and \(44.64/s\) if \(s>0\). Indeed \(z\phi(z)\) is unimodal in \(\ln z\) with integral 36 and maximum 24. The trapezoidal sum on the logarithmic scale is at most the integral plus \(h_x\) times the maximum, by total variation on centred intervals. For the second numerator use 36.9 and \(3/s\) by \(ze^{-z}\le e^{-z/2}\) and \(2+2h_x/e<3\). This gives both comparisons, also at zero.

The changes \(\Delta U,\Delta\partial_{x_q} U\) are \(\le 2AU,2(A+B_1)U\) in modulus by \(1-e^{-y}\ge\min(1,y)/2\) and \(U-1=g(1-e^{-t\mu_q})/\mu_q\). We have \(|\Delta k|,|\Delta\ell|\le2001 A\) by \((1+\mu)\min(t,1/\mu)\le1+t\) and the analogous bound for \(s\). In particular in both cases \(D,D^0\), always with denominator \(F\), the norm of the relative density change and the two norms for its logit derivative are bounded by
\[
 d_0=1.5\cdot10^{-10},\qquad d_1=4\cdot10^{-9}
\]
respectively. It suffices to use \((1+2A)119A+2A\) and
\(d_0+(1+2A)119B_1+154 A+119 A+2(A+B_1)+119 A\cdot2(A+B_1)\), including the product of the errors in \(X\) and \(\partial_{x_q}U\), using \(|\partial_x\ln d|\le1\) and \(0\le\partial_{x_q}U\le U\).

In a row
\(\sum_{j\ne i}w_j/|p_j-p_i|<42\). Indeed the summands are \(h_x[p_j+1/(e^{(i-j)h_x}-1)]\) for \(j<i\), and with \(1-p_j,j-i\) for \(j>i\). The part without the fraction attains its maximum at an endpoint by the increment \(h_x(p_i+p_{i+1}-1)\), and is \(\le36.9\). Each tail of fractions is bounded by \(1-\ln(1-e^{-h_x})\). Also \(\sum w_i C_i\le36.9\). On the diagonal the weight of the derivative of \(D\) is \(h_x\) in the logit coordinate. By (2) the norm of \(\Delta N\) is at most \((158d_0+h_x d_1)F\). For \(D_i B_j\) the relative bound is \(v=74d_0+1.5\cdot2001 A(1+d_0)\), since \(\sum w_j B_j\le73.8,\ \sum w_j<1.5\). In (8) the parts with \(C\) and \(\ell\) together satisfy the same estimate.

In (3) the first bracket has modulus \(\le a\) and \(|x_i+C_0|\le74\). Summing with the factor \(1/2\) in both orientations, the error per unit mass is
\[
 d_0+0.865(158d_0+h_xd_1)+1.482\cdot74d_0+4.006v<10^{-7}.
\]
In particular, \(0.000551(1-d_0)-10^{-7}-4\cdot10^{-10}>0.00055\), allowing also for the change on the infinite face and the extension in Section 8.

### 6.3. Passing to the controls by covariance

From now on use \(f\) of Section 6.1 in \(X,k,\ell\). On the weak axis (8) and monotonicity of \(\ell\) in the scale allow passage from the mean to the energies of the individual controls. For two strong scales \(s_1<s_2\), put \(G(x)=f(s_1x)-f(s_2x)\). It is log-concave in \(x>0\) by integration of the log-concave function \(-f'(z)\) over the convex region \(s_1x\le z\le s_2x\) (Prékopa). For a direct proof take two intervals of integration of positive masses \(m_0',m_1'\), trim them to the support and parametrize each by its quantile \(z_i(u)\) for the normalized density, \(0<u<1\). Then \(z_i'=m_i'/(-f'(z_i))\). For \(0<\lambda<1\) the intermediate interval contains the increasing curve \(z=(1-\lambda)z_0+\lambda z_1\). By log-concavity and the arithmetic–geometric mean inequality we have \((-f'(z)) z'\ge (m_0')^{1-\lambda}(m_1')^\lambda\). Integration in \(u\) proves the claim. For zero scale this also follows from concavity of \(1-f\). For fixed \(q\),
\[
 -\frac{\Delta D}{\Delta k}
   =\frac{U_q}{\alpha}\frac{\mu+\gamma}{1+q\mu}\frac{G(\mu)}{G(\mu+\gamma)}
\]
increases with \(\mu\) by log-concavity and \(q\gamma\le1\). The same cross-product comparison holds at zeros by the ordering of the supports. For \(p_i<p_j\), \(-\Delta D_i\Delta k_j\ge-\Delta D_j\Delta k_i\). In (3), summing both orders with the factor \(h_j^2-h_i^2\), the product of differences is nonpositive. For the term in \(\zeta\) this holds separately. Everything else is affine in the profiles and their derivatives. Taking pairwise covariances thus gives a lower bound by the mean of the energies at this step too. The mass interpolates exactly. At \(\alpha=0\) the field \(k\) vanishes and the comparison requires no quotients.

## 7. Scale endpoints and reduction of the marks

For the full controls of (3) and (8) we use the following bounds, with \(0\le h_i\le1-e\) in the row of own deficit \(e\),
\[
 Z h_i^2,\ Z h_i h_j\le0.195,\qquad (a+Z)h_i^2\le0.865,\qquad
 \zeta h_i^2 h_j\le1.315 .                                            \tag{10}
\]
Check the three functions of \(e\) at both endpoints of the first coordinate of \(Z\), replacing the heights by \(1-e\). Rational Bernstein coefficients with bisection suffice, factoring \(e\) out of the difference in the bound with equality at zero. Let \(C=36.9\). The weighted sums of \(C_i,k_i,\ell_i\) are \(\le C\) by those of \(1/p\) and \(1/(1-p)\). Whenever \(D_i=Y_i/d_i\), the orientation with variable \(p_i\) satisfies
\[
 N_{ij}=\frac1{d_i}\left[\frac{Y_i-Y_j}{p_i-p_j}+Y_i C_j\right]
\]
with the diagonal obtained by differentiation. In particular \(N\ge0\) for nonnegative increasing \(Y\). In both orientations we also use the bound in Section 6.2 for changes in \(N\).

### 7.1. Scales to check

Number the scales starting at zero in both lists,
\[
 s_0=t_0=0,\qquad s_i=100 e^{(i-120)H}\quad(1\le i\le134),\qquad
 t_j=10^{-6}e^{(j-1)H}\quad(1\le j\le145).
\]
For interpolation extend the geometric progressions downwards. Reduce each control with scale below the first positive one as described below. The last controls cover the supports needed for \(s\le360,\ t\le2000\) by
\(s_{134}e^{-6H}<360<s_{134}e^{-5H}\) and likewise for \(t_{145},2000\). Use \(s_i\gamma\le9e^{6H}<22.82\) for nonzero strong controls, including the first positive one when replacing a smaller scale.

For \(\gamma\le1/40\) and \(s\le100\) the last index that can have weight is 125. Its weight is at most \(1/11!\) and its mass, for fixed weak scale, is at most the mean by monotonicity of \(f\). Each control has energy per unit mass \(\ge-128\). Indeed \(0\le\partial_{x_q}U\le U\) by convexity, and the strong logit derivative of \(X\) has weighted norm with \(U/d\) at most ten times the mass. For the latter claim use \(y|f'(y)|\le2 f(ye^{-2h_x})\) by convexity and \(e^{-2h_x}<1/2\). Shifting by two marks costs at most \(e^{2h_x}\) each for weights and denominators. At the last two marks \(s_i\mu\le0.001\) and \(y|f'|\le f\). Thus \(2e^{4h_x}+1<10\) suffices. The relative masses of the two kernels are \(\le158+11h_x<162,\ \le158+2h_x<159\). By (10) it suffices to have
\[
 0.7515+0.195(162+159)/2+0.865\cdot4C/2+2\cdot0.195\cdot36.72<128.
\]
Consequently omit 125 only in this region, requiring \(0.000555\) in place of \(0.000551\) for the remaining controls, since \(0.000555-(128+0.000555)/11!>0.000551\).

For \(i\le120\) it suffices to take \(g=1\) with any admissible \(\gamma\). For \(121\le i\le134\) use \(g=1,\ \gamma\ge1/40\). For \(121\le i\le124\) add \(g=1/40,\ \gamma\le1/40\). In all cases run through the 146 weak indices. The mixture representation allows \(g=1\) even when \(\gamma\le1/40\). In the latter case the order of reduction matters when using several strong indices with different caps.

Specifically, if \(\gamma\le1/40\), hold \(g=1/40\) fixed during mixing, interpolation and the estimate for index 125. For each remaining pair of controls with \(i\le120\), the weak profile and its derivative in \(g=1/40\) are the mixture of the profile with \(g=1\) at the same scale, of weight \(1/40\), and the zero profile, of weight \(39/40\). The latter is obtained with \(t=0\). By (8) the energy minus \(0.000555 F\) is concave in \(g\). Use this mixture on the grid of 205 marks after recovering the common bound at both endpoints and before dividing by masses. This also covers interpolations crossing \(s=100\).

### 7.2. Reduction of small controls

The following bounds apply on the 205 marks. For a weak control \(t\le10^{-6}\) it suffices to use \(t=0\) with additional margin \(128\cdot10^{-6}\) times its mass. By convexity \(0\le\ell\le t/q\), \(0\le\partial_{x_q}U\le U-1\le t\). The increase in \(D\) lies between zero and \(t D^0\). The increments of \(N\) in both orientations are nonnegative by the formula for \(Y_i\) in Section 7 applied to the difference. The changes in weak and strong derivatives in the sum norm cost \(2t F^0,11t F^0\) by Section 7.1, where \(F^0=\sum D^0\). The products \(D_i B_j\) increase with total increment on both axes \(\le t F^0[4C+(1+t)C]\), using \(\sum\ell\le Ct\). The retained cubic products increase. Only the negative part of the logit term is adverse. In total it suffices to allow
\[
 0.7525+0.195(316+13h_x)/2+0.865(4C+1.0001C)/2+2\cdot0.195\cdot36.72<128
\]
in units of \(t F^0\), including a target of up to \(0.001\) per unit mass.

Next, for \(0\le s\le b=s_1<10^{-6}\) it suffices to take \(s=0,b\) with additional margin \(0.0019\) at both endpoints. Let \(\xi=s/b\). For \(X,k\) first use the chords with parameters \(1-\xi,\xi\). The energy of the chord dominates the interpolated energy by Section 6.3, and the mass is affine. For
\[
 R(v)=1-\xi+\xi f(v)-f(\xi v),\qquad \rho(v)=\min(1,v^2/8),
\]
we have \(0\le R\le\rho,\ 0\le v R'(v)\le2\rho\). Nonnegativity follows from convexity. For \(0\le v\le\sqrt8\) use \(0\le f''\le1\) on \([0,4]\), giving \(R\le\xi(1-\xi)v^2/2\) by linear interpolation and \(vR'\le\xi(1-\xi)v^2\). Throughout \(v\ge0\), by convexity and monotonicity, both \(R\) and \(vR'\) are at most one. Indeed \(R\le1-f(\xi v)\) and \(vR'\le-\xi v f'(\xi v)\le1-f(\xi v)\), with the right derivative convention. This covers the saturated region from \(\sqrt8\) onwards. To change \(X\) while keeping \(k\) on its chord, use \(v=b\mu_p\). The density decreases by at most \(\rho(v)U/d\) and its derivatives change by at most three times that amount. The subtracted linear term costs at most \(m_0\) per unit decrease for any nonnegative target. The chord field has sum \(\le C b<0.001\). By (3), (8), (10) and the bound for changes in \(N\), the loss in units of \(\sum\rho(v)U/d\) is less than
\[
 0.2485+0.865(158+3h_x)+1.09(3C+0.001)+2\cdot0.195(36.72+C)<288 .
\]
Changing the field \(k\) to its true value now increases it by at most \(\rho(b/p)/(1-p)\) by the same remainder with argument \(b(\mu_p+\gamma)\). The kernel \(N\) is unchanged and the cubic term increases. The allowance is \(\le0.4325\,d_k F(0,t)\), with \(d_k=\sum w_i\rho(b/p_i)/(1-p_i)\).

To calculate the relative allowance put \(z=\min(1,b\mu_p)\) and denote by \(\langle\cdot\rangle_d\) the average with weights \(w_p w_q/d\). The expectations of \(\rho(v),z\), decreasing functions of \(p\), with weights proportional to \(U/d\) are maximal for \(U=1\) by the conditional density ratio argument and because \(U\) increases. In particular \(F(b,t)\ge(1-\langle z\rangle_d)F(0,t)\). Replace \(b\) by \(10^{-6}\) when checking by intervals the inequality
\[
 \frac{288\langle\rho(v)\rangle_d+0.4325 d_k}{1-\langle z\rangle_d}<0.0019.
\]
Where the two origins meet, add the margins, reducing \(t\) first and then \(s\). Evaluate the endpoint \(t_1=10^{-6}\) directly as an ordinary control.

### 7.3. From 205 to 95 marks

In the strong row \(k\le k_1=(1-X_p)/(1-p)\) since \((1-f(y))/y\) decreases. Let \(J_1=\sum w_i k_{1,i}\). Subtracting \(D_i B_j\) from \(N_{ij}\) leaves, apart from \(U_q/d_i\), the factor
\[
 \frac{X_i-X_j}{p_i-p_j}-X_i k_j\ge0 .
\]
Indeed for \(k=k_1\) this is \((1-p_i)L(k_1)_{ij}\), nonnegative because \(k_1/(1+p k_1)\) decreases. By differentiation the latter condition is equivalent to \(-y f'(y)\ge p f(y)(1-f(y))\) with \(y=s\mu_p\). In the weak row subtract \(D_i C_j\), leaving \(X_p/d_i\) times the nonnegative divided difference of \(U\). Keep the correction \((a+Z)\sum D_i\ell_j(h_j^2-h_i^2)\) separate in twice the energy.

Let \(I=\{-42,\ldots,52\}\) on each axis, with subscript \(I\) to restrict all sums. Here write \(\Delta\) for the full sum minus the restricted sum. Let \(\mathcal N,\mathcal N'\) be the masses of \(N\) in the two orientations, with all three weights. Restriction loses at most
\[
 \begin{split}
 \mathcal L={}&0.7515\,\Delta F\\
 &+0.195\left[\sum_{(p,q)\notin I^2} w_p w_q D_{pq}
    \big((J_1-x_p)_++(-x_q)_+\big)+F_I\Delta J_1\right]\\
 &+0.4325(j\Delta F+F_I\Delta j)+0.0975\Delta(\mathcal N+\mathcal N').
 \end{split}                                                         \tag{11}
\]
Here \(j=\sum w_i\ell_i\). To justify this, in the form (1), (2) recover the nonnegative terms with factors \(a+Z,a-Z\) using the residual kernels above and omit the external portions of those terms and of the cubic terms. The weak logit leaves \(x_q\), and the strong one \(x_p-J\). The change in the retained block is at most \(0.195 F_I\Delta J_1\). The weak correction costs \(\le0.4325\Delta(Fj)\). Use (10) also for the negative terms of \(N\).

For each index of the current sum, full or restricted, form \(S_i=\sum_{j\ne i}w_j/(p_i-p_j)\). In a row the inner mass of \(N\) is exactly
\[
 \sum_i w_i\left[2D_i(S_i+\sum_j w_j C_j)+h_x\partial_{x_i}D_i\right].
\]
Sum with the outer weight. The two derivatives of \(1/d\) together contribute the relative factor \(-(1-p)(1-q)(p+q)/d\). Use \(\partial_{x_p} X=-s\mu_p f'(s\mu_p)\), \(\partial_{x_q}U=U-1+g t f'(t\mu_q)\).

The index in the list of allowances is \(b=2{\bf1}_{i\le1}+{\bf1}_{j=0}\), now referring to the scales \(s_i,t_j\). Prove by intervals over the \(135\cdot146\cdot2\) combinations of scales and caps
\[
 F_I>0,\qquad
 10^6\mathcal L+(555+1900{\bf1}_{i\le1}+128{\bf1}_{j=0})F
 < d_b F_I,\qquad (d_0,d_1,d_2,d_3)=(634,704,2500,2620).
                                                                    \tag{12}
\]
The vector is common to both caps. Charge the cost of the extension in Section 8 to the margin of Section 6.2 on the full mass, since \(F_I\le F\). Intervals of 182 bits of precision can be used for this test. At each call to \(f\) and its derivative first check \(y>19.682\) or the sign of \(P(y)\) for \(y<19.682\).

## 8. Eliminating the continuum of \(\alpha\) with 95 marks

For each group \(s,g\) and fixed weak profile, \(D,N\) are fixed. In the strong row the dependence on \(k\) in (3) is \(\sum w_j k_j V_j\), with
\[
 V_j=(a+Z)(T h_j^2-W)+\zeta W h_j,\qquad
 T=\sum w_iD_i,\quad W=\sum w_iD_i h_i^2 .
\]
This is increasing in the mark and \(|V_j|\le4.006 T\). In this term alone use the polynomial without truncation at its root. At \(b=19.68\) check by rational arithmetic for \(0\le i\le18\)
\[
 |P^{(i)}(b)|<4\cdot10^{-12}\sum_{l=0}^{63}b^l/l!.
\]
Taylor expansion at \(b\) gives \(|P(y)|e^{-y}<4\cdot10^{-12}\) for \(y\ge b\). By \(\sum w_j/(1-p_j)\le36.9\) the loss is \(<3\cdot10^{-10}F_I\). This was allowed for in Section 6.2. Retain the truncation in \(X,N,k_1\).

Write
\[
 G(y)=(1-e^{-y}P(y))/y,\quad H_i=(-1)^i G^{(i)},\quad
 A=s\alpha,\quad y=s/p-A,\quad k=AG(y)/p.
\]
Check throughout \(y\ge0\) by coefficients that
\[
 H_0,H_1,H_2,H_3>0,\quad H_0H_2-H_1^2>0,\quad
 H_0H_3-H_1H_2>0,\quad H_1H_3-H_2^2>0.                               \tag{13}
\]
Indeed \(y^{i+1}e^y H_i=i!e^y-Q_i\), with \(Q_0=P,\ Q_{i+1}=(i+1+y)Q_i-yQ_i'\). Check zeros through degree \(i\) and positivity from \(i+1\) onwards, automatic beyond the degree of \(Q_i\). In each difference of products with \(i+j=u+v\) multiply by \(y^{i+j+2}e^{2y}\). This gives \(c e^{2y}-R e^y+S\), with derivative of order \(n\) at zero
\(c\,2^n-\sum_j R_j(n)_j+n! S_n\), using falling factorials. Check zero through \(i+j+1\) and positivity thereafter. To close the tail check \(c\,2^n>\sum|R_j|(n)_j\) at \(n=40,42,42\), respectively, beyond the degree of \(S\) and at least twice that of \(R\). The ratio of successive values of each falling factorial is then at most two.

For \(s>0\), \(k_\alpha=(s/p)(H_0+A H_1)>0\). The derivative of its logarithm with respect to \(A\) at fixed \(p\) is \((2H_1+A H_2)/(H_0+A H_1)\). The negative of the derivative of this fraction in \(y\) at fixed \(A\) has numerator
\[
 2(H_0H_2-H_1^2)+A(H_0H_3-H_1H_2)+A^2(H_1H_3-H_2^2)>0 .
\]
Thus as \(\alpha\) increases, the ratio of the new value of \(k_\alpha\) to the previous one increases with \(p\). For \(J=\sum w_i k_i\) the mean of \(V\) with weights \(w_i k_{\alpha,i}/J_\alpha\) is increasing by covariance. Thus \(\sum w_i k_i V_i\) is convex as a function of \(J\). On each interval \([l,u]\) of \(\alpha\), bounding it below by its tangent at \(l\) amounts to using the segment between \(k(l)\) and
\[
                 k^*=k(l)+k_\alpha(l)\frac{J(u)-J(l)}{J_\alpha(l)}.       \tag{14}
\]
At the start of an interval, the upper endpoint of the preceding tangent is a valid lower bound for the true knot value. Thus the list consisting of the first control and one right tangent endpoint per piece suffices. The tangent weights are those of \(I\). This reduction precedes rounding of the past.

### Parameter coverage

For \(s=0\) use only \(k=0\). Otherwise the full interval to cover is
\[
 l_0=\max(0,1-g,1-22.82/s),\qquad
 u_0=\begin{cases}39/40&s>100,\ g=1,\\1&\text{otherwise}.\end{cases}
\]
If \(s<0.03\), use a single piece. If \(0.03\le s<3\), use three equal pieces. For \(s\ge3\) add in order all interior points \(1-v/s\) for \(v\in\{10.4,5.2,2.6,1.3,0.65,0.28\}\). Check inclusions with intervals. There are 139 groups of \((s,g)\), with 1, 72, 5, 34, 7, 5 and 15 groups of list sizes \(1,2,3,4,6,7,8\), respectively. This gives 493 strong controls and \(493\cdot146=71978\) pairs. Identify the weak scale by its index, including zero.

## 9. Finite form with two products of moments

In each orientation let \(i\) denote the outer index and \(j\) the index running through the row. Include the outer and inner weights in \(D_j,N_{jl}\), the inner weight in \(B_j\), and similarly in the auxiliary fields. Define \(D^0_{pq}=w_pw_q X_p/d(p,q)\). One may use a common positive scale multiplying \(D^0,D,D^1,N,\mathsf K\) and the transfers, with the same scale in the comparison mass. The following formulas omit this scale.

* Strong row. Fix \(q\) and factor out \(U_q\), restoring it when summing. Use \(D_j=D^0_{p_j q}\), \(v_j=\min(k_j^*,k_{1,j})\), \(B_j=w_j((1-q)/d_j+v_j)\), \(J_v=\sum w_j v_j\), \(a_j=w_j(k_j^*-v_j)\), \(B^1_j=D^1_j=0\). Here \(k^*\) also denotes the initial control when applicable. Put
\[
 N_{jl}=D_j B_l+\frac{w_q w_j}{d_j}\,w_l
           \left(\frac{X_j-X_l}{p_j-p_l}-X_j v_l\right).
\]
* Weak row. Fix \(p\) and use \(D_j=D^0_{p q_j}U_j,\ B_j=w_j(1-p)/d_j,\ J_v=0,\ a_j=B^1_j=w_j\ell_j,\ D^1_j=D^0_{p q_j}\). Put
\[
 N_{jl}=D_j B_l+D^1_j w_l\frac{U_j-U_l}{q_j-q_l}.
\]
On each diagonal the weight times the quotient is \(h_x\) times the logit derivative. These derivatives of \(X,U\) are those of Section 7.3. Symmetry of \(N\) follows from (2), and \(N_{jl}\ge D_j B_l\) by Section 7.3.

In each row use
\[
 \begin{split}
 C=\sum B,\quad T=\sum D,\quad C_1=\sum B^1,\quad T_1=\sum D^1,\quad
 P=TB,\qquad &\mathsf K=N\mathbf1-CD,\quad \kappa=N\mathbf1,\\
 d_j^{\rm loc}=T a_j-D_j\sum a_l,\qquad
 M_0&=a(P+\mathsf K+d^{\rm loc}),\\
 M&=P-\mathsf K+2D(x-J_v)+d^{\rm loc}.
 \end{split}
\]
Products of vectors without a dot are componentwise. With own deficit \(e\), \(Z=Z(p_{\rm ext},e)\), \(\zeta=\partial_e Z\) and outer mark \(p_{\rm ext}\), the doubled expression to use is
\[
  2H=(M_0+Z M)\cdot h^2-Zh^\top N h+
        \zeta[(B\cdot h)(D\cdot h^2)+(B^1\cdot h)(D^1\cdot h^2)].       \tag{15}
\]
In the weak row this reproduces (8) and the correction for \(\ell\). In the strong row omit only \(\zeta(D\cdot h^2)(a_{\rm vec}\cdot h)\ge0\) from the part with \(k^*-v\), where \(a_{\rm vec}=(a_j)\). In particular the term in \(x-J_v\) must not receive a second correction for \(\sum a_j\). The target is for the sum of the **halves** of (15), again with the outer \(U_q\) in the strong rows, plus \(\sum_{p,q}D^0_{pq}U_q(m_0-h_{pq})\), to exceed \(d_b F_I/10^6\).

## 10. Rounding with a single source of randomness

Let \(K\) be the number of steps, \(\Delta=1/K,\ \delta=\Delta^2/8\). With a single uniform variable \(u\in[0,1]\) round all \(e_p,1-r_q,\theta\) by
\[
 R(x)=\Delta(\lfloor Kx\rfloor+{\bf1}_{u<\{Kx\}}).
\]
This preserves orders, intervals and means. On interchanging orientations use the uniform variable \(1-u\) except for ties of probability zero. In each row the own deficit \(e\) rounds to \(e^*=R(e)\), each height to \(h_j^*=R(e+h_j)-R(e)\). With \(v=\{u-\{Ke\}\}\) the errors
\[
 \eta_j=h_j^*-h_j=\Delta({\bf1}_{v<\{Kh_j\}}-\{Kh_j\}),\quad
 \eta_0=e^*-e=\Delta({\bf1}_{v\ge1-\{Ke\}}-\{Ke\})
\]
are centred, of modulus \(\le\Delta\) and variance \(\le2\delta\). The first decreases and the second increases in \(v\). For any \(G\) smooth on the rounding segment,
\[
 -\delta\sup(-G'')_+\le\mathbb E G(e^*)-G(e)\le\delta\sup(G'')_+,\quad
 -2\delta\sup(G')_+\le\mathbb E[G(e^*)\eta_j]\le2\delta\sup(-G')_+ .
\]
The second comparison uses the secant through the two values of \(e^*\). Also \(\mathbb E[Z(e^*)\eta_j\eta_l]\ge0\). If the mean of \(Z(e^*)\) is positive, under the probability measure proportional to this weight both variables have nonpositive mean and their covariance is nonnegative.

At each rounded value of \(e\) use the interval between the two neighbours one step away, clipped to \([0,1]\). Let \(Z_-,Z_+\) be the values of \(Z\) at its endpoints, and \(z_1,z_{2+},z_{2-},z_3\) nonnegative upper bounds for \(Z',Z'',-Z'',Z'''\) on this interval. The maxima over the restricted Bernstein coefficients and zero suffice. With \(M_+=\max(M,0),M_-=\max(-M,0)\) put
\[
\begin{split}
 G&=2CD+TB+2C_1D^1+T_1B^1,\\
 p_0&=\sum_j(M_{0,j}+\max(Z_-M_j,Z_+M_j))_+
                       +\Delta z_1(CT+C_1 T_1),\\
 p_1&=z_1[2(M_-+\kappa)+G],\\
 p_2&=\tfrac12[z_{2+} M_++z_{2-}(M_-+\kappa)]+z_{2-}G,\qquad
 p_3=z_3 G/6 .
\end{split}
\]
On the grid subtract from half of (15) the quantity
\[
               \delta[p_0+p_1\cdot h^*+p_2\cdot(h^*)^2+p_3\cdot(h^*)^3].
                                                                         \tag{16}
\]

To show that the expectation of the corrected value does not exceed the initial value, first use endpoints and derivatives on the common rounding segment. On the diagonal the change in \(Z\) costs \(\delta(z_{2+}M_++z_{2-}M_-)\cdot h^2/2\), and its product with the linear errors at most \(2\delta z_1 M_-\cdot h\). The quadratic error is included in the first summand of \(p_0\). In the term with \(N\) discard the product of two errors by its sign and use symmetry and \(h^\top N h\le\kappa\cdot h^2\). This leaves \(\delta z_{2-}\kappa\cdot h^2/2+2\delta z_1\kappa\cdot h\).

For each product with \(\zeta\) put \(V=B\cdot h,\ W=D\cdot h^2,\ U=D\cdot h\). Before applying the factor \(1/2\) expand \(\zeta(e^*)(V+B\cdot\eta)(W+2D\cdot(h\eta)+D\cdot\eta^2)\). The change in the term without \(\eta\) costs \(\delta z_3 VW\), the linear terms \(\le2\delta z_{2-}(CW+2VU)\) and the remainder \(\le2\delta z_1(VT+2CU+\Delta CT)\) by Cauchy's inequality and \(|B\cdot\eta|\le\Delta C\). Use \(2VU\le CW+T B\cdot h^2,\ 3VW\le(2CD+TB)\cdot h^3\) by products of two and three factors. Repeat with \(B^1,D^1\). This gives (16) first at \(h\) with the bounds on the common segment. By Jensen's inequality for powers of \(h^*\) and positivity of the coefficients of the allowance, its expectation can only increase when using rounded heights and bounds extended to both neighbours. The affine term of the sum carries over without error.

## 11. Transfers and row minima

Henceforth \(\theta,e_p,r_q,h_{pq}\) denote grid values. Different witnesses may be used for each value of \(\theta\). For a group, both lists share two arbitrary finite vectors \(e^0_p,r^0_q\) and two arbitrary finite matrices \(u_{pq},v_{pq}\), with \(H^0=1-e^0_p-r^0_q,\ \Delta e=e_p-e^0_p,\ \Delta r=r_q-r^0_q\). Use the following split of the affine part of the objective.
\[
 \begin{array}{ll}
 \text{weak row }p & U_q[(D^0_{pq}-u_{pq})\Delta e+v_{pq}\Delta r],\\
 \text{strong row }q & U_q[u_{pq}\Delta e+(D^0_{pq}-v_{pq})\Delta r+
                                         D^0_{pq}(m_0-H^0)] .
 \end{array}                                                         \tag{17}
\]
This is an equality for each pair. In the strong row keep \(U_q\) outside the transfer as well. Thus the strong row minimum is independent of the weak control and conversely. Sum with the true factors \(U_q\) before dividing by the mass.

A row with own mass \(\tau=\theta\) in the weak case or \(1-\theta\) in the strong case has own deficit \(e\in[0,\tau]\), and the height vector ranges over
\[
                   \tau-e\le h_1\le\cdots\le h_n\le1-e .               \tag{18}
\]
Replace the deficit of each opposite mark in (17) by \(1-e-h_j\). Summing over those marks gives an affine function \(C_{\rm tr}(e)+b_{\rm tr}\cdot h\). Allowing the choices in (18) independently in each row can only lower the minimum. If in a weak row all \(D_j=0\), its terms in (15) and (16) vanish. To obtain the affine minimum take the endpoint for the own deficit corresponding to the sign of its coefficient, and for the other vector take the minimum of its prefix sums, including the empty prefix, multiplied by \(1-\tau\). This uses the fact that a decreasing vector between 0 and \(1-\tau\) belongs to the convex hull of these prefixes.

### 11.1. Eliminating the kernel with a quadratic form

Put \(R=N-(DB^\top+BD^\top)/2,\ L_R=\operatorname{diag}(R\mathbf1)-R\). The matrix \(R\) is symmetric with nonnegative entries by both orientations of \(N_{jl}\ge D_j B_l\) within the row. For any vector \(y\),
\[
 -h^\top R h\ge-(R\mathbf1)\cdot h^2+2h^\top L_R y-y^\top L_R y ,
\]
by \((h-y)^\top L_R(h-y)\ge0\), a sum of squares of differences. Choose \(y\) equal to the negative of the reference deficits of the opposite marks so that it can be reused. Before the allowance (16), this gives the following lower bound for half of (15) plus the transfer,
\[
 \begin{split}
 \Phi(h)&=c+b\cdot h+\tfrac12 A\cdot h^2+
       \frac12 V D\cdot(\zeta h^2-Zh)+\frac12 V_1\zeta D^1\cdot h^2,\\
 c&=C_{\rm tr}(e)-Z y^\top L_R y/2,\qquad
 b=b_{\rm tr}+Z L_R y,\qquad A=M_0+Z(M-R\mathbf1),\\
 V&=B\cdot h,\qquad V_1=B^1\cdot h .
 \end{split}                                                         \tag{19}
\]
In particular \(R\mathbf1=\kappa-(CD+P)/2\). In the product \(N y\) one can reuse the divided difference, common to all rows of each orientation before multiplication by the outer factor and the reciprocal of \(d_j\).

### 11.2. Eliminating the two products of moments

For each row and each \(e\) use a freely chosen support vector \(H\). Write \(x=h-H,\ L=D(2\zeta H-Z),\ Q=2\zeta D^1 H\). The exact identity is
\[
 \Phi(h)=\Phi(H)+\nabla\Phi(H)\cdot x+
 \tfrac12(A+\zeta V D+\zeta V_1 D^1)\cdot x^2+
 \tfrac12[(B\cdot x)(L\cdot x)+(B^1\cdot x)(Q\cdot x)].
\]
For any \(c_*>0\) use
\[
 (B\cdot x)(L\cdot x)\ge-\frac{((c_* B-L)\cdot x)^2}{4c_*}
       \ge-\mathcal J\cdot x^2,\quad
 \mathcal J_j=|c_* B_j-L_j|\frac{\sum_l|c_*B_l-L_l|}{4c_*}.
\]
The first inequality drops the square of \((c_*B+L)\cdot x\). The second is the weighted Cauchy inequality. Similarly use \(\mathcal J^1\) for \(B^1,Q\) with its own constant. Any componentwise upper bound is valid.

If the witness is used for \(\tau\in[\tau_0,\tau_1]\), put \(\lambda=\max(0,\tau_0-e)\). By (18),
\[
 V\ge\lambda\sum_{l<j} B_l+h_j\sum_{l\ge j}B_l.
\]
Use this inequality in the term with \(x_j^2\) and its analogue for \(V_1\). Define
\[
\begin{split}
 R_j^*&=\zeta\lambda(D_j\sum_{l<j}B_l+D^1_j\sum_{l<j}B^1_l)
                              -\mathcal J_j-\mathcal J^1_j,\\
 G_j^*&=\zeta(D_j\sum_{l\ge j}B_l+D^1_j\sum_{l\ge j}B^1_l),\\
 V^*&=B\cdot H,\quad V_1^*=B^1\cdot H,\quad
 W^*=\tfrac12D\cdot(\zeta H^2-ZH),\quad W_1^*=\tfrac12\zeta D^1\cdot H^2,\qquad
 D^*=V^* L+V_1^* Q .
\end{split}
\]
The final expression to minimize is
\[
 c-\delta p_0+\sum_j
    [q_{0j}+(q_{1j}-\delta p_{1j})h_j+
          (q_{2j}-\delta p_{2j})h_j^2+(q_{3j}-\delta p_{3j})h_j^3],
\]
where, componentwise,
\[
 \begin{split}
 q_0&=H(R^*H-D^*)/2,\\
 q_1&=b+W^*B+W_1^* B^1+D^*/2-R^* H+G^* H^2/2,\\
 q_2&=(A+R^*)/2-G^*H,\qquad q_3=G^*/2 .
 \end{split}                                                         \tag{20}
\]
In the constant term \(V^*W^*+V_1^*W_1^*\) cancel against the products of \(H\) and the \(W^*B+W_1^*B^1\) parts of the gradient. It suffices to use the same \(H\) in both products of moments.

### 11.3. One pass for all splits in an interval

For integer \(m=Ke\) from 0 to \(K\tau_1\), initialize a table to zero on the integers from \(\max(0,K\tau_0-m)\) to \(K-m\). Run through the marks from last to first. At each mark add to the table the polynomial in (20) with the allowances, evaluated at each index divided by \(K\), and replace each entry by the minimum of the suffix starting there. By induction this is the minimum over the processed marks with the lower bound on height given by the index. For \(o=K\tau\) between \(\max(K\tau_0,m)\) and \(K\tau_1\) take entry \(o-m\), adding the constant. Minimize over \(m\). This gives the bounds for all rows for all splits in the interval. In the strong orientation index the result by \(K-o\).

For each pair and each index \(K\theta\), sum **for the same witness** all weak rows and all strong rows multiplied by their respective \(U_q\). After summation one may take the maximum of these lower bounds over different witnesses covering that index. Divide by \(F_I=\sum D^0_{pq}U_q>0\). For each weak control the minimum over splits and strong controls must exceed the corresponding \(d_b/10^6\) in (12). This condition suffices because (17) is exact and rounding preceded the choice of witnesses.

## 12. Parameters for reproducing the witnesses

Any witness giving the inequalities may be chosen. The following rules specify the search used in the first pass. Each triple \((\vartheta,l,u)\) gives a real reference and all covered integer indices of \(K\theta\), including both endpoints. The real reference need not lie in the interval. Select the first applicable condition in the table.

| Condition | \(K\) | \(\alpha_0\) | References and coverage |
|---|---:|---:|---|
| \(g=1/40\) | 56 | 1 | (.355,0,32), (.81,33,56) |
| \(s<.008\) | 28 | .50 | (.22,0,11), (.60,12,20), (.81,19,28) |
| \(s<.04\) | 32 | .52 | (.22,0,10), (.295,5,16), (.57,13,22), (.81,21,32) |
| \(s<.25\) | 40 | .45 | (.18,0,9), (.355,8,19), (.57,18,28), (.81,26,38), (.98,36,40) |
| \(s<1.6\) | 40 | .57 | (.18,0,10), (.355,6,16), (.375,10,21), (.57,18,29), (.81,27,39), (.95,34,40) |
| \(s<4\) | 36 | .83 | (.18,0,12), (.43,9,21), (.575,16,27), (.77,20,36) |
| \(s<21\) | 32 | 1 | (.18,0,10), (.255,5,16), (.4,10,22), (.77,18,32) |
| \(s\le100\) | 40 | 1 | (.18,0,9), (.255,5,17), (.335,11,25), (.81,23,40) |
| Otherwise | 32 | .975 | (.29,0,17), (.81,18,32) |

### 12.1. Common reference and split

Normalize approximately by the mass with \(t=0\) using the same positive scalar in all lists of the group. For the search take the strong row of \(s\) with \(k\) extended to \(\alpha_0\), without tangent increment, and the weak row of \(t=0\). Use the functional given by the sum of (15) divided by two, plus \(\sum D^0(e_p+r_q)\), ignoring constants. Differentiate with respect to the deficits, including their effects through \(h\). In each coordinate the projection weight is the sum of the absolute values of \(M_{0,j}\) for all incident pairs in both orientations, with a minimum of \(10^{-25}\).

For reference \(\vartheta\) initialize the joint deficit vector \(x\) and the extrapolated point \(y\) at \(0.6\vartheta\) for \(p\) and \(0.6(1-\vartheta)\) for \(q\). Take step \(r=0.3\). In 65 attempts numbered \(k=0,\ldots,64\), with functional \(Q\), gradient \(g=\nabla Q(y)\) and weights \(w\), project \(y-rg/w\) with these weights onto the respective decreasing lists with boxes \([0,\vartheta]\) and \([0,1-\vartheta]\). To project, pool adjacent blocks that violate the order, assign the weighted mean of each block and clip to the box. If the result \(\hat x\) and \(d=\hat x-y\) satisfy
\[
 Q(\hat x)\le Q(y)+g\cdot d+\sum w_i d_i^2/(2r)+10^{-14},
\]
set \(y=\hat x+k(\hat x-x)/(k+3),\ x=\hat x\) and multiply \(r\) by 1.13. Otherwise set \(y=x\) and multiply the step by 0.42.

Use the final \(x\) for \(e^0,r^0\). In each orientation normalize over the rows the weights \(\pi_i\) proportional to \(T_i+0.15\sum_j\mathsf K_{ij}+10^{-26}\). Let \(\partial_h\) be the derivative of a row with own deficit fixed. Choose
\[
 u_{pq}=\partial_{h_{pq}} H_q^{\rm strong}+\pi^{\rm strong}_q\partial_{e_p}Q,
 \qquad
 v_{pq}=\partial_{h_{pq}} H_p^{\rm weak}+\pi^{\rm weak}_p\partial_{r_q}Q .
\]
Here \(H_q,H_p\) already include the factor \(1/2\) corresponding to (15), and evaluations are at the reference. Round the witnesses to finite binary scalars, sharing exactly those values in both orientations.

### 12.2. Support for (20)

In each row and for each rounded own deficit \(e\), start with \(H^0\) clipped to \([\max(0,\tau_{\rm ref}-e),1-e]\), where \(\tau_{\rm ref}\) is \(\vartheta\) or \(1-\vartheta\) according to orientation. For (19) take six gradient steps
\(H\leftarrow H-1.536\nabla\Phi(H)/w\),
projecting after each step onto increasing heights in this box with weights
\[
 w_j=\max(10^{-32},|A_j|+\zeta G_j+Z(CD_j+P_j)).
\]
Here \(G\) is as in (16). Set heights below \(2^{-1000}\) to zero so that all half-heights used as scalars are exact. For the Cauchy bound take \(c_*\) close to
\(\max(10^{-40},\sum |L_j|/\max(C,10^{-40}))\) and similarly with \(Q,C_1\) for the second bound. The vectors \(H\) and positive scalars may vary with the control of their own orientation. The computation of these witnesses may use approximations. The verifier re-evaluates all terms of the inequality with intervals for those fixed values.

### 12.3. Supplementary check

Retain the entire first pass. For \(g=1\) and the following scale indices keep all table parameters and **add** the triple \((0.28,4,14)\) to the reference list.

| Strong index \(i\) | Weak indices \(j\) |
|---:|---|
| 73 | 51 |
| 74 | 50, 51, 52, 53 |
| 75 | 55 |

For each of these six index pairs cover all four strong controls and all 41 splits again, taking the maximum over all applicable references after summing both orientations. Store the \(6\cdot4\cdot41=984\) supplementary lower bounds separately. Each new bound must be at least the old one, with equality outside indices \(4,\ldots,14\) if the original witnesses use the same binary values. Acceptance requires every value in this supplementary check and every first-pass value for the remaining index pairs to pass the strict comparison.

## 13. Arithmetic and acceptance criteria

1. Form the inputs with intervals of at least 182 bits of precision. On conversion to 53-bit binary enclose each endpoint outwards and check inclusion, representing 0 and 1 exactly where appropriate. Treat the decimals in the polynomial coefficients, \(a,m_0\), the steps and the allowances as rationals. References used solely to select witnesses may be binary.
2. In checking rows one can represent intervals \([l,u]\) by \((-l,u)\) with all arithmetic rounded towards \(+\infty\). For general products take the maximum of the four products for the upper endpoint and the maximum of the four negated products, incorporating the sign before multiplication, for the negated lower endpoint. For two nonnegative intervals the two monotone products suffice. One may intersect with the nonnegative half-line for terms already proved nonnegative. For Cauchy losses and allowances an upper bound suffices. For example, if \(M\) has upper endpoint \(v\), the value entering \(p_0\) is bounded above by \(\max(\underline Z_- v,\overline Z_+ v)\) since \(Z\ge0\). The gradient and projection only select constants. If the rounding mode changes temporarily, restore and check it before using the inequalities.
3. Work with the negatives of row minima, bounded above, and suffix maxima. For powers \(j=1,2,3\) first divide the negated coefficient with its allowance by \(K^j\), rounding upwards. Apply Horner's rule at nonnegative integer arguments. In the combination, for each strong row use the upper endpoint of \(U_q\) if the computed negative bound is positive and the lower endpoint if it is negative. When dividing by the positive mass use the lower denominator if the numerator is positive and the upper one if it is negative. Finally reverse the sign to recover the lower bound. Take the maximum of the complete lower bounds covering the index. Check finiteness, the rounding environment, the absence of division by zero, overflow and invalid operations, and that subnormals are preserved.
4. In each group cover all integer indices \(0,\ldots,K\). Store the final lower bound for every strong control, weak index and split. To check an allowance it suffices to compare the smallest value at fixed weak index as a binary rational against the exact decimal rational by cross multiplication. Require a strictly positive difference. An index with an inconclusive result admits further witnesses and the original check result must be retained.
5. The first pass of Section 12 must cover 139 groups, 493 tangent controls, \(139\cdot146=20294\) weak profiles counting repetitions, 71978 pairs and \(\sum 146\,n_{\rm strong}(K+1)=2621138\) lower bounds. Check the index set as well as the totals. In the record of this pass the strong indices precede the weak ones and the split index comes last. Each group retains dimensions, references, input and parameter digests, a manifest digest covering sources, compilation and binary, 64-bit results in little-endian order, their digest, minima per weak control in hexadecimal and the net minimum as a fraction. To audit integrity reconstruct the inputs and recompute digests and minima. To recheck the inequalities recompute the rows.

### Verification results

Both programs covered all 2,621,138 positions in the first pass. In each run six lower bounds failed to clear their thresholds, one for each scale pair in Section 12.3. All six had \(g=1\), strong control index zero and \(K\theta=8\) with \(K=40\). The author of the second program worked from the written specification without seeing the first program and recorded the first pass before consulting Section 12.3.

With that reference added, each program recomputed all 984 bounds for the six pairs. All 984 passed. Using these bounds for the six pairs and the original bounds everywhere else, each program certified all 2,621,138 required inequalities. In both runs the smallest excess over the applicable threshold \(d_b/10^6\) was greater than \(0.000004991871802\). It occurred outside the six pairs, at \(i=73,\ j=50,\ g=1\), strong control index zero and \(K\theta=8\) with \(K=40\).

Separate checks passed for the tail in Section 3, the numerical reductions in Sections 5 to 8 and the integer evaluation in Section 14. The row computations rely on the analytic reductions and on directed rounding in the specified arithmetic environment. The choice of witnesses and interval library may vary. Verifying the inequalities afresh requires recomputing the rows.

## 14. Evaluation of the lower bound

We apply Lemma 7 with widening as in [1, §10.10]. After the initial interval of the lemma we use the following five rows in order. The last column gives the lower numerator for enclosing each rational power.

| \(m\) | \(a\) | \(\sigma\) | \(k\) |
|---|---|---|---:|
| \(14001/20000\) | 0 | \(77950485925286167/3000000000000000000\) | 134893233714367145 |
| \(8001/20000\) | 0 | \(5331998405564551/60000000000000000\) | 108017026978962105 |
| \(2001/20000\) | 0 | \(183741979280013399/1000000000000000000\) | 100085828052214486 |
| \(1/4\) | \(173/200\) | 0 | 102691086982704856 |
| \(1/5\) | \(7/4\) | 0 | 100422727111004905 |

The first three rows come from Lemma 6 and the last from (36a). The checks in Section 13 complete the verification of (1). By the criterion in Section 1 this proves (G+) for the fourth row. The six knots of \(\rho\) are
\[
 10^{-8}(38483644,59015102,71562128,72178400,80267226,81978187).
\]
With \(D_*=10^{17}\) and successive knots \(x,y\) put \(v=y/x\). For \(m=i/j\) check by integer arithmetic that
\[
 (k/D_*)^j\le v^i<((k+1)/D_*)^j .
\]
At the first knot \(x_0\) put \(u=W=x_0,\ I=x_0^2/3,\ H=0\). Use \(R=v^m\) with the endpoints above. On each interval, with the initial value of \(W\),
\[
 \Delta u=(1+a)(y-x),\quad
 \Delta I=(1+a)W x\frac{v^2 R-1}{2+m},\quad
 \Delta H=\frac{\sigma W(R-1)}{m x\ln2},\qquad W_{\rm new}=WvR .
\]
Take the lower bound for \(I\) and the upper bound for \(H\) with
\(\ln2>2\sum_{j=0}^{23}1/((2j+1)3^{2j+1})\). The final value is \(u=2299230081/2500000000<1\). The lemma gives
\[
 c\ \ge\ \frac{I+(1-u)W_{\rm inf}}{H+W_{\rm sup}/\rho_{\rm final}}.
\]
With \(I,H\) bounded in the directions indicated, the floor of the rational quotient multiplied by \(10^{17}\) is \(39500988787561045\). Thus \(c\ge 39500988787561045/10^{17}>0.395009\), as claimed.

## References

[1] A. Perez-Valseca. [*Sharper bounds for the convex subset constant in Erdős problem 838*](https://github.com/alejandroperezvalseca/erdos-838/blob/v2.1.0/sharper-bounds/sharper-bounds.pdf), version 2.1.0, Part I, Sections 4–10.

[2] W. Howe, G. Huffman, J. Kohlmeyer and L. Kruer. [*The minimum number of convex subsets of a planar point set*](https://github.com/Ghuffy1/erdos-838/blob/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e/paper/Erdos838.tex), version 1, 12 December 2026. GitHub, commit 8021eda.
