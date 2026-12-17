# Proof guide to finite Julia systems

**The unaccelerated finite Julia polynomials converge uniformly on the closed
real interval $[0,1]$ to the normalized Kneser field $P=A'(1)/A'$.**
The full sequence converges locally uniformly on a fixed connected open
complex neighborhood of that interval inside $|z| < R$. For each fixed
$j\ge 0$ this gives $[z^j]p_n\to P^{(j)}(0)/j!$.

In [Interval](../lean/FiniteJulia/Interval.lean), `finite_julia_interval_convergence`
and `finite_julia_neighborhood_convergence` take only the degree bound,
normalization at zero and order condition below. For the explicit finite
solver, `julia_kneser_limits` gives all three conclusions with no hypotheses.
The [proof of limit selection](#why-the-finite-systems-select-kneser)
uses the residual and the degree bound on two different charts.
The [real reconstruction](../lean/FiniteJulia/Preprint/Tetration.lean) then
gives convergence to Kneser's tetration on compact subsets of $(-2,\infty)$.

**The unaccelerated finite Julia polynomials have no subsequence that
converges pointwise everywhere on the open disk** $|z| < R$.
Lean proves exponential growth at the critical radius and recurring
exponential peaks at fixed angles on every circle in an inner annulus.
The standalone theorem [`finite_julia_angular_divergence`](../lean/FiniteJulia/Divergence.lean)
takes the fixed-point equations and the original $O(z^n)$ condition
directly. The proof uses [CriticalGrowth](../lean/FiniteJulia/Growth/CriticalGrowth.lean) and
[JuliaAngles](../lean/FiniteJulia/Angular/JuliaAngles.lean). [AngularRate](../lean/FiniteJulia/Angular/AngularRate.lean)
identifies the threshold for recurring peaks.

## The finite systems and the conditional theorem

Let $L=a+ib$ be the fixed point of the exponential with $0 < b < \pi/2$,
let $R=|L|$, and put $\rho=(2\pi b/R^2-1)(1-b/\pi)$.
The finite system selects a unique rational polynomial $p_n$ of degree at
most $n$ with $p_n(0)=1$ and
$r_n(z)=e^{-z}p_n(e^z)-p_n(z)=O(z^n)$.
The theorem `juliaSystem_iff_bigO` proves that this punctured-neighborhood
condition is equivalent to the analytic factorization used by the solver.

[`Main.lean`](../lean/FiniteJulia/Estimates/Main.lean) defines $P=A'(1)/A'$ for the normalized Kneser
coordinate and $M_n=\max_{|z|=R}|p_n(z)|$. Its two principal theorems
have different hypotheses.

* `FiniteJulia.compact_estimate` proves that every compact $K\subset\lbrace |z| < R\rbrace$
  has a constant $C_K$ satisfying
  $\sup_K |p_n-P|\le C_K n^{-\rho}M_n$ for every $n\ge 1$.
* `FiniteJulia.conditional_convergence` **assumes** $M_n/n^\rho\to0$.
  It concludes uniform convergence on each such compact set and convergence
  of every fixed Taylor coefficient to the corresponding coefficient of $P$.

The estimate holds unconditionally. The growth hypothesis of the
convergence corollary is false for this family. In fact
$M_n/n^p\to+\infty$ for every fixed real $p$.

## The obstruction at and inside the critical radius

Write $M_n(r)=\max_{|z|=r}|p_n(z)|$ and $M_n=M_n(R)$.
The theorem `julia_critical_exponential` proves

```math
\exists s>1\ \exists n_0\ \forall n\ge n_0,\qquad M_n(R)>s^n.
```

The proof supplies neither a numerical value for $s$ nor a numerical
cutoff. For $0 < r\le R$, the degree bound in
[InteriorGrowth](../lean/FiniteJulia/Growth/InteriorGrowth.lean) gives

```math
M_n(R)\le (R/r)^n M_n(r).
```

Consequently $M_n(r) > (sr/R)^n$ for **all** $R/s < r\le R$ and
$n\ge n_0$. The same $s$ and $n_0$ work in the outer region
$r\ge R$ with lower bound $s^n$ by monotonicity. This includes $11/8$.

### Why the critical circle grows exponentially

Call a subsequence of degrees $v(k)$ slow on a set if every $q > 1$
admits $C_q > 0$ bounding $|p_{v(k)}|$ there by $C_q q^{v(k)}$.
The proof rules out such a subsequence on the closed critical disk.

1. **A local obstruction.** A subsequence slow on that disk and on a
   neighborhood of $L$ would have a geometrically small residual near $L$.
   [SlowResidual](../lean/FiniteJulia/Growth/SlowResidual.lean) and [SlowField](../lean/FiniteJulia/Growth/SlowField.lean)
   would then approximate the polynomials throughout the upper half-disk
   by scalar multiples of the Koenigs field. Compactness near zero would
   extend a nonzero multiple across zero. By
   [OriginObstruction](../lean/FiniteJulia/Growth/OriginObstruction.lean), this would make the field
   $2\pi i$-periodic in the upper half-plane, contradicting its unique zero.
2. **Welding the two charts.** [CriticalWelding](../lean/FiniteJulia/Welding/CriticalWelding.lean)
   constructs an interior chart $X$, an exterior chart $Y$ and a bounded
   connected open test region $U$ meeting both sides of the critical circle.
   [StripLiftEnd](../lean/FiniteJulia/Welding/StripLiftEnd.lean) controls the lift across arbitrarily
   many turns. [StripTurnCover](../lean/FiniteJulia/Welding/StripTurnCover.lean) and
   [WeldingContact](../lean/FiniteJulia/Welding/WeldingContact.lean) cover a small circle about $L$ and
   match the two charts. At each relevant boundary contact, one of
   $X,e^X$ agrees with $Y$ on the exterior side and the other lies in $U$.
3. **A contradiction at the maxima.** If a subsequence were slow on the
   critical disk, step 1 would force exponentially large peaks on
   $\overline U$. Normalize by $B_n=\max_{\overline U}|p_n|$ on the
   extracted degrees. The normalized polynomials tend locally uniformly to
   zero in $U$. The quotient
   $r_n(X(w))/(B_n w^n)$ is bounded inside by the order of vanishing at
   zero, and across the contacts by the degree bound and the exterior
   chart. [ChartSeed](../lean/FiniteJulia/Growth/ChartSeed.lean) and [ChartVitali](../lean/FiniteJulia/Growth/ChartVitali.lean)
   force this quotient to tend to zero near a limiting contact.
   [WeldingObstruction](../lean/FiniteJulia/Growth/WeldingObstruction.lean) then forces the normalized
   peaks to tend to zero, although their norms are one.
4. **All sufficiently large degrees.** [ExponentialAlternative](../lean/FiniteJulia/Growth/ExponentialAlternative.lean)
   extracts a slow subsequence if the eventual exponential bound fails.

In particular, the assumption of a slow critical subsequence in the
earlier [ExteriorRate](../lean/FiniteJulia/Growth/ExteriorRate.lean) squeeze cannot hold.
[CriticalRate](../lean/FiniteJulia/Angular/CriticalRate.lean) gives the unconditional replacement.
For either the liminf or the limsup $G(r)$ of $M_n(r)^{1/n}$, also along
any strictly increasing subsequence,

```math
1<G(R),\qquad G(r)\le G(t)\le (t/r)G(r)\quad(0<r\le t).
```

Both functions are continuous on positive radii. Their equality at $R$
and the exact numerical growth rate remain open.

## Recurring exponential growth at fixed angles

For $R/s < r\le R$, write $q=sr/R$, choose $1 < b < q$ and set
$E_n=\lbrace \theta: |p_n(re^{i\theta})|\ge b^n\rbrace$.
Here $b$ denotes a growth threshold, independent of $\Im L$.
The angular measure $\mu$ is Lebesgue measure on $(0,2\pi]$ divided
by $2\pi$. For $t=(1+b/q)/2$, [JuliaPoisson](../lean/FiniteJulia/Angular/JuliaPoisson.lean) proves

```math
t\le \frac bq+\left(1-\frac bq\right)\frac{1+t}{1-t}\mu(E_n)
\quad(n\text{ sufficiently large}),
```

```math
0<\frac{1-t}{2(1+t)}
\le \limsup_n \mu(E_n)
\le \mu(\limsup_n E_n).
```

[NormalizedPeak](../lean/FiniteJulia/Angular/NormalizedPeak.lean) bounds the normalized $n$th root
on both circles. [AngularGrowth](../lean/FiniteJulia/Angular/AngularGrowth.lean) gives a stronger
estimate by applying the Poisson bound to $\log^+(|p_n|/b^n)$.
If $B=b^n < t^{2n}M_n(r)$, then $M_n(tr)\ge t^n M_n(r) > \sqrt{BM_n(r)}$.
At an inner maximum the positive logarithm therefore exceeds half of
$\log(M_n(r)/B)$. Its outer average is at most
$\mu(E_n)\log(M_n(r)/B)$. The Poisson kernel is bounded by
$(1+t)/(1-t)$. Taking $t=\sqrt{b/q}$ yields

```math
\mu(\limsup_k E_{v(k)})\ge
\frac{1-\sqrt{b/q}}{2(1+\sqrt{b/q})}>0
```

for **every** strictly increasing $v$. The set of recurring angles may
depend on $r,b,v$. Each such angle gives one fixed complex argument where
the sequence is unbounded along that subsequence.
[JuliaAngles](../lean/FiniteJulia/Angular/JuliaAngles.lean) deduces `julia_no_pointwise_subsequence`.

More generally, for every $r > 0$ [AngularRate](../lean/FiniteJulia/Angular/AngularRate.lean) proves

```math
\mathrm{ess}\,\sup_{\theta}\limsup_k
 |p_{v(k)}(re^{i\theta})|^{1/v(k)}
 =\limsup_k M_{v(k)}(r)^{1/v(k)}=:G_v(r).
```

For $0 < b < G_v(r)$ the same angular lower bound holds with $G_v(r)$ in
place of $q$. For $b > G_v(r)$ the sets $E_{v(k)}$ are eventually empty.
These statements leave the endpoint $b=G_v(r)$ undecided.

## The strip end and winding

[StripExistence](../lean/FiniteJulia/Strip/StripExistence.lean) constructs a holomorphic map $F$
on the closed strip $x\le0$, $0\le y\le2\pi-b$ with exponential
identification of the horizontal edges. Its exponential parametrizes
the punctured unit disk on $x < 0$ with one copy of the seam. Uniformly in
$y$ as $x\to-\infty$, the real and imaginary parts of $F$ tend to
$-\infty$ and $+\infty$, and $F'$ tends to $\gamma=2\pi i/(2\pi i-L)$.

For $u_y(t)=\exp(F(t+iy))$, [Winding](../lean/FiniteJulia/Winding/Winding.lean) proves integrability
of the speed on each sufficiently far tail and the uniform limit

```math
\frac{\int_{-\infty}^T |u_y'(t)|\,dt}{|u_y(T)|}
\longrightarrow\frac{|\gamma|}{\Re\gamma}
=\sqrt{1+\left(\frac{a}{2\pi-b}\right)^2}.
```

[PreciseFixed](../lean/FiniteJulia/Constants/PreciseFixed.lean) encloses the fixed point using a
Taylor polynomial and a contraction of the logarithm.
[WindingCost](../lean/FiniteJulia/Winding/WindingCost.lean) proves the ratio is strictly between
$1.00206650036$ and $1.00206650039$ for all sufficiently negative $T$,
with a single cutoff for all heights. This controls length in the
exponential strip coordinate. It gives no bound by itself on $M_n(R)$.

[StripExponent](../lean/FiniteJulia/Winding/StripExponent.lean) proves the algebraic identity
$(2\pi i/L)/\gamma=(\beta-1)+i\omega/2$ for
$\omega=4\pi a/R^2$. A proposed asymptotic law for the harmonic
coefficients of the finite systems remains conjectural.
[HigherFixedPoints](../lean/FiniteJulia/Constants/HigherFixedPoints.lean) separately constructs
exponential fixed points tending to infinity on higher logarithm branches.
Their $\beta$ and $\omega$ tend to zero. The principal fixed point
used in the convergence question is fixed throughout.

## Coefficients and interval convergence

Write $a_j^{(n)}=[z^j]p_n$.
[CriticalCoefficients](../lean/FiniteJulia/Growth/CriticalCoefficients.lean) proves that for some
$c > 0$ and $s_1 > 1$, every sufficiently large $n$ has an index
$c n\le j\le n$ satisfying $|a_j^{(n)}|R^j > s_1^n$.
Thus the quadratic coefficient hypothesis and the weighted sum bounds
in [Main](../lean/FiniteJulia/Estimates/Main.lean), [L2Estimate](../lean/FiniteJulia/Estimates/L2Estimate.lean),
[TailCriterion](../lean/FiniteJulia/Estimates/TailCriterion.lean) and [LogTail](../lean/FiniteJulia/Estimates/LogTail.lean)
cannot hold. The obstruction persists after discarding any
$O(\log n)$ initial coefficients. The growing indices tend to infinity,
which is compatible with convergence at every fixed index.

The following results hold without a growth assumption.

| Verified result | Lean file |
| --- | --- |
| $\lvert a_k^{(n)}\rvert\le C^k$ with a single $C$ for all $n,k$ | [UniformEnvelope](../lean/FiniteJulia/Germs/UniformEnvelope.lean) |
| $\sum_{k=0}^n \lvert a_k^{(n)}\rvert d^k\le 2$ for some fixed $d > 0$ and every $n$ | [UniformEnvelope](../lean/FiniteJulia/Germs/UniformEnvelope.lean) |
| Every subsequence has a locally uniformly convergent further subsequence on one connected open neighborhood of $[0,1]$ | [IntervalLimit](../lean/FiniteJulia/Germs/IntervalLimit.lean) |
| The full sequence converges to $P$ locally uniformly near $[0,1]$ and uniformly on $[0,1]$ | [Interval](../lean/FiniteJulia/Interval.lean) |
| Every fixed coefficient $a_j^{(n)}$ converges to $P^{(j)}(0)/j!$ | [Interval](../lean/FiniteJulia/Interval.lean) |
| $1.97 < \rho < 2$ and $R < 11/8$ | [RadiusBound](../lean/FiniteJulia/Constants/RadiusBound.lean) |
| $M_n < 3.56849357128637$ for $1\le n\le48$, using exact integer certificates | [FiniteBoundary](../lean/FiniteJulia/Coefficients/FiniteBoundary.lean) |
| $\lvert a_k^{(n)}\rvert\le 2^k\binom nk$ for $k\ge2$ | [CramerEstimate](../lean/FiniteJulia/Coefficients/CramerEstimate.lean) |
| Uniform decay of the **residual** on a fixed disk of positive radius around zero | [ExponentialEnvelope](../lean/FiniteJulia/Coefficients/ExponentialEnvelope.lean) |
| $\lvert a_k^{(n)}\rvert/n^\rho\to 0$ for every fixed $k$ | [PowerWeights](../lean/FiniteJulia/Germs/PowerWeights.lean) |
| $\sum_{k=0}^n \lvert a_k^{(n)}\rvert d^k = o(n^r)$ for some fixed $d > 0$ and every $r > 1.97$ | [FixedDiskGrowth](../lean/FiniteJulia/Germs/FixedDiskGrowth.lean) |
| $p_n/n^\rho\to0$ uniformly on fixed closed disks of positive radius about $0$ and $1$ | [FixedDiskGrowth](../lean/FiniteJulia/Germs/FixedDiskGrowth.lean) |
| $p_n(z/n^\rho)\to 1$ uniformly for bounded $z$ | [SmallCoefficients](../lean/FiniteJulia/Germs/SmallCoefficients.lean) |

The bound $C^k$ gives a uniform disk about zero and allows exponential
growth of the weighted sum at radius $R$. Identifying the limit requires
additional control near the two complex fixed points.

### How the uniform coefficient bound works

The proof expands the determinant into nonnegative terms indexed by the
columns supplying a shift. After normalization these weights sum to one.
[PrefixProbability](../lean/FiniteJulia/Coefficients/PrefixProbability.lean) gives a Gaussian bound on the
weight of prefixes with few shifts. [CardinalRank](../lean/FiniteJulia/Sparse/CardinalRank.lean) turns
the missing exponents into a spacing estimate. [SparseGrid](../lean/FiniteJulia/Sparse/SparseGrid.lean)
compares the corresponding interpolation polynomial to a polynomial on an
arithmetic progression of exponents. [SparseLift](../lean/FiniteJulia/Sparse/SparseLift.lean) applies
this to the substitution $x=t^{32}$, leading to the products with exponent
$33/32$ in [PowerProduct](../lean/FiniteJulia/Germs/PowerProduct.lean). [DefectMoment](../lean/FiniteJulia/Coefficients/DefectMoment.lean)
controls the cost of exceptional prefixes in the resulting average.

[ShiftTransfer](../lean/FiniteJulia/Sparse/ShiftTransfer.lean) gives a second use of the determinant
expansion. Write $q_{s,j}(t)$ for the determinant with shift set $s$ and
column $j$ replaced by $(t^i/i!)_i$. For $j\ne k$, $k\notin s$ and $k+1 < n$,
a column exchange gives the exact identity

```math
(k+1)! [t^{k+1}] q_{s,j}(t)=q_{s\cup\lbrace k\rbrace,j}(k)
```

The identity gives a factorial denominator when estimating the forcing term at $-1$.
[MassBelow](../lean/FiniteJulia/Sparse/MassBelow.lean) handles evaluations up to $j$ and
[MassAbove](../lean/FiniteJulia/Sparse/MassAbove.lean) handles larger arguments by removing distant
roots and exponents together. [UniformTail](../lean/FiniteJulia/Sparse/UniformTail.lean) sums the
bounds for $j\ge 3$. For $j=0,1,2$, [ThinMoment](../lean/FiniteJulia/Sparse/ThinMoment.lean)
controls the determinant weight of prefixes with very few unshifted
columns. [TinyMass](../lean/FiniteJulia/Sparse/TinyMass.lean) uses that extra bound to sum the
remaining three series uniformly in $n$.

### How the proof connects zero and one

Write $w_j^{(n)}=a_{j+1}^{(n)}$. [EulerMoments](../lean/FiniteJulia/Euler/EulerMoments.lean)
gives constants $B,A$ independent of $n,m$ and $0 < x < 1$ such that

```math
\left|\sum_{j=1}^{n-1} w_j^{(n)}j^m x^j\right|\le B A^m m!
```

The proof uses cancellations in the sum over nodes. Each free row of
a frozen matrix gives vanishing moments in [FreeMoments](../lean/FiniteJulia/Germs/FreeMoments.lean).
[EulerBound](../lean/FiniteJulia/Euler/EulerBound.lean) uses the mean value theorem repeatedly with
the operator $x\frac{d}{dx}$. [EulerPrefix](../lean/FiniteJulia/Euler/EulerPrefix.lean) then interpolates
on the largest nodes. Together these bounds reduce the sum to the first
few free nodes in [EulerFrozen](../lean/FiniteJulia/Euler/EulerFrozen.lean). [PrefixRows](../lean/FiniteJulia/Euler/PrefixRows.lean)
controls their total contribution even when they have large indices.

Expanding $e^{jt}$ now gives a uniform bound on $p_n(xe^t)$ for complex
$|t|\le 1/(2A)$. [ConnectedGerm](../lean/FiniteJulia/Germs/ConnectedGerm.lean) joins this region
to the disk about zero and applies Montel's theorem. [IntervalLimit](../lean/FiniteJulia/Germs/IntervalLimit.lean)
states the resulting unconditional compactness theorem.

[JuliaSector](../lean/FiniteJulia/Germs/JuliaSector.lean) also proves uniform bounds at $e^{-t}$
for $|\arg t|\le\theta < \pi/66$. [ResidualBall](../lean/FiniteJulia/Growth/ResidualBall.lean)
transfers these bounds to a sector near zero.
[JuliaCover](../lean/FiniteJulia/Germs/JuliaCover.lean) and [ShellTransfer](../lean/FiniteJulia/Growth/ShellTransfer.lean)
give criteria for covering the entire disk. [BernsteinExterior](../lean/FiniteJulia/Growth/BernsteinExterior.lean)
proves the dyadic transfer step in the range $n\le4(2^k-1)$ for $k > 0$.
The full transfer hypothesis would imply the disproved disk limit, so
it fails somewhere in the complementary range.

### What the Julia equation leaves open

For each integer $k\ge 0$, [JuliaHarmonics](../lean/FiniteJulia/Germs/JuliaHarmonics.lean) constructs

```math
F_k(z)=P(z)\left(1+\tfrac12\sin(2\pi k A(z))\right).
```

All these functions are analytic on $|z| < R$, respect complex conjugation,
satisfy the Julia equation on $D$, and equal one at both zero and one.
The proof uses $A(e^z)=A(z)+1$. Their derivatives at one are
$P'(1)+k\pi A'(1)$, so the germs are pairwise distinct. The case $k=0$
is $P$. This explains why a proof of compactness followed solely by the
local equation would leave a choice of limit. These harmonics concern
the variable $A(z)$. Their occurrence in errors as a function of the
degree $n$ remains a separate question.

### Why the finite systems select Kneser

Use the interior chart $X$ and the exterior chart $Y$ from the welding
construction above. They satisfy $X(0)=0$ and $X(u)=Y(u)=L$ at
$u=e^{i\delta}$, and $Y$ has a simple pole at infinity.
[UpperTip](../lean/FiniteJulia/Selection/UpperTip.lean) proves that there is a single $B > 0$ such that
for every $n$ and $|w|\le 1$,

```math
|(w-u)(w-\bar u)|\,
\max\left( |p_n(X(w))|^2, |p_n(e^{X(w)})|^2 \right)\le B^2.
```

**Excluding peaks away from the tips.** Suppose the weighted maxima are
unbounded. Choose degrees $n_i$ whose maxima $B_i^2$ tend to infinity.
[EdgeBound](../lean/FiniteJulia/Tip/EdgeBound.lean) puts a normalized peak on the unit circle.
By the interval bound, the identity theorem and the Julia equation,
$p_{n_i}/B_i$ tends to zero on $X(\mathbb D)\cup\exp(X(\mathbb D))$
along the chosen ultrafilter ([EdgeVanishing](../lean/FiniteJulia/Tip/EdgeVanishing.lean)).
Consider the two quotients

```math
D_i(w)=\frac{r_{n_i}(X(w))}{B_i w^{n_i}},\qquad
H_i(w)=\frac{p_{n_i}(Y(w))}{B_i w^{n_i}}.
```

Write $d(w)=|(w-u)(w-\bar u)|$. [LiveCore](../lean/FiniteJulia/Tip/LiveCore.lean) and
[EdgeGerm](../lean/FiniteJulia/Tip/EdgeGerm.lean) give $d(w)|D_i(w)|^2\le C$ for $|w|\le1$
and $d(w)|H_i(w)|^2\le |w|^2$ for $|w|\ge1$. The first uses the order
of the zero at the origin and the second uses the degree bound at infinity.
At a regular contact one of $X,e^X$ agrees with $Y$ on the exterior side
and the other lies in an open chart image
([WeldingLiveContact](../lean/FiniteJulia/Selection/WeldingLiveContact.lean)). The limits of
$(D_i/X')^2$ and $(H_i/Y')^2$ therefore agree across the regular arcs.
[EdgeSewing](../lean/FiniteJulia/Tip/EdgeSewing.lean) removes the singularities
at both tips and proves constancy. The two arcs give opposite signs for
the unsquared quotients, forcing zero in [EdgePeak](../lean/FiniteJulia/Tip/EdgePeak.lean).

**Excluding peaks approaching a tip.** Put
$W(s)=(\bar u s-1)/(s-\bar u)$, so $W(0)=u$ and $W$ is its own inverse.
For a peak $w_i\to u$ use $t_i=|W(w_i)|$ and write $w=W(t_i e^v)$.
[TipMobius](../lean/FiniteJulia/Tip/TipMobius.lean) proves the exact finite identity

```math
W(s)^n\overline{W(\bar s)^n}=1\qquad (|s|<1).
```

Thus the degree factors cancel in the reflected product before taking
limits. For the individual factors, $d(W(s))=|s||W(s)-\bar u|^2$ and
$W(s)\to u\ne\bar u$. Substituting $s=t_i e^v$ into the weighted bounds
gives a common bound $C e^{-\Re v/2}$ for $\sqrt{t_i}D_i(W(s))$ and
$\sqrt{t_i}H_i(W(s))$ on their respective strips, locally for all
sufficiently large $i$ ([TipWeight](../lean/FiniteJulia/Tip/TipWeight.lean)). This bounds the
reflected product by $C^2 e^{-\Re v}$.

[TipForm](../lean/FiniteJulia/Tip/TipForm.lean) makes an exact analytic change of variable
in the local Koenigs coordinate. In the new logarithmic variable the
rescaled polynomial has period $2\pi i/\lambda$, where
$\lambda=1-L/(2\pi i)$. There are two cases along the chosen ultrafilter.

* If $n_i t_i$ stays bounded, [TipLayer](../lean/FiniteJulia/Tip/TipLayer.lean) obtains compactness
  through the exterior sector. [TipDisk](../lean/FiniteJulia/Tip/TipDisk.lean) uses the maximum
  principle on the rescaled polynomials to bound the limit as
  $\Re v\to-\infty$. [FlatProfile](../lean/FiniteJulia/Tip/FlatProfile.lean) gives a
  decaying profile whose reflected jump satisfies the hypotheses of
  [TipCoercivity](../lean/FiniteJulia/Tip/TipCoercivity.lean). Positivity in the Fourier integral
  forces this profile to vanish. This includes the scale $t_i\asymp 1/n_i$.
* If $n_i t_i\to\infty$, the chart powers decay strictly inside the
  interior strip. [TipWide](../lean/FiniteJulia/Tip/TipWide.lean) and [TipSeams](../lean/FiniteJulia/Tip/TipSeams.lean)
  use the resulting translation laws and [TwistedStrip](../lean/FiniteJulia/Tip/TwistedStrip.lean)
  to prove vanishing up to both seams.

Both cases contradict the normalized peak. Conjugation handles the other
tip. This proves the displayed bound independently of $M_n(R)$.

**Identifying the limit.** Along any ultrafilter of degrees tending to
infinity, the bound gives an analytic limit $f$ of the original polynomials
on $X(\mathbb D)\cup\exp(X(\mathbb D))$. It satisfies the Julia equation
on $X(\mathbb D)$, is real on the real axis there and has $f(0)=1$.
[CoreTip](../lean/FiniteJulia/Selection/CoreTip.lean) sharpens its growth to
$|f(X(w))|\le C|X(w)-L|$ near the upper tip.
[WeldingBranchProof](../lean/FiniteJulia/Selection/WeldingBranchProof.lean) tracks the logarithm of
$X-L$ through the two boundary identifications. This gives a consistent
projection $\Lambda$ to the Kneser cylinder in [WeldProjection](../lean/FiniteJulia/Selection/WeldProjection.lean).
For the continued trace $G(w)=f(X(w))$ set

```math
J(w)=\frac{G(w)\Lambda'(w)}{2\pi i\,\Lambda(w)X'(w)}.
```

On each regular upper arc, $\Lambda$ and $J$ repeat values attained in
the interior. At the tip $\Lambda\to0$ and $J$ is bounded. At the real
diameter $|\Lambda|\to1$ and $\Im J\to0$. [WeldMaximum](../lean/FiniteJulia/Selection/WeldMaximum.lean)
applies the maximum principle to $\Lambda e^{imJ}$ for every real $m$.
The resulting bound of one forces $\Im J=0$, so $J$ is constant.
Near zero this gives $fA'=A'(1)$ by normalization.

[WeldSelection](../lean/FiniteJulia/Selection/WeldSelection.lean) and [WeldConvergence](../lean/FiniteJulia/Selection/WeldConvergence.lean)
identify every subsequential limit with $P$ by the identity theorem.
Compactness gives convergence of the whole sequence. Cauchy's formula
gives convergence of the fixed Taylor coefficients. The earlier criterion
in [IntervalIdentity](../lean/FiniteJulia/Germs/IntervalIdentity.lean) follows from the same
compactness argument if convergence at reciprocal integers is assumed.
The proof above needs no such sample values.

## Verification

The shared Lean toolchain is pinned in [`lean-toolchain`](../lean-toolchain).
With Elan on the path, run these commands from the repository root.
On a fresh checkout, run `lake exe cache get` first to fetch the mathlib cache.

```sh
lake build
lake env lean lean/Audit.lean
lake env lean --run lean/Replay.lean
```

[`Audit.lean`](../lean/Audit.lean) prints the main theorem types and their axiom
dependencies. Check both outputs. A theorem parameter such as the growth
hypothesis appears in its type even when it uses only standard Lean axioms.

[Replay.lean](../lean/Replay.lean) sends the compiled declarations from the
default library through Lean's kernel again. It starts with the external
dependencies and checks one project module at a time in dependency order.
It counts duplicate declarations once and lists any unsafe or partial
definitions skipped by Lean's replay function. The replay and axiom
audit both use the pinned Lean toolchain.

The analytic proof constructs the coordinate in [Kneser](../lean/FiniteJulia/Kneser/Kneser.lean)
and proves uniqueness in [Uniqueness](../lean/FiniteJulia/Kneser/Uniqueness.lean). The separate,
optional [arithmetic library](../lean/Arithmetic/README.md) assumes Schanuel's
conjecture explicitly. The convergence proof does not use it.
