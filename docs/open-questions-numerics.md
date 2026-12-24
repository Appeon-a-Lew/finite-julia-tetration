# Numerical Evidence & Reproducibility Guide (`OpenQuestions`)

This document accompanies the 12 formal Lean 4 modules in
[`lean/FiniteJulia/OpenQuestions/`](../lean/FiniteJulia/OpenQuestions/) and
records the exact numerical outputs produced by the self-contained verification
script [`scripts/verify-open-questions.py`](../scripts/verify-open-questions.py).

## How to Reproduce

The verification script declares its own Python runtime and dependencies
(`python-flint==0.9.0`, `numpy`) via PEP 723 inline metadata and requires no
manual environment setup:

```bash
uv run scripts/verify-open-questions.py          # Full verification (~31 s on 1 CPU)
uv run scripts/verify-open-questions.py --quick  # Faster smoke check (~10 s)
```

All high-precision arithmetic (fixed point $L$, Koenigs linearizer $\phi$,
Kneser Abel reference $A$, finite Julia linear solves $p_n$, circle maxima
$M_n(r)$, and Kneser circle evaluations $P(r e^{i\theta})$) is computed in
arbitrary-precision ball arithmetic via `python-flint`; the Appendix 9 canonical
strip map $F(z)$ and welding charts $(X, Y)$ are solved in double precision to
$\le 5 \times 10^{-14}$ boundary/seam residual. The script asserts all accuracy,
scaling, and sign-change checks and exits with status `0`.

## Map from Numerical Sections to Lean 4 Modules

| Script Section | Phenomenon Verified | Corresponding Lean 4 Modules & Theorems |
| :--- | :--- | :--- |
| **Section 1** | Fixed-point constants $L, R, \beta, \omega, \lambda, \mu_1, \nu_z$, Lean rates, and Kneser reference | [`CauchyAbelRate.lean`](../lean/FiniteJulia/OpenQuestions/CauchyAbelRate.lean), [`SharpRate.lean`](../lean/FiniteJulia/OpenQuestions/SharpRate.lean) (`sharpCauchyAbelRate`), [`BetaRate.lean`](../lean/FiniteJulia/OpenQuestions/BetaRate.lean) (`betaCauchyAbelRate`), [`DefectBound.lean`](../lean/FiniteJulia/OpenQuestions/DefectBound.lean) |
| **Section 2** | Kneser–Koenigs ratio $P/P_{\mathrm{Koenigs}} = 1 + \sum \rho_k w^k$, $m_0 = 1$ ($\rho_1 \neq 0$), and $p_n'(L) \to A'(1)L$ | [`DefectBound.lean`](../lean/FiniteJulia/OpenQuestions/DefectBound.lean) (`koenigsCoeff`, `kneserPsi`, `kneserPsi_not_eventuallyEq_one`, `firstDefectOrder`), [`ZoomLimit.lean`](../lean/FiniteJulia/OpenQuestions/ZoomLimit.lean) (`zoomLimit`, `zoomDefectSeq_tendsto`) |
| **Section 3** | Shifted $(k+1)$ harmonic oscillation law, $k_0 = 1$ ($C_1 \neq 0$), $O(n^{-2(\beta-1)})$ rate, $p_n(L) \propto n^{-\Re \nu_z}$, and consecutive-degree sign flips with spacing $\pi/\omega$ | [`CauchyAbelRate.lean`](../lean/FiniteJulia/OpenQuestions/CauchyAbelRate.lean) (`harmonicError`), [`DefectBound.lean`](../lean/FiniteJulia/OpenQuestions/DefectBound.lean) (`julia_polynomial_rate_two_beta`), [`HarmonicOscillation.lean`](../lean/FiniteJulia/OpenQuestions/HarmonicOscillation.lean) (`harmonicError_cpow_asymptotic_limit`, `harmonicError_conj_cpow_asymptotic_limit`, `exists_nonzero_harmonic_limit`, `harmonicError_infinitely_many_sign_changes`, `finite_julia_harmonic_oscillation`) |
| **Section 4** | Canonical strip map $F$, welding charts $(X, Y)$, exact `exteriorRadius s r` (including `exteriorRadius s R ≈ 1.000000016722`), $M_n(r)^{1/n}$, and $\|a_n\|^{1/n} \to 1/c_\infty$ | [`ExteriorVanishing.lean`](../lean/FiniteJulia/OpenQuestions/ExteriorVanishing.lean) (`exteriorRadius`, `one_lt_exteriorRadius_of_crit_le`), [`ExactGrowthRate.lean`](../lean/FiniteJulia/OpenQuestions/ExactGrowthRate.lean) (`juliaRoot_tendsto_exteriorRadius`, `critical_juliaRoot_tendsto`), [`RotatedTipCoercivity.lean`](../lean/FiniteJulia/OpenQuestions/RotatedTipCoercivity.lean), [`HalfPlanePoisson.lean`](../lean/FiniteJulia/OpenQuestions/HalfPlanePoisson.lean) |
| **Section 5** | Exact `scalar_rh_formula` check (interior & exterior) and Miracle 2 ($G_L$-cancellation) $n^{-(\frac{3}{2}+\beta-1)}$ decay | [`ScalarRH.lean`](../lean/FiniteJulia/OpenQuestions/ScalarRH.lean) (`scalar_rh_formula`, `juliaLimitField_rh_collapsed`, `koenigs_rh_exponential_decay`), [`DefectBound.lean`](../lean/FiniteJulia/OpenQuestions/DefectBound.lean) (`defectNorm_bound`, `residual_sharp_decay_bound`, `exterior_sharp_decay_bound`) |
| **Section 6** | Positive angular measure of $\{\|P(r e^{i\theta})\| > 1\}$ for $r \le 1$ and decay $M_n(r)/\mathrm{exteriorRadius}(s,r)^n \to 0$ for $r \ge R$ | [`AngularEndpoint.lean`](../lean/FiniteJulia/OpenQuestions/AngularEndpoint.lean) (`angularMeasure_one_lt_norm_P_pos`, `angular_endpoint_pos_small_radius`), [`ExteriorVanishing.lean`](../lean/FiniteJulia/OpenQuestions/ExteriorVanishing.lean) (`circleMax_div_exteriorRadius_pow_tendsto_zero`), [`ExactGrowthRate.lean`](../lean/FiniteJulia/OpenQuestions/ExactGrowthRate.lean) (`angular_endpoint_empty_of_crit_le`, `exact_growth_rate_and_angular_endpoint`) |

---

## Section 1 — Exact Constants, Lean Exponents, and Kneser Reference

Computed at 450-bit working precision (`|exp(L) - L| = 3.05e-135`), with the
Kneser reference cross-checked across two independent collocation grids
(discrepancy `< 1.5e-51`):

| Quantity | Definition / Lean Name | Value (25+ digits) |
| :--- | :--- | :--- |
| $a = \Re L$ | `(upperFixedPoint).re` | `0.3181315052047641353126542516` |
| $b = \Im L$ | `(upperFixedPoint).im` | `1.337235701430689408901162143` |
| $R = \|L\| = e^a$ | `R` | `1.374557010743707486530093057` |
| $\beta$ | `beta upperFixedPoint` $= 2\pi b / R^2$ | `4.446950720067007827112280020` |
| $\beta - 1$ | `beta upperFixedPoint - 1` | `3.446950720067007827112280020` |
| $\omega$ | `rotationFrequency upperFixedPoint` $= 4\pi a / R^2$ | `2.115879982313878367526821891` |
| $\omega / 2$ | `rotationFrequency upperFixedPoint / 2` | `1.057939991156939183763410945` |
| $\pi / \omega$ | Sign-change half-period in $\log n$ | `1.484768833700207680676530407` |
| $\lambda$ | `tipLambda` $= 1 - L / (2\pi i)$ | `0.7871723280383478848905198453 + 0.05063220160660324077358196737 i` |
| $\mu_1$ | $(\beta - 1) + i\omega/2$ | `3.446950720067007827112280020 + 1.057939991156939183763410945 i` |
| $\nu_z$ | $\lambda + \mu_1$ (tip exponent) | `4.234123048105355712002799865 + 1.108572192763542424536992913 i` |
| $2(\beta - 1)$ | `DefectBound` two-beta rate ($m_0 = 1, k_0 = 1$) | `6.893901440134015654224560040` |
| $\frac{3}{2} + \beta - 1$ | Miracle 2 ($G_L$-cancellation) RH rate | `4.946950720067007827112280020` |
| $\beta - 1 - \Re\lambda$ | `SharpRate.sharpCauchyAbelRate` | `2.659778392028659942221760175` |
| $\beta - 1 - \frac{1}{2}$ | `BetaRate.betaCauchyAbelRate` | `2.946950720067007827112280020` |
| $\rho$ | `Main.lean` compact-estimate exponent | `1.979737725830204446284958162` |
| $A'(1)$ | `deriv kneser 1` | `0.9159460564995333939496726389` |
| $P(1/2)$ | `P (1/2)` | `0.8763665898596705325006037889` |
| $P'(1)$ | `deriv P 1` | `0.4555255805671999824626144229` |
| $A'(1) L$ | `DefectBound.koenigsCoeff` | `0.2913912976405644926671 + 1.224835767335827409890 i` |

---

## Section 2 — Kneser–Koenigs Expansion & Empirical Certification of $m_0 = 1$

Lean proves `1 ≤ firstDefectOrder s` via `kneserPsi_not_eventuallyEq_one` in
[`DefectBound.lean`](../lean/FiniteJulia/OpenQuestions/DefectBound.lean).
Expanding $P(z)/P_{\mathrm{Koenigs}}(z) = 1 + \sum_{k \ge 1} \rho_k w(z)^k$
in the canonical Kneser cylinder variable $w(z) = e^{2\pi i A(z)}$ yields:

| $k$ | $\rho_k$ | $\|\rho_k\|$ | $\arg(\rho_k)$ (rad) |
| ---: | :--- | ---: | ---: |
| 1 | `+0.569035282189 + 0.024200182920 i` | `0.569549647730` | `+0.04250283` |
| 2 | `+0.476972281415 + 0.026400898974 i` | `0.477702380886` | `+0.05529459` |
| 3 | `+0.430095918231 + 0.027285632421 i` | `0.430960560394` | `+0.06335590` |

Independent pointwise cross-check at $z = 0.45 + 0.38i$ ($\|w(z)\| = 7.6754 \times 10^{-2}$):
direct $P(z)/P_{\mathrm{Koenigs}}(z)$ minus the 3-term series is
`1.302e-05` (matching $O(\|w\|^4) \sim 3.47 \times 10^{-5}$). Thus
$\|\rho_1\| \approx 0.56955 \neq 0$, certifying $m_0 = 1$ empirically.

Convergence of $p_n'(L) \to \mathrm{koenigsCoeff} = A'(1) L$ (`|A'(1) L| = 1.2590200734`):

| $n$ | $\Re p_n'(L)$ | $\Im p_n'(L)$ | $\|p_n'(L) - A'(1)L\|$ | $\|p_n'(L)/(A'(1)L) - 1\|$ |
| ---: | ---: | ---: | ---: | ---: |
| 40 | `+0.2913862288` | `+1.2248381920` | `5.618872e-06` | `4.462893e-06` |
| 80 | `+0.2913911540` | `+1.2248362520` | `5.055494e-07` | `4.015419e-07` |
| 120 | `+0.2913913123` | `+1.2248358889` | `1.224435e-07` | `9.725304e-08` |
| 160 | `+0.2913913166` | `+1.2248358072` | `4.415281e-08` | `3.506918e-08` |
| 200 | `+0.2913913108` | `+1.2248357832` | `2.061353e-08` | `1.637268e-08` |
| 240 | `+0.2913913061` | `+1.2248357744` | `1.100947e-08` | `8.744472e-09` |

---

## Section 3 — Exact Shifted $(k+1)$ Harmonic Oscillation Law, $k_0 = 1$, and Sign Changes

### Sign Convention

Following [`CauchyAbelRate.lean`](../lean/FiniteJulia/OpenQuestions/CauchyAbelRate.lean) (`def harmonicError`):

$$h_k(n) := \mathrm{harmonicError}(k, n) = \int_0^1 \left(\frac{p_n(x)}{P(x)} - 1\right) A'(x)\,e^{+2\pi i k A(x)}\,dx = \int_{-1}^0 \left(\frac{p_n(T(t))}{P(T(t))} - 1\right) e^{+2\pi i k t}\,dt.$$

With $m_0 = 1$ and $\mu_1 = (\beta - 1) + i\omega/2$,
`HarmonicOscillation.harmonicError_cpow_asymptotic_limit` and
`HarmonicOscillation.harmonicError_conj_cpow_asymptotic_limit` state:

$$n^{(k+1)\mu_1}\,h_k(n) \to C_k, \qquad\text{and equivalently}\qquad n^{(k+1)\overline{\mu_1}}\,\overline{h_k(n)} \to \overline{C_k}$$

for the conjugate standard Fourier mode $c_k(n) = \overline{h_k(n)}$.

### Table 3A — Harmonic Moduli, Rescaled Limits, Multiplicative Ratios, Uniform Error, and $p_n(L)$

| $n$ | $\|h_1(n)\|$ | $\|h_2(n)\|$ | $\|h_3(n)\|$ | $\|n^{2\mu_1} h_1\|$ | $\arg(n^{2\mu_1} h_1)$ | $\|n^{3\mu_1} h_2\|$ | $\|h_1\|^3/\|h_2\|^2$ | $\|h_1 h_3/h_2^2\|$ | $\sup_{[0,1]} \|p_n - P\|$ | $\|p_n(L)\| n^{\Re \nu_z}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 20 | `1.0047e-10` | `2.5973e-14` | `5.8695e-17` | `0.093586` | `+0.499413` | `0.738392` | `0.001503` | `8.741417` | `3.3656e-10` | `1.700094` |
| 40 | `8.4887e-13` | `2.1281e-17` | `5.0536e-21` | `0.094034` | `+0.500854` | `0.784600` | `0.001351` | `9.472796` | `2.2892e-12` | `1.698282` |
| 60 | `5.4281e-14` | `3.4570e-19` | `2.1116e-23` | `0.098412` | `+0.445102` | `0.843913` | `0.001338` | `9.590921` | `1.3207e-13` | `1.745208` |
| 80 | `7.0508e-15` | `1.6249e-20` | `3.6140e-25` | `0.092886` | `+0.364482` | `0.776945` | `0.001328` | `9.651299` | `2.3222e-14` | `1.681361` |
| 120 | `4.1797e-16` | `2.3527e-22` | `1.2840e-27` | `0.090119` | `+0.427853` | `0.744868` | `0.001319` | `9.695547` | `1.4370e-15` | `1.653094` |
| 160 | `5.4638e-17` | `1.1127e-23` | `2.1998e-29` | `0.085602` | `+0.401140` | `0.690003` | `0.001317` | `9.708239` | `1.5557e-16` | `1.601470` |
| 200 | `1.1951e-17` | `1.1390e-24` | `1.0546e-30` | `0.087192` | `+0.380112` | `0.709769` | `0.001316` | `9.716055` | `2.4941e-17` | `1.618521` |
| 240 | `3.4168e-18` | `1.7415e-25` | `8.6273e-32` | `0.087610` | `+0.402537` | `0.715046` | `0.001315` | `9.719549` | `7.3807e-18` | `1.624197` |

At $n = 240$:
- $C_1 \approx n^{2\mu_1} h_1(n) = +0.080608 + 0.034322i$ ($\|C_1\| \approx 0.087610 \neq 0 \implies k_0 = 1$), conjugate $\overline{C_1} \approx +0.080608 - 0.034322i$;
- $C_2 \approx n^{3\mu_1} h_2(n) = -0.643677 - 0.311400i$ ($\|C_2\| \approx 0.715046 \neq 0$);
- Both multiplicative ratios $\|h_1\|^3/\|h_2\|^2 \to 0.001315$ and $\|h_1 h_3/h_2^2\| \to 9.720$ are $O(1)$, directly confirming the shifted exponent $(k+1)(\beta-1)$ (not $k(\beta-1)$), the sharp $O(n^{-2(\beta-1)}) = O(n^{-6.8939})$ uniform error rate on $[0, 1]$ (`DefectBound.julia_polynomial_rate_two_beta`), and $\|p_n(L)\| \propto n^{-\Re \nu_z} = n^{-4.2341}$.

### Table 3B — Consecutive-Degree Sign Changes across $n = 10 \dots 160$

By `HarmonicOscillation.harmonicError_infinitely_many_sign_changes`, both
$\Re h_1(n)$ and $\Im h_1(n)$ oscillate as $\cos(\omega \log n + \phi)$,
predicting macro zero crossings spaced by half-period
$\Delta(\log n) = \pi/\omega \approx 1.48477$ (degree ratio $e^{\pi/\omega} \approx 4.4139$).
Because a small subleading $O(1/n)$ alternating ripple sits on top of the
leading cosine, each macro crossing can briefly trigger a local triple flip
across 3 consecutive degrees:

| Observable | Raw Flips ($10 \le n \le 160$) | Macro Crossing #1 ($n^*$) | Macro Crossing #2 ($n^*$) | Observed $\Delta(\log n_{\text{macro}})$ | Theory $\pi / \omega$ |
| :--- | ---: | :--- | :--- | ---: | ---: |
| $\Re(\mathrm{harmonicError}(1, n))$ | 4 | `11.85` (`11 -> 12`) | `50.52` (`49..52`, triple) | `1.44965` | `1.48477` |
| $\Im(\mathrm{harmonicError}(1, n))$ | 6 | `24.55` (`23..26`, triple) | `104.50` (`103..106`, triple) | `1.44867` | `1.48477` |
| $p_n(1/2) - P(1/2)$ | 4 | `11.84` (`11 -> 12`) | `50.51` (`49..52`, triple) | `1.45075` | `1.48477` |

---

## Section 4 — Canonical Welding Charts $(X, Y)$ and Exact `exteriorRadius s r`

Solving the canonical strip map $F(z)$ (500 independent test points) yields:
- $\max_{[0,h]} |\Re F(iy)| = 4.419 \times 10^{-14}$
- $\max_{[-26,0]} |F(x + ih) - F(T(x)) - 2\pi i| = 3.233 \times 10^{-14}$
- $|F(0)| = 2.835 \times 10^{-15}$

Canonical welding constants and chart endpoints:
- $\delta = 1.666390258471\text{ rad}$ ($95.47712883^\circ$)
- $c_\infty = 1.732657052955$, $1/c_\infty = 0.577148258101$
- $X(-1) = -1.416818967018$ ($|Y(-1) - X(-1)| = 0$)
- $X(1) = +0.891644530984$, $Y(1) = +2.439137592140$ ($|Y(1) - e^{X(1)}| = 0$)

### Table 4A — Exact `exteriorRadius s r`

Linked to `ExteriorVanishing.exteriorRadius`, `ExteriorVanishing.one_lt_exteriorRadius_of_crit_le`,
and `ExactGrowthRate.juliaRoot_tendsto_exteriorRadius`:

| $r$ | Value | `exteriorRadius s r` | Excess $G(r) - 1$ | Maximizing $\arg(Y(w))$ |
| :--- | ---: | ---: | ---: | ---: |
| `1.0` | `1.000000` | `1.000000000000` | `0.000000e+00` | none ($\|Y\| > 1$) |
| **`R`** | **`1.374557`** | **`1.000000016722`** | **`1.672188e-08`** | **`+76.62 deg`** |
| `1.5` | `1.500000` | `1.052223079852` | `5.222308e-02` | `+110.04 deg` |
| `2.0` | `2.000000` | `1.361954209650` | `3.619542e-01` | `+174.00 deg` |
| `3.0` | `3.000000` | `1.964459319927` | `9.644593e-01` | `+176.97 deg` |

### Table 4B — $M_n(r)^{1/n}$ vs `exteriorRadius s r` and $|a_n|^{1/n}$ vs $1/c_\infty$

| $n$ | $M_n(1.0)^{1/n}$ | $M_n(R)^{1/n}$ | $M_n(1.5)^{1/n}$ | $M_n(2.0)^{1/n}$ | $M_n(3.0)^{1/n}$ | $\|a_n\|^{1/n}$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 40 | `1.0221079` | `1.0323015` | `1.0357603` | `1.0496631` | `1.3500564` | `0.394457044` |
| 80 | `1.0109935` | `1.0160224` | `1.0177231` | `1.0635052` | `1.5338655` | `0.456252367` |
| 120 | `1.0073157` | `1.0106533` | `1.0117808` | `1.1459803` | `1.6514488` | `0.481976527` |
| 160 | `1.0054817` | `1.0079794` | `1.0088226` | `1.1862792` | `1.7120318` | `0.503085426` |
| 200 | `1.0043830` | `1.0063784` | `1.0070519` | `1.2041951` | `1.7418206` | `0.513648515` |
| 240 | `1.0036512` | `1.0053125` | `1.0058731` | `1.2298769` | `1.7720493` | `0.512063691` |
| **limit** | **`1.0000000`** | **`1.000000016722`** | **`1.0522231`** | **`1.3619542`** | **`1.9644593`** | **`0.577148258`** |

---

## Section 5 — Direct Verification of `scalar_rh_formula` & Miracle 2 ($G_L$-Cancellation)

### Table 5A — Direct Quadrature Check of `ScalarRH.scalar_rh_formula` at $n = 12$

Evaluating the exact Cauchy integral along $\Gamma_-$ and $\Gamma_+$ with
64-node Gauss–Legendre quadrature and cubic endpoint clustering at $e^{\pm i\delta}$:

| Test Point $w$ | $\|\text{LHS}\|$ | $\|\text{RHS}\|$ | Relative Error |
| :--- | ---: | ---: | ---: |
| Interior $w = 0.3 + 0.2i$ | `6.276431e-05` | `6.276428e-05` | `6.907e-07` |
| Interior $w = -0.4 + 0.1i$ | `6.473435e-05` | `6.473436e-05` | `8.119e-08` |
| Exterior $w = 2.0 + 0.5i$ | `2.459259e-04` | `2.459259e-04` | `1.228e-11` |
| Exterior $w = -1.8 + 0.4i$ | `2.853924e-03` | `2.853924e-03` | `6.804e-12` |

### Table 5B — Miracle 2 ($G_L$-Cancellation): $n^{-(\frac{3}{2} + \beta - 1)} = n^{-4.946951}$ Scaling

Because the Koenigs leading term $G_L$ cancels inside `ScalarRH.koenigs_rh_exponential_decay`
and `DefectBound.defectNorm_bound`, the naive $n^{-3/2}$ square-root endpoint
rate is sharpened by an extra $n^{-(\beta - 1)}$ factor. Demodulating the
$e^{\pm i n \delta}$ carrier wave over 9-degree consecutive blocks centered at
$n_{\text{mid}} \in \{60, 80, 120, 160, 200\}$ gives:

| Sequence | $n_{\text{mid}} = 60$ | $80$ | $120$ | $160$ | $200$ | Log–Log Slope ($n_{\text{mid}} \ge 80$) | Theory $\frac{3}{2} + \beta - 1$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $\|A(n)\|\,n^{4.9470}$ for $a_n c_\infty^n$ | `13.0574` | `12.8607` | `11.9729` | `11.7644` | `11.8344` | `5.0410` | `4.9470` |
| $\|A(n)\|\,n^{4.9470}$ for $r_n(X(0.5))/0.5^n$ | `6.3709` | `5.9409` | `6.0064` | `5.8266` | `5.7808` | `4.9811` | `4.9470` |
| $\|A(n)\|\,n^{4.9470}$ for $p_n(Y(2.0))/2^n$ | `12.7111` | `12.1052` | `11.6642` | `11.2777` | `11.3521` | `5.0242` | `4.9470` |

By contrast, multiplying by the naive $n^{3/2}$ decays by nearly two orders of
magnitude across the same range (e.g. `9.70e-06` $\to$ `1.39e-07` for $a_n c_\infty^n$).

---

## Section 6 — Direct Verification of the `AngularRate` Endpoint Dichotomy

### Table 6A — Small-Radius Regime (`AngularEndpoint.angular_endpoint_pos_small_radius`)

On $|z| = r$ for $r \in \{0.25, 0.5, 0.8, 1.0\}$, evaluating $P(z)$ via
`B_poly` near the real axis and the Koenigs–Kneser nome series on the upper arc
(overlap cross-check discrepancy `< 3e-35`) confirms strictly positive angular
measure of $\{\theta \in (0, 2\pi] : |P(r e^{i\theta})| > 1\}$:

| $r$ | Normalized Measure $\frac{1}{2\pi}\mu\{\|P\| > 1\}$ | Radian Measure on $(0, 2\pi]$ | $\max_{\|z\|=r} \|P(z)\|$ | Upper-Half Arc $\{\|P\| > 1\}$ (deg) | Overlap Discrepancy |
| ---: | ---: | ---: | ---: | ---: | ---: |
| `0.25` | `0.434275` | `2.728628` | `1.17969076` | `[101.83, 180.00]` | `3.80e-45` |
| `0.50` | `0.398651` | `2.504796` | `1.45771581` | `[108.24, 180.00]` | `1.19e-44` |
| `0.80` | `0.386180` | `2.426443` | `1.95074008` | `[110.49, 180.00]` | `1.37e-39` |
| `1.00` | `0.389541` | `2.447556` | `2.39811390` | `[109.88, 180.00]` | `2.55e-35` |

### Table 6B — Supercritical & Critical Regime (`ExactGrowthRate.angular_endpoint_empty_of_crit_le`)

Linked to `ExteriorVanishing.circleMax_div_exteriorRadius_pow_tendsto_zero`, the
ratio $M_n(r) / \mathrm{exteriorRadius}(s, r)^n$ decays rapidly to $0$ for
$r \in \{1.5, 2.0, 3.0\}$ (and decreases gently already at $r = R$, where
$G(R) - 1 \approx 1.6722 \times 10^{-8}$ explains why exponential growth at the
critical circle only dominates for $n \gg 6 \times 10^7$):

| $n$ | $M_n(R) / G(R)^n$ | $M_n(1.5) / G(1.5)^n$ | $M_n(2.0) / G(2.0)^n$ | $M_n(3.0) / G(3.0)^n$ |
| ---: | ---: | ---: | ---: | ---: |
| 40 | `3.566665e+00` | `5.321783e-01` | `2.988798e-05` | `3.050385e-07` |
| 80 | `3.566663e+00` | `6.946154e-02` | `2.547819e-09` | `2.532444e-09` |
| 120 | `3.566661e+00` | `9.066330e-03` | `1.004050e-09` | `9.008417e-10` |
| 160 | `3.566658e+00` | `1.183364e-03` | `2.534570e-10` | `2.773346e-10` |
| 200 | `3.566656e+00` | `1.544563e-04` | `2.027089e-11` | `3.565152e-11` |
| 240 | `3.566654e+00` | `2.016013e-05` | `2.332333e-11` | `1.802458e-11` |
