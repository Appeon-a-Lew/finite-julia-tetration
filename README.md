# Kneser's Tetration from Finite Julia Systems

[![DOI 10.5281/zenodo.25332789](https://zenodo.org/badge/DOI/10.5281/zenodo.25332789.svg)](https://doi.org/10.5281/zenodo.25332789)

[Published preprint](https://zenodo.org/records/25332789) · [PDF](https://zenodo.org/records/25332789/files/finite-julia-tetration.pdf) · [Lean formalization](lean/FiniteJulia.lean) · [Proof guide](docs/proof-guide.md) · [LaTeX source](preprint/finite-julia-tetration.tex) · [Reproducibility](preprint/README.md)

**The finite Julia polynomials converge to the normalized Kneser field near
$[0,1]$.** Integrating their reciprocals, normalizing and inverting gives
approximations to Kneser's real base-$e$ tetration. The approximations converge
uniformly on every compact subset of $(-2,\infty)$.

For each $n\ge 1$, the polynomial $p_n$ is the unique solution of the finite
system studied by [William Paulsen (2016, pp. 86–87)](https://doi.org/10.11568/kjm.2016.24.1.81).

```math
\deg p_n\le n,\qquad p_n(0)=1,\qquad
e^{-z}p_n(e^z)-p_n(z)=O(z^n)\quad(z\to 0).
```

The domain matters. Let $L=a+bi$ be the fixed point of the exponential
function with $0 < b < \pi/2$.
The polynomials converge locally uniformly on a connected complex neighborhood
of $[0,1]$, and every fixed Taylor coefficient converges. On the full disk
$|z| < |L|$, no subsequence converges pointwise everywhere.

## Check the proofs

With [Elan](https://github.com/leanprover/elan) installed, run these commands
from the repository root. The project pins Lean 4.24.0 and the Mathlib revision.

```sh
lake exe cache get
sh preprint/check.sh
```

The script runs `lake build`, prints theorem types and axiom dependencies with
[Audit.lean](lean/Audit.lean), then [replays](lean/Replay.lean) the library's
declarations in the Lean kernel. Use `lake build` alone to compile the library,
including both preprint modules.

## Where to start

Import `FiniteJulia` for the full library. The declarations below are in the
`FiniteJulia` namespace.

| Result | Declaration | Source |
| --- | --- | --- |
| Existence, uniqueness and rational coefficients | `julia_existsUnique`, `JuliaSystem.rational` | [JuliaPolynomials](lean/FiniteJulia/Systems/JuliaPolynomials.lean) |
| Identification of the Abel coordinate | `RealAbelChart.eq_kneser` | [Uniqueness](lean/FiniteJulia/Kneser/Uniqueness.lean) |
| Geometry of the two charts | `Preprint.geometry` | [Geometry](lean/FiniteJulia/Preprint/Geometry.lean) |
| Convergence on the interval and a complex neighborhood | `julia_kneser_limits` | [Interval](lean/FiniteJulia/Interval.lean) |
| Reconstruction of real tetration | `Reconstruction.finite_julia_tetration` | [Tetration](lean/FiniteJulia/Preprint/Tetration.lean) |
| Divergence on the full disk | `finite_julia_angular_divergence` | [Divergence](lean/FiniteJulia/Divergence.lean) |

The [proof guide](docs/proof-guide.md#why-the-finite-systems-select-kneser)
explains how the finite equations select the limit. The
[preprint guide](preprint/README.md) covers typesetting and verification.

## Scope

The convergence proof uses exact arithmetic. The separate
[arithmetic library](lean/Arithmetic/README.md) assumes Schanuel's conjecture
for results about the exponents. The default build does not import that assumption.

The [certificate generator](scripts/generate-finite-weights.py) reproduces the
[exact checks through degree 48](lean/FiniteJulia/Coefficients/FiniteWeights.lean).
The [numerical benchmark](scripts/benchmark-finite-julia.py) experiments with
acceleration. The convergence theorem gives no finite-precision error bound for
that experiment.
