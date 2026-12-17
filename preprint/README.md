# Kneser's Tetration from Finite Julia Systems

[LaTeX source](finite-julia-tetration.tex) · 17 December 2026

## Reading the results

Theorem 1 proves convergence of Paulsen's finite Julia polynomials on a connected complex neighborhood of the closed real interval $[0,1]$. Theorem 2 proves convergence of the resulting real tetration uniformly on compact subsets of $(-2,\infty)$. The reconstruction uses the normalized integral of the reciprocal, its inverse on $[0,1]$ and the exponential recurrence. Theorem 12 explains why convergence fails on the entire fixed-point disk.

The paper addresses the original systems in exact arithmetic. The statements give no degree cutoff or numerical acceleration guarantee. The exposition reorganizes parts of the argument. Appendix B lists the differences and the corresponding Lean declarations.

## Typesetting

In the source archive both vector plates are included. In a Git checkout generate them first with Python 3 and ReportLab. The figures use no input data. The tested ReportLab version was 5.1.3.

```sh
python3 preprint/figures.py
```

Use a current TeX Live installation with the New TX text and math fonts, Latin Modern, babel with English, mathtools, microtype, booktabs, enumitem, fancyhdr, titlesec and hyperref. From the source root on a POSIX system run

```sh
mkdir -p .lake/tmp/pdfs
out="$PWD/.lake/tmp/pdfs"
cd preprint
for pass in 1 2 3
do
    SOURCE_DATE_EPOCH=1797465600 FORCE_SOURCE_DATE=1 \
      pdflatex -no-shell-escape -file-line-error -halt-on-error \
      -interaction=nonstopmode -output-directory="$out" finite-julia-tetration.tex
done
```

The result is `.lake/tmp/pdfs/finite-julia-tetration.pdf` relative to the source root. Typesetting requires neither Lean nor a separate bibliography tool.

## Checking the mathematics

Start at the source root with Elan installed. The `lean-toolchain` file pins Lean 4.24.0. The project uses Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` and has a pinned Lake manifest. Fetching the dependencies and Mathlib cache on a new installation needs network access.

```sh
lake exe cache get
sh preprint/check.sh
```

The script builds the `FiniteJulia` library, which includes both preprint
modules. [Audit.lean](../lean/Audit.lean) prints theorem types and axiom
lists. [Replay.lean](../lean/Replay.lean) starts with the external imports and
resubmits the library's declarations to Lean's kernel.

For a focused check after `lake build`, run

```sh
lake env lean lean/FiniteJulia/Preprint/Geometry.lean
lake env lean lean/FiniteJulia/Preprint/Tetration.lean
```

The source archive includes the complete default library, the audit and replay
tools and the typesetting sources. It omits the optional arithmetic library,
benchmark code, build products and dependency caches. No proof of Schanuel's
conjecture is required.

### Verification record

The combined run for the preprint checked 5,237 declarations, including 4,407 theorems, across 362 modules. The replay counted 18 repeated entries once, skipped four generated unsafe runtime definitions and reported no project axioms. The inspected theorem axiom lists contained only `propext`, `Classical.choice` and `Quot.sound`. Read each theorem's type alongside its axiom list. Hypotheses are explicit arguments and will not appear as project axioms.

| Mathematical point | Lean source and declaration in namespace `FiniteJulia` |
| --- | --- |
| Normalized Julia polynomials and rationality | [JuliaPolynomials.lean](../lean/FiniteJulia/Systems/JuliaPolynomials.lean) · `julia_existsUnique`, `JuliaSystem.rational` |
| Identification of the normalized Abel coordinate | [Uniqueness.lean](../lean/FiniteJulia/Kneser/Uniqueness.lean) · `RealAbelChart.eq_kneser`, `InitialAbel.eq_kneser` |
| Chart existence and coverage | [Geometry.lean](../lean/FiniteJulia/Preprint/Geometry.lean) · `Preprint.geometry` |
| Two weighted traces | [UpperTip.lean](../lean/FiniteJulia/Selection/UpperTip.lean) · `LiftedCharts.uniform_edge_bound` |
| Field convergence and Taylor coefficients | [Interval.lean](../lean/FiniteJulia/Interval.lean) · `julia_kneser_limits`, `finite_julia_neighborhood_convergence` |
| Real inverse and recurrence | [Tetration.lean](../lean/FiniteJulia/Preprint/Tetration.lean) · `Reconstruction.identifies_Kneser`, `Reconstruction.finite_recurrence` |
| Convergence for real heights | [Tetration.lean](../lean/FiniteJulia/Preprint/Tetration.lean) · `Reconstruction.finite_julia_tetration` |
| Obstruction on the full disk | [Divergence.lean](../lean/FiniteJulia/Divergence.lean) · `finite_julia_angular_divergence` |

The PDF's disclosure describes AI assistance with the arguments, Lean code and drafting. The verification record concerns the formal statements. It does not constitute external peer review.
