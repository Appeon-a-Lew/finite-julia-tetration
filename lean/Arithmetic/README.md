# Arithmetic of the convergence exponents

This optional Lean library assumes Schanuel's conjecture. It adds exactly one
arithmetic axiom, `FiniteJulia.AssumingSchanuel.schanuel_trdeg`, in
[`SchanuelInput.lean`](SchanuelInput.lean). Its type is the finite-tuple
transcendence-degree statement in the
[pinned source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean).
The library shares the main toolchain and mathlib. It does not download or
compile the external proof.

[`RankBridge.lean`](RankBridge.lean) converts this statement to the rank
inequality used in the main project. [`Assumed.lean`](Assumed.lean) then
derives algebraic independence over ℚ of each tuple
`(a, b, π, e)`, `(b, ρ, π, e)` and `(b, 1/2 − ρ, π, e)`.
It follows that each exponent is transcendental and irrational under the
assumption. The two exponents sum to 1/2.

Run the following from the repository root.

```sh
lake build Arithmetic
lake env lean lean/Arithmetic/Audit.lean
```

The audit shows the assumption alongside the standard Lean axioms. The
main project's [`Exponents.lean`](../FiniteJulia/Constants/Exponents.lean) keeps Schanuel as a
theorem parameter. The convergence results in [`Main.lean`](../FiniteJulia/Estimates/Main.lean)
have no dependency on Schanuel.
