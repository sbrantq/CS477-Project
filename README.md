# Mechanizing the Soundness of Sample-Invariant Code Motion in Lean

CS 477 course project. Sample-invariant code motion (SICM) is a representative
compiler optimization on the probabilistic IR that the Impulse paper proposes. SICM classifies each
value of a model as sample-dependent or sample-invariant, regroups operations with
algebraic rewrite rules, and moves the sample-invariant work out of the inference loop.

This repository contains a Lean 4 proof that the analysis is sound, that rewriting and
code motion preserve the value of a program, and that several representative rewrite rules hold in
exact real and complex arithmetic for matrices of every size.

The proof is about a mathematical model of SICM, in which a program is a pure expression
tree with total operations.

## Layout

| Path | Content |
|------|---------|
| `lean/Sicm/` | Lean source code (Lean 4.36.0 with Mathlib) |

## Checking the Lean proofs

Install [elan](https://github.com/leanprover/elan), then run

```
cd lean
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib, and `lake build` checks the
theorems. No theorem uses `sorry`, and `#print axioms` reports only the three standard
axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`).

## Theorem index

A rule theorem assumes the premise of the paper and that the original program has a value,
and concludes that the rewritten program has a value and that the two values are equal.

| Part of SICM | Theorem | File |
|--------------|---------|------|
| Sample-dependence analysis is sound | `Expr.analysisSound` | `Sicm/Analysis.lean` |
| Rewriting preserves the value of a program | `Expr.rewriteSound` | `Sicm/Analysis.lean` |
| Code motion preserves the value of a program | `Expr.hoistSound` | `Sicm/Analysis.lean` |
| One rewrite followed by code motion | `Expr.rewriteThenHoist` | `Sicm/Analysis.lean` |
| Incremental update of the analysis | `Expr.sampleDependent_replace` | `Sicm/Analysis.lean` |
| CholScale | `cholScale_of_chol` | `Sicm/CholScale.lean` |
| CholScale, algebraic core | `cholScale`, `cholScale_isChol` | `Sicm/CholScale.lean` |
| A Cholesky factor exists only for a positive definite matrix and is unique | `IsChol.posDef`, `IsChol.unique`, `exists_chol` | `Sicm/CholScale.lean` |
| CholScale needs the sign premise | `cholScale_negative` | `Sicm/CholScale.lean` |
| LogMultiply | `logMultiply`, `logMultiply_diag` | `Sicm/Rules.lean` |
| TriSolveScale | `triSolveScale` | `Sicm/Rules.lean` |
| DotScale, DotShift | `dotScale`, `dotShift` | `Sicm/Rules.lean` |
| DotAbsorbFFT | `dotAbsorbFFT` | `Sicm/Rules.lean` |
| DotAbsorbScatter with last-write semantics | `dotAbsorbScatter` | `Sicm/Scatter.lean` |
| DotAbsorbScatter with distinct indices | `dotAbsorbScatter_unique` | `Sicm/Scatter.lean` |
| DotAbsorbFFT then DotAbsorbScatter, over the complex numbers | `dotAbsorbFFT_scatter` | `Sicm/Scatter.lean` |
| The unmasked form is false for a repeated index | `dotAbsorbScatter_duplicate` | `Sicm/Scatter.lean` |
| EigenLift for the solve | `eigenLift_of_chol`, `eigenLift` | `Sicm/EigenLift.lean` |
| EigenLift for the log-determinant | `eigenLift_logdet`, `eigenLift_det` | `Sicm/EigenLift.lean` |
| EigenLift for `sA + tB` | `eigenLift_general_of_chol`, `eigenLift_general` | `Sicm/EigenLift.lean` |
| EigenLift preserves definedness | `eigenLift_pos`, `eigenLift_general_pos` | `Sicm/EigenLift.lean` |
| GaussianSufficientStats | `gaussianSufficientStats` | `Sicm/GaussianSufficientStats.lean` |
| Orthonormal columns need `K ≤ N` | `card_le_of_orthonormal_cols` | `Sicm/GaussianSufficientStats.lean` |
| The running example: rule, rewrite, and code motion in one theorem | `cholScale_endToEnd` | `Sicm/Example.lean` |
