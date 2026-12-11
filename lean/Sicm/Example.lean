import Sicm.Analysis
import Sicm.CholScale

open Matrix Expr

variable {n : Type} [Fintype n] [DecidableEq n] [LinearOrder n]

/-- Values of the running example: a scalar or a matrix. -/
inductive Value (n : Type)
  | scalar (x : ℝ)
  | matrix (M : Matrix n n ℝ)

namespace Value

def scale : Value n → Value n → Value n
  | scalar s, matrix M => matrix (s • M)
  | other, _ => other

noncomputable def sqrt : Value n → Value n
  | scalar s => scalar (Real.sqrt s)
  | other => other

def mapMatrix (f : Matrix n n ℝ → Matrix n n ℝ) : Value n → Value n
  | matrix M => matrix (f M)
  | other => other

end Value

variable (chol : Matrix n n ℝ → Matrix n n ℝ)

/-- `chol(σ² R)`, with `σ²` the sample 0 and `R` the data 0. -/
def originalExpr : Expr (Value n) :=
  unary (Value.mapMatrix chol) (binary Value.scale (sample 0) (data 0))

/-- `chol(R)`, the subexpression that code motion computes before inference. -/
def hoistedExpr : Expr (Value n) :=
  unary (Value.mapMatrix chol) (data 0)

/-- `√σ² chol(R)`. -/
noncomputable def rewrittenExpr : Expr (Value n) :=
  binary Value.scale (unary Value.sqrt (sample 0)) (hoistedExpr chol)

/-- The running example, end to end: in every `program`, rewriting `chol(σ² R)` with
CholScale and then moving `chol(R)` out of the inference loop preserves the value of `program`.
The hypotheses are a correct `chol`, the premise `0 ≤ σ²`, and a Cholesky factor of `σ² R`.
The first conjunct says that `chol(R)`, which only the optimized program computes, is defined. -/
theorem cholScale_endToEnd (hchol : ∀ A L, IsChol L A → chol A = L)
    (R : Matrix n n ℝ) (s : ℝ)
    (hs : 0 ≤ s)
    (hsR : ∃ L, IsChol L (s • R))
    (fixedData samples otherSamples : ℕ → Value n)
    (hdata : fixedData 0 = .matrix R)
    (hsample : samples 0 = .scalar s)
    (program : Expr (Value n)) :
    (∃ M, IsChol M R) ∧
      eval fixedData samples
          (replace (hoistedExpr chol)
            (const (eval fixedData otherSamples (hoistedExpr chol)))
            (replace (originalExpr chol) (rewrittenExpr chol) program))
        = eval fixedData samples program := by
  obtain ⟨L, hL⟩ := hsR
  obtain ⟨M, hM, hLM⟩ := cholScale_of_chol s hs hL
  have hrule : eval fixedData samples (originalExpr chol)
      = eval fixedData samples (rewrittenExpr chol) := by
    simp [originalExpr, rewrittenExpr, hoistedExpr, eval, hdata, hsample, Value.scale,
      Value.sqrt, Value.mapMatrix, hchol _ _ hL, hchol _ _ hM, hLM]
  have hinv : sampleDependent (hoistedExpr chol) = false := rfl
  exact ⟨⟨M, hM⟩, rewriteThenHoist program _ _ _ fixedData otherSamples samples hrule hinv⟩
