import Mathlib

open Matrix

variable {m n K : Type*} [Field K]

/-- DotScale: `(sA) x ⇝ s (A x)`. -/
theorem dotScale [Fintype n] (s : K) (A : Matrix m n K) (x : n → K) : (s • A) *ᵥ x = s • (A *ᵥ x) :=
  smul_mulVec s A x

/-- DotShift: `(sA + tI) x ⇝ s (A x) + t x`. -/
theorem dotShift [Fintype n] [DecidableEq n] (s t : K) (A : Matrix n n K) (x : n → K) :
    (s • A + t • (1 : Matrix n n K)) *ᵥ x = s • (A *ᵥ x) + t • x := by
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]

/-- TriSolveScale: `(sL)⁻¹ b ⇝ s⁻¹ (L⁻¹ b)`, with the solves given by their defining equations.
If the original solve is well posed (`sL` is invertible), then `s ≠ 0` and the rewritten solve
is well posed. -/
theorem triSolveScale [Fintype n] [DecidableEq n] [Nonempty n] (s : K) (L : Matrix n n K)
    (b x y : n → K) (h : IsUnit (s • L).det)
    (hx : (s • L) *ᵥ x = b) (hy : L *ᵥ y = b) :
    s ≠ 0 ∧ IsUnit L.det ∧ x = s⁻¹ • y := by
  rw [det_smul, isUnit_iff_ne_zero, mul_ne_zero_iff] at h
  have hs : s ≠ 0 := fun h0 => h.1 (by simp [h0, Fintype.card_ne_zero])
  have hL : IsUnit L.det := h.2.isUnit
  have h1 : L *ᵥ (s • x) = L *ᵥ y := by rw [mulVec_smul, ← smul_mulVec, hx, hy]
  have h2 : s • x = y := by
    have := congrArg (L⁻¹ *ᵥ ·) h1
    simpa [mulVec_mulVec, nonsing_inv_mul _ hL] using this
  exact ⟨hs, hL, by rw [← h2, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

/-- LogMultiply: `log (s a) ⇝ log s + log a`, elementwise. At an entry where the original
logarithm is defined, the rewritten logarithms are defined, and the values agree. -/
theorem logMultiply (s : ℝ) (a : n → ℝ) (hs : 0 ≤ s) (i : n)
    (h : 0 < (s • a) i) :
    0 < s ∧ 0 < a i ∧
      Real.log ((s • a) i) = Real.log s + Real.log (a i) := by
  have h' : 0 < s * a i := by simpa using h
  have hs' : 0 < s := lt_of_le_of_ne hs fun h0 => by simp [← h0] at h'
  have ha : 0 < a i := pos_of_mul_pos_right h' hs
  exact ⟨hs', ha, by simpa using Real.log_mul hs'.ne' ha.ne'⟩

/-- LogMultiply through a fixed linear map: `log diag(sL) ⇝ log s + log diag(L)`. -/
theorem logMultiply_diag (s : ℝ) (L : Matrix n n ℝ) (hs : 0 ≤ s) (i : n)
    (h : 0 < (s • L).diag i) :
    0 < s ∧ 0 < L.diag i ∧ Real.log ((s • L).diag i) = Real.log s + Real.log (L.diag i) :=
  logMultiply s L.diag hs i h

/-- The matrix `F j k = exp (-2πi jk / n)` of the paper's DotAbsorbFFT rule. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun j k => Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / N)

/-- The discrete Fourier transform, as a sum. -/
noncomputable def fft {N : ℕ} (x : Fin N → ℂ) : Fin N → ℂ :=
  fun j => ∑ k, x k * Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) * (k : ℕ) / N)

theorem fft_eq_mulVec {N : ℕ} (x : Fin N → ℂ) : fft x = dftMatrix N *ᵥ x := by
  funext j
  simp [fft, dftMatrix, mulVec, dotProduct, mul_comm]

/-- DotAbsorbFFT: `A FFT(x) ⇝ (A F) x`. -/
theorem dotAbsorbFFT {N : ℕ} (A : Matrix m (Fin N) ℂ) (x : Fin N → ℂ) :
    A *ᵥ fft x = (A * dftMatrix N) *ᵥ x := by
  rw [fft_eq_mulVec, mulVec_mulVec]
