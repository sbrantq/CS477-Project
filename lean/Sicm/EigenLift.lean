import Sicm.CholScale

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem eigenShift (Q : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ) (hQ : Q * Qᵀ = 1) :
    s • (Q * diagonal eigenvalues * Qᵀ) + t • (1 : Matrix n n ℝ)
      = Q * diagonal (fun i => s * eigenvalues i + t) * Qᵀ := by
  have hd : diagonal (fun i => s * eigenvalues i + t)
      = s • diagonal eigenvalues + t • (1 : Matrix n n ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [diagonal, h]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, hQ]

/-- EigenLift: with `A = Q diag(λ) Qᵀ` and `Q` orthogonal,
`(sA + tI)⁻¹ b ⇝ Q diag(1 / (sλ + t)) Qᵀ b`. -/
theorem eigenLift (Q : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ) (b : n → ℝ)
    (hQ : Q * Qᵀ = 1) (hne : ∀ i, s * eigenvalues i + t ≠ 0) :
    (s • (Q * diagonal eigenvalues * Qᵀ) + t • (1 : Matrix n n ℝ)) *ᵥ
      (Q *ᵥ (diagonal (fun i => (s * eigenvalues i + t)⁻¹) *ᵥ (Qᵀ *ᵥ b))) = b := by
  have hQ' : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQ
  have inv : diagonal (fun i => s * eigenvalues i + t)
      * diagonal (fun i => (s * eigenvalues i + t)⁻¹) = (1 : Matrix n n ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hne i)
  rw [eigenShift Q eigenvalues s t hQ]
  simp only [mulVec_mulVec]
  have : Q * diagonal (fun i => s * eigenvalues i + t) * Qᵀ * Q
      * diagonal (fun i => (s * eigenvalues i + t)⁻¹) * Qᵀ = 1 := by
    calc _ = Q * diagonal (fun i => s * eigenvalues i + t) * (Qᵀ * Q)
          * diagonal (fun i => (s * eigenvalues i + t)⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (diagonal (fun i => s * eigenvalues i + t)
            * diagonal (fun i => (s * eigenvalues i + t)⁻¹)) * Qᵀ := by
          rw [hQ', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv, Matrix.mul_one, hQ]
  simp only [Matrix.mul_assoc] at this ⊢
  rw [this, one_mulVec]

/-- EigenLift for the log-determinant: `det (sA + tI) = ∏ (sλ + t)`. -/
theorem eigenLift_det (Q : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ) (hQ : Q * Qᵀ = 1) :
    (s • (Q * diagonal eigenvalues * Qᵀ) + t • (1 : Matrix n n ℝ)).det
      = ∏ i, (s * eigenvalues i + t) := by
  have hdet : Q.det * Q.det = 1 := by
    have := congrArg det hQ
    simpa [det_mul, det_transpose] using this
  rw [eigenShift Q eigenvalues s t hQ, det_mul, det_mul, det_diagonal, det_transpose]
  linear_combination (∏ i, (s * eigenvalues i + t)) * hdet

/-- EigenLift for `sA + tB` with `B = L Lᵀ`, where `Q diag(λ) Qᵀ` is the whitened matrix
`L⁻¹ A L⁻ᵀ`. -/
theorem eigenLift_general (L Q : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ) (b : n → ℝ)
    (hL : IsUnit L.det) (hQ : Q * Qᵀ = 1) (hne : ∀ i, s * eigenvalues i + t ≠ 0) :
    (s • (L * (Q * diagonal eigenvalues * Qᵀ) * Lᵀ) + t • (L * Lᵀ)) *ᵥ
      ((L⁻¹)ᵀ *ᵥ (Q *ᵥ (diagonal (fun i => (s * eigenvalues i + t)⁻¹) *ᵥ (Qᵀ *ᵥ (L⁻¹ *ᵥ b)))))
      = b := by
  have h1 : s • (L * (Q * diagonal eigenvalues * Qᵀ) * Lᵀ) + t • (L * Lᵀ)
      = L * (s • (Q * diagonal eigenvalues * Qᵀ) + t • (1 : Matrix n n ℝ)) * Lᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
  have h2 : Lᵀ * (L⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hL, transpose_one]
  set z := Q *ᵥ (diagonal (fun i => (s * eigenvalues i + t)⁻¹) *ᵥ (Qᵀ *ᵥ (L⁻¹ *ᵥ b))) with hz
  calc (s • (L * (Q * diagonal eigenvalues * Qᵀ) * Lᵀ) + t • (L * Lᵀ)) *ᵥ ((L⁻¹)ᵀ *ᵥ z)
      = L *ᵥ ((s • (Q * diagonal eigenvalues * Qᵀ) + t • (1 : Matrix n n ℝ))
          *ᵥ ((Lᵀ * (L⁻¹)ᵀ) *ᵥ z)) := by
        rw [h1]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = L *ᵥ (L⁻¹ *ᵥ b) := by rw [h2, one_mulVec, hz, eigenLift Q eigenvalues s t _ hQ hne]
    _ = b := by rw [mulVec_mulVec, mul_nonsing_inv _ hL, one_mulVec]

/-- If `P diag(d) Pᵀ` is positive definite for an invertible `P`, every `d i` is positive. -/
theorem diag_pos_of_posDef_conj (P : Matrix n n ℝ) (d : n → ℝ) (hP : IsUnit P.det)
    (h : (P * diagonal d * Pᵀ).PosDef) (i : n) : 0 < d i := by
  have hinj : Function.Injective (P⁻¹).vecMul :=
    vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_nonsing_inv_det P hP))
  have hPt : Pᵀ * (P⁻¹)ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul _ hP, transpose_one]
  have hconj : P⁻¹ * (P * diagonal d * Pᵀ) * (P⁻¹)ᴴ = diagonal d := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, Matrix.mul_assoc, hPt,
      Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul _ hP, Matrix.one_mul]
  have hD := h.mul_mul_conjTranspose_same hinj
  rw [hconj] at hD
  exact posDef_diagonal_iff.mp hD i

variable [LinearOrder n]

/-- Definedness: if the original program can factor `sA + tI`, every `sλ + t` is positive. -/
theorem eigenLift_pos (A Q L : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ)
    (hA : A = Q * diagonal eigenvalues * Qᵀ)
    (hQ : Q * Qᵀ = 1)
    (hL : IsChol L (s • A + t • (1 : Matrix n n ℝ)))
    (i : n) :
    0 < s * eigenvalues i + t := by
  subst hA
  have h := hL.posDef
  rw [eigenShift Q eigenvalues s t hQ] at h
  exact diag_pos_of_posDef_conj Q _ (isUnit_det_of_right_inverse hQ) h i

/-- EigenLift with the premise of the original program, a Cholesky factor of `sA + tI`: the
solution `x` of the original system is `Q diag(1 / (sλ + t)) Qᵀ b`. -/
theorem eigenLift_of_chol (A Q L : Matrix n n ℝ) (eigenvalues : n → ℝ)
    (s t : ℝ) (b x : n → ℝ)
    (hA : A = Q * diagonal eigenvalues * Qᵀ)
    (hQ : Q * Qᵀ = 1)
    (hL : IsChol L (s • A + t • (1 : Matrix n n ℝ)))
    (hx : (s • A + t • (1 : Matrix n n ℝ)) *ᵥ x = b) :
    x = Q *ᵥ (diagonal (fun i => (s * eigenvalues i + t)⁻¹) *ᵥ (Qᵀ *ᵥ b)) := by
  subst hA
  exact hL.posDef.mulVec_injective <| hx.trans
    (eigenLift Q eigenvalues s t b hQ
      fun i => (eigenLift_pos _ Q L eigenvalues s t rfl hQ hL i).ne').symm

/-- EigenLift for the log-determinant, which the original program computes from the diagonal of
the Cholesky factor: `2 Σ log L_ii = Σ log (sλ_i + t)`. -/
theorem eigenLift_logdet (Q L : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ) (hQ : Q * Qᵀ = 1)
    (hL : IsChol L (s • (Q * diagonal eigenvalues * Qᵀ) + t • (1 : Matrix n n ℝ))) :
    2 * ∑ i, Real.log (L i i) = ∑ i, Real.log (s * eigenvalues i + t) := by
  have hprod : (∏ i, L i i) * ∏ i, L i i = ∏ i, (s * eigenvalues i + t) := by
    rw [← eigenLift_det Q eigenvalues s t hQ, ← hL.2.2, det_mul, det_transpose,
      det_of_isLowerTriangular L fun i j hij => hL.1 i j (OrderDual.toDual_lt_toDual.mp hij)]
  have hne : ∏ i, L i i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hL.2.1 i).ne'
  rw [← Real.log_prod fun i _ => (eigenLift_pos _ Q L eigenvalues s t rfl hQ hL i).ne',
    ← hprod, Real.log_mul hne hne, Real.log_prod fun i _ => (hL.2.1 i).ne']
  ring

/-- Definedness for `sA + tB`: if the original program can factor `sA + tB`, every `sλ + t` is
positive. -/
theorem eigenLift_general_pos (L Q C : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ)
    (hL : IsUnit L.det) (hQ : Q * Qᵀ = 1)
    (hC : IsChol C (s • (L * (Q * diagonal eigenvalues * Qᵀ) * Lᵀ) + t • (L * Lᵀ))) (i : n) :
    0 < s * eigenvalues i + t := by
  have h1 : s • (L * (Q * diagonal eigenvalues * Qᵀ) * Lᵀ) + t • (L * Lᵀ)
      = (L * Q) * diagonal (fun i => s * eigenvalues i + t) * (L * Q)ᵀ := by
    calc _ = L * (s • (Q * diagonal eigenvalues * Qᵀ) + t • (1 : Matrix n n ℝ)) * Lᵀ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one]
      _ = _ := by rw [eigenShift Q eigenvalues s t hQ, transpose_mul]; simp only [Matrix.mul_assoc]
  have hLQ : IsUnit (L * Q).det := by
    rw [det_mul]
    exact hL.mul (isUnit_det_of_right_inverse hQ)
  have h := hC.posDef
  rw [h1] at h
  exact diag_pos_of_posDef_conj _ _ hLQ h i

/-- EigenLift for `sA + tB` with the premise of the original program, a Cholesky factor `C` of
`sA + tB`: the solution `x` of the original system is the rewritten expression. -/
theorem eigenLift_general_of_chol (L Q C : Matrix n n ℝ) (eigenvalues : n → ℝ) (s t : ℝ)
    (b x : n → ℝ)
    (hL : IsUnit L.det) (hQ : Q * Qᵀ = 1)
    (hC : IsChol C (s • (L * (Q * diagonal eigenvalues * Qᵀ) * Lᵀ) + t • (L * Lᵀ)))
    (hx : (s • (L * (Q * diagonal eigenvalues * Qᵀ) * Lᵀ) + t • (L * Lᵀ)) *ᵥ x = b) :
    x = (L⁻¹)ᵀ *ᵥ (Q *ᵥ (diagonal (fun i => (s * eigenvalues i + t)⁻¹) *ᵥ (Qᵀ *ᵥ (L⁻¹ *ᵥ b)))) :=
  hC.posDef.mulVec_injective <| hx.trans (eigenLift_general L Q eigenvalues s t b hL hQ
    fun i => (eigenLift_general_pos L Q C eigenvalues s t hL hQ hC i).ne').symm
