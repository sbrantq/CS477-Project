import Mathlib

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]

/-- `L` is the Cholesky factor of `A`: lower triangular, positive diagonal, `L Lᵀ = A`. -/
def IsChol (L A : Matrix n n ℝ) : Prop :=
  (∀ i j, i < j → L i j = 0) ∧
  (∀ i, 0 < L i i) ∧
  L * Lᵀ = A

/-- A matrix with a Cholesky factor is positive definite. -/
theorem IsChol.posDef {L A : Matrix n n ℝ} (h : IsChol L A) : A.PosDef := by
  obtain ⟨hLt, hLp, rfl⟩ := h
  have hLdet : IsUnit L.det := by
    rw [det_of_isLowerTriangular L fun i j hij => hLt i j (OrderDual.toDual_lt_toDual.mp hij)]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => (hLp i).ne').isUnit
  have := Matrix.PosDef.mul_conjTranspose_self L
    (Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det L).mpr hLdet))
  simpa [conjTranspose_eq_transpose_of_trivial] using this

omit [DecidableEq n] in
/-- `√s chol(A)` satisfies the defining property of `chol(sA)`. -/
theorem cholScale_isChol (s : ℝ) (hs : 0 < s) {M A : Matrix n n ℝ} (h : IsChol M A) :
    IsChol (Real.sqrt s • M) (s • A) := by
  obtain ⟨htri, hpos, hmul⟩ := h
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hlower : ∀ i j, i < j → (Real.sqrt s • M) i j = 0 := by
    intro i j hij
    simp [htri i j hij]
  have hdiag : ∀ i, 0 < (Real.sqrt s • M) i i := by
    intro i
    simpa using mul_pos hsqrt (hpos i)
  have hprod : Real.sqrt s • M * (Real.sqrt s • M)ᵀ = s • A := by
    calc Real.sqrt s • M * (Real.sqrt s • M)ᵀ
        = Real.sqrt s • M * Real.sqrt s • Mᵀ := by rw [transpose_smul]
      _ = Real.sqrt s • (M * Real.sqrt s • Mᵀ) := by rw [Matrix.smul_mul]
      _ = Real.sqrt s • Real.sqrt s • (M * Mᵀ) := by rw [Matrix.mul_smul]
      _ = (Real.sqrt s * Real.sqrt s) • (M * Mᵀ) := by rw [smul_smul]
      _ = s • (M * Mᵀ) := by rw [Real.mul_self_sqrt hs.le]
      _ = s • A := by rw [hmul]
  exact ⟨hlower, hdiag, hprod⟩

/-- The Cholesky factor is unique. -/
theorem IsChol.unique {L M A : Matrix n n ℝ} (hL : IsChol L A) (hM : IsChol M A) : L = M := by
  obtain ⟨hLtri, hLpos, hLmul⟩ := hL
  obtain ⟨hMtri, hMpos, hMmul⟩ := hM
  have hLlower : L.BlockTriangular OrderDual.toDual :=
    fun i j hij => hLtri i j (OrderDual.toDual_lt_toDual.mp hij)
  have hMlower : M.BlockTriangular OrderDual.toDual :=
    fun i j hij => hMtri i j (OrderDual.toDual_lt_toDual.mp hij)
  have hLdet : IsUnit L.det := by
    rw [det_of_isLowerTriangular L hLlower]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => (hLpos i).ne').isUnit
  have hMdet : IsUnit M.det := by
    rw [det_of_isLowerTriangular M hMlower]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => (hMpos i).ne').isUnit
  have hLtdet : IsUnit Lᵀ.det := by rwa [det_transpose]
  have := invertibleOfIsUnitDet M hMdet
  have := invertibleOfIsUnitDet Lᵀ hLtdet
  obtain ⟨D, hD⟩ : ∃ D, D = M⁻¹ * L := ⟨_, rfl⟩
  have hDlow : ∀ i j, i < j → D i j = 0 := by
    have hblock : D.BlockTriangular OrderDual.toDual := by
      rw [hD]
      exact (blockTriangular_inv_of_blockTriangular hMlower).mul hLlower
    exact fun i j hij => hblock (OrderDual.toDual_lt_toDual.mpr hij)
  have hDup : ∀ i j, j < i → D i j = 0 := by
    have h : D * Lᵀ = Mᵀ := by
      rw [hD, Matrix.mul_assoc, hLmul, ← hMmul, ← Matrix.mul_assoc, nonsing_inv_mul _ hMdet,
        Matrix.one_mul]
    have h' : D = Mᵀ * (Lᵀ)⁻¹ := by
      rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ hLtdet, Matrix.mul_one]
    have hblock : D.BlockTriangular (OrderDual.toDual ∘ OrderDual.toDual) := by
      rw [h']
      exact hMlower.transpose.mul (blockTriangular_inv_of_blockTriangular hLlower.transpose)
    exact fun i j hij =>
      hblock (OrderDual.toDual_lt_toDual.mpr (OrderDual.toDual_lt_toDual.mpr hij))
  have hone : D * Dᵀ = 1 := by
    rw [hD, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc L, hLmul, ← hMmul, Matrix.mul_assoc,
      ← Matrix.mul_assoc, nonsing_inv_mul _ hMdet, Matrix.one_mul, ← transpose_mul,
      nonsing_inv_mul _ hMdet, transpose_one]
  have hLMD : L = M * D := by
    rw [hD, ← Matrix.mul_assoc, mul_nonsing_inv _ hMdet, Matrix.one_mul]
  obtain ⟨d, rfl⟩ : ∃ d : n → ℝ, D = diagonal d := by
    refine ⟨fun i => D i i, ?_⟩
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · rw [hDlow i j h, diagonal_apply_ne _ h.ne]
    · subst h; simp
    · rw [hDup i j h, diagonal_apply_ne _ h.ne']
  have hd : d = 1 := by
    funext i
    have h1 : d i * d i = 1 := by
      have := congrFun (congrFun hone i) i
      simpa [diagonal_transpose] using this
    have h2 : L i i = M i i * d i := by
      have := congrFun (congrFun hLMD i) i
      simpa using this
    have hpos : 0 < d i := by
      by_contra hneg
      have := mul_nonpos_of_nonneg_of_nonpos (hMpos i).le (not_lt.mp hneg)
      have := hLpos i
      linarith
    have h3 : (d i - 1) * (d i + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h3 with h | h
    · simpa using sub_eq_zero.mp h
    · linarith
  rw [hLMD, hd, show diagonal (1 : n → ℝ) = 1 from diagonal_one, Matrix.mul_one]

/-- `IsChol` specifies a function: some `chol` returns the Cholesky factor of every matrix that
has one. -/
theorem exists_chol : ∃ chol : Matrix n n ℝ → Matrix n n ℝ, ∀ A L, IsChol L A → chol A = L := by
  classical
  refine ⟨fun A => if h : ∃ L, IsChol L A then h.choose else 0, fun A L hL => ?_⟩
  have h : ∃ L, IsChol L A := ⟨L, hL⟩
  dsimp only
  rw [dite_eq_left h]
  exact h.choose_spec.unique hL

/-- CholScale: `chol(sA) ⇝ √s chol(A)`. -/
theorem cholScale (s : ℝ) (hs : 0 < s) {L M A : Matrix n n ℝ}
    (hL : IsChol L (s • A)) (hM : IsChol M A) : L = Real.sqrt s • M := by
  have hsM : IsChol (Real.sqrt s • M) (s • A) := cholScale_isChol s hs hM
  exact hL.unique hsM

/-- CholScale with the premise of the paper, `0 ≤ s`, and of the original program, a Cholesky
factor of `sA`: the matrix `A` has a Cholesky factor, and the rule holds. -/
theorem cholScale_of_chol (s : ℝ) (hs : 0 ≤ s) {L A : Matrix n n ℝ} (hL : IsChol L (s • A)) :
    ∃ M, IsChol M A ∧ L = Real.sqrt s • M := by
  cases isEmpty_or_nonempty n with
  | inl _ => exact ⟨L, ⟨fun i => isEmptyElim i, fun i => isEmptyElim i, Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _⟩
  | inr hn =>
    obtain ⟨i⟩ := hn
    obtain ⟨-, hLpos, hLmul⟩ := id hL
    have hii : 0 < s * A i i := by
      have h := congrFun (congrFun hLmul i) i
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
      rw [← h]
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg (L i j))
        ⟨i, Finset.mem_univ i, mul_pos (hLpos i) (hLpos i)⟩
    have hs' : 0 < s := lt_of_le_of_ne hs fun h0 => by simp [← h0] at hii
    have hM : IsChol (Real.sqrt s⁻¹ • L) A := by
      simpa [smul_smul, inv_mul_cancel₀ hs'.ne'] using cholScale_isChol s⁻¹ (inv_pos.mpr hs') hL
    exact ⟨_, hM, cholScale s hs' hL hM⟩

/-- Without `s ≥ 0` the rewrite turns a defined program into an undefined one: `chol(sA)`
exists for `s = -1`, `A = -I`, but `chol(A)` does not. -/
theorem cholScale_negative :
    IsChol (1 : Matrix (Fin 2) (Fin 2) ℝ) ((-1 : ℝ) • (-1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ¬ ∃ M, IsChol M (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine ⟨⟨fun i j hij => one_apply_ne hij.ne, fun i => by simp, by simp⟩, ?_⟩
  rintro ⟨M, -, -, h⟩
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this
  nlinarith [mul_self_nonneg (M 0 0), mul_self_nonneg (M 0 1)]
