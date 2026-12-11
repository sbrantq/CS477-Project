import Mathlib

open Matrix

/-- A matrix with orthonormal columns has at least as many rows as columns, so the thin QR
factorization of the rule exists only for `K ≤ N`. -/
theorem card_le_of_orthonormal_cols {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (Q : Matrix N K ℝ) (hQ : Qᵀ * Q = 1) : Fintype.card K ≤ Fintype.card N := by
  rw [← rank_one (n := K) (R := ℝ), ← hQ]
  exact (rank_mul_le_right Qᵀ Q).trans Q.rank_le_card_height

/-- GaussianSufficientStats: `‖y - Xβ‖² ⇝ ‖Q₁ᵀy - Rβ‖² + ‖y - Q₁Q₁ᵀy‖²` for `X = Q₁ R` with
orthonormal columns in `Q₁`. -/
theorem gaussianSufficientStats {N K : Type*} [Fintype N] [Fintype K] [DecidableEq K]
    (X Q : Matrix N K ℝ) (R : Matrix K K ℝ)
    (y : N → ℝ) (β : K → ℝ)
    (hX : X = Q * R) (hQ : Qᵀ * Q = 1) :
    (y - X *ᵥ β) ⬝ᵥ (y - X *ᵥ β) =
      (Qᵀ *ᵥ y - R *ᵥ β) ⬝ᵥ (Qᵀ *ᵥ y - R *ᵥ β)
        + (y - Q *ᵥ (Qᵀ *ᵥ y)) ⬝ᵥ (y - Q *ᵥ (Qᵀ *ᵥ y)) := by
  set u := Qᵀ *ᵥ y with hu
  set w := y - Q *ᵥ u with hw
  set v := u - R *ᵥ β with hv
  have hsplit : y - X *ᵥ β = w + Q *ᵥ v := by
    rw [hw, hv, hX, mulVec_sub, ← mulVec_mulVec]; abel
  have hQw : Qᵀ *ᵥ w = 0 := by
    rw [hw, mulVec_sub, mulVec_mulVec, hQ, one_mulVec, ← hu, sub_self]
  have hcross : w ⬝ᵥ (Q *ᵥ v) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQw, zero_dotProduct]
  have hnorm : (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]
  rw [hsplit, add_dotProduct, dotProduct_add, dotProduct_add, hcross,
    dotProduct_comm (Q *ᵥ v) w, hcross, hnorm]
  ring
