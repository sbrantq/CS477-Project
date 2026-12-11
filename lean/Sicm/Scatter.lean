import Sicm.Rules

open Matrix

variable {m n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- Overwrite scatter into a zero vector. The head of the list is the latest write. -/
def scatter : List (n × K) → n → K
  | [] => 0
  | (slot, value) :: earlier =>
      Function.update (scatter earlier) slot value

/-- The contraction of `a` with the surviving writes, where `taken` holds the slots that a later
write has already taken. This is `A_J x` with the columns of overwritten entries dropped. -/
def absorbed (a : n → K) : Finset n → List (n × K) → K
  | _, [] => 0
  | taken, (slot, value) :: earlier =>
      (if slot ∈ taken then 0 else a slot * value)
        + absorbed a (insert slot taken) earlier

theorem scatter_absorb_aux (a : n → K) (writes : List (n × K)) (taken : Finset n) :
    ∑ slot ∈ takenᶜ, a slot * scatter writes slot = absorbed a taken writes := by
  induction writes generalizing taken with
  | nil => simp [scatter, absorbed]
  | cons write earlier ih =>
    obtain ⟨slot, value⟩ := write
    simp only [scatter, absorbed]
    by_cases hslot : slot ∈ taken
    · rw [ite_eq_left hslot, zero_add, Finset.insert_eq_of_mem hslot, ← ih]
      refine Finset.sum_congr rfl fun other hother => ?_
      have hne : other ≠ slot := by rintro rfl; exact (Finset.mem_compl.mp hother) hslot
      rw [Function.update_of_ne hne]
    · rw [ite_eq_right hslot, ← ih]
      have htaken : takenᶜ = insert slot (insert slot taken)ᶜ := by
        ext other
        simp only [Finset.mem_compl, Finset.mem_insert]
        by_cases hother : other = slot <;> simp [hother, hslot]
      rw [htaken, Finset.sum_insert (by simp), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun other hother => ?_
      have hne : other ≠ slot := by intro h; simp [h] at hother
      rw [Function.update_of_ne hne]

/-- DotAbsorbScatter: `a · scatter_J(x) ⇝ a_J · x`, keeping only the last write to each slot. -/
theorem dotAbsorbScatter (a : n → K) (writes : List (n × K)) :
    ∑ slot, a slot * scatter writes slot = absorbed a ∅ writes := by
  simpa using scatter_absorb_aux a writes ∅

omit [Fintype n] in
theorem absorbed_nodup (a : n → K) (writes : List (n × K)) (taken : Finset n)
    (hnodup : (writes.map Prod.fst).Nodup)
    (htaken : ∀ slot value, (slot, value) ∈ writes → slot ∉ taken) :
    absorbed a taken writes = (writes.map fun (slot, value) => a slot * value).sum := by
  induction writes generalizing taken with
  | nil => simp [absorbed]
  | cons write earlier ih =>
    obtain ⟨slot, value⟩ := write
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnodup
    obtain ⟨hfresh, hnodup⟩ := hnodup
    simp only [absorbed, List.map_cons, List.sum_cons]
    rw [ite_eq_right (htaken slot value (by simp)), ih (insert slot taken) hnodup]
    intro other otherValue hmem
    simp only [Finset.mem_insert, not_or]
    exact ⟨fun h => hfresh (other, otherValue) hmem h, htaken other otherValue (by simp [hmem])⟩

/-- With unique indices, DotAbsorbScatter needs no masking: `a · scatter_J(x) = Σ a_{J i} x_i`. -/
theorem dotAbsorbScatter_unique (a : n → K) (writes : List (n × K))
    (hnodup : (writes.map Prod.fst).Nodup) :
    ∑ slot, a slot * scatter writes slot = (writes.map fun (slot, value) => a slot * value).sum :=
  (dotAbsorbScatter a writes).trans (absorbed_nodup a writes ∅ hnodup (by simp))

/-- With a repeated index, the unmasked form is false: two writes of `1` to slot `0`. -/
theorem dotAbsorbScatter_duplicate :
    ∑ slot : Fin 3, (1 : ℝ) * scatter [((0 : Fin 3), (1 : ℝ)), (0, 1)] slot
      ≠ ([((0 : Fin 3), (1 : ℝ)), (0, 1)].map fun (_, value) => (1 : ℝ) * value).sum := by
  simp [scatter, Fin.sum_univ_three, Function.update]

/-- The chain of the black-hole imager: DotAbsorbFFT, then DotAbsorbScatter on the complex
matrix `A F`. -/
theorem dotAbsorbFFT_scatter {N : ℕ} (A : Matrix m (Fin N) ℂ) (writes : List (Fin N × ℂ)) (i : m) :
    (A *ᵥ fft (scatter writes)) i = absorbed ((A * dftMatrix N) i) ∅ writes := by
  rw [dotAbsorbFFT, ← dotAbsorbScatter]
  rfl
