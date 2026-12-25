module

public import NHBandPoisson.CrossoverGaussianSumRelease

/-! Restoring a removed coordinate only introduces an independent
one-dimensional Gaussian, with its exact Lebesgue volume. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem crossoverPairPrecision_mulVec_apply {n : ℕ}
    (i j k : Fin n) (a b d : ℝ) (x : Fin n → ℝ) :
    ((crossoverPairPrecision i j a b d) *ᵥ x) k =
      (if i = k then a * x i + d * x j else 0) +
      (if j = k then b * x j + d * x i else 0) := by
  have hs (s t : Fin n) (c : ℝ) :
      (Matrix.single s t c *ᵥ x) k = if s = k then c * x t else 0 := by
    rw [Matrix.single_mulVec]
    by_cases h : s = k
    · subst s
      simp
    · rw [Function.update_of_ne (Ne.symm h) _ _, ite_eq_right h, Pi.zero_apply]
  simp only [crossoverPairPrecision, Matrix.add_mulVec, Pi.add_apply, hs]
  split_ifs <;> ring

theorem crossoverDefectPrecision_mulVec_of_mem {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) {i : Fin n} (hi : i ∈ D) (x : Fin n → ℝ) :
    (crossoverDefectPrecision q c D *ᵥ x) i = x i := by
  let p := (finRotate n).symm
  have hEdge (j : Fin n) :
      (crossoverDefectEdgePrecision q c D j *ᵥ x) i =
        (if p j = i then (1 / 2 : ℝ) * x i else 0) +
        (if j = i then (1 / 2 : ℝ) * x i else 0) := by
    have hCase :
        (crossoverPairPrecision (p j) j (if p j ∈ D then 1 / 2 else c / 2)
          (if j ∈ D then 1 / 2 else c / 2) 0 *ᵥ x) i =
            (if p j = i then (1 / 2 : ℝ) * x i else 0) +
            (if j = i then (1 / 2 : ℝ) * x i else 0) := by
      rw [crossoverPairPrecision_mulVec_apply]
      have he (k : Fin n) :
          (if k = i then (if k ∈ D then 1 / 2 else c / 2) * x k else 0) =
            (if k = i then (1 / 2 : ℝ) * x i else 0) := by
        by_cases hki : k = i
        · subst k
          simp [hi]
        · simp [hki]
      simp only [zero_mul, add_zero, he]
    change ((if p j ∈ D ∨ j ∈ D then
        crossoverPairPrecision (p j) j (if p j ∈ D then 1 / 2 else c / 2)
          (if j ∈ D then 1 / 2 else c / 2) 0
        else crossoverPairPrecision (p j) j ((2-q)/18) ((2-q)/18) ((1-2*q)/18)) *ᵥ x) i = _
    by_cases hj : p j ∈ D ∨ j ∈ D
    · rw [ite_eq_left hj]
      exact hCase
    · rw [ite_eq_right hj, crossoverPairPrecision_mulVec_apply]
      have h₁ : p j ≠ i := fun h ↦ hj (Or.inl (h.symm ▸ hi))
      have h₂ : j ≠ i := fun h ↦ hj (Or.inr (h.symm ▸ hi))
      simp [h₁, h₂]
  simp only [crossoverDefectPrecision, Matrix.sum_mulVec, Finset.sum_apply, hEdge, Finset.sum_add_distrib]
  rw [Equiv.sum_comp p (fun j ↦ if j = i then (1 / 2 : ℝ) * x i else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem crossoverDefectPrecision_apply_of_mem {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) {i : Fin n} (hi : i ∈ D) (j : Fin n) :
    crossoverDefectPrecision q c D i j = if i = j then 1 else 0 := by
  have h := crossoverDefectPrecision_mulVec_of_mem q c D hi (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  by_cases hij : i = j <;> simpa [Matrix.col, Pi.single_apply, hij, Ne.symm] using h

/-- The completed precision separates its independent unit Gaussians
from the quadratic form on the coordinates that were kept. -/
theorem crossoverDefectPrecision_form_split {n : ℕ} (q c : ℝ)
    (D : Finset (Fin n)) (x : Fin n → ℝ) :
    let y (i : Fin n) := if i ∈ D then 0 else x i
    x ⬝ᵥ (crossoverDefectPrecision q c D) *ᵥ x =
      y ⬝ᵥ (crossoverDefectPrecision q c D) *ᵥ y + ∑ i ∈ D, (x i) ^ 2 := by
  intro y
  let A := crossoverDefectPrecision q c D
  have hA : Aᵀ = A := Matrix.isHermitian_iff_isSymm.mp (isHermitian_crossoverDefectPrecision q c D)
  have hGood (i : Fin n) (hi : i ∉ D) : (A *ᵥ x) i = (A *ᵥ y) i := by
    change (∑ j, A i j * x j) = ∑ j, A i j * y j
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ D
    · have hij : A i j = 0 := by
        calc
          A i j = Aᵀ i j := congrFun (congrFun hA.symm i) j
          _ = A j i := rfl
          _ = 0 := by
            exact (crossoverDefectPrecision_apply_of_mem q c D hj i).trans
              (ite_eq_right (fun h : j = i ↦ hi (h ▸ hj)))
      rw [hij, zero_mul, zero_mul]
    · simp [y, hj]
  have hTerm (i : Fin n) :
      x i * (A *ᵥ x) i = y i * (A *ᵥ y) i + if i ∈ D then (x i) ^ 2 else 0 := by
    by_cases hi : i ∈ D
    · rw [crossoverDefectPrecision_mulVec_of_mem q c D hi x]
      simp [y, hi, pow_two]
    · rw [hGood i hi]
      simp [y, hi]
  change (∑ i, x i * (A *ᵥ x) i) = (∑ i, y i * (A *ᵥ y) i) + _
  simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

end NHBandPoisson
