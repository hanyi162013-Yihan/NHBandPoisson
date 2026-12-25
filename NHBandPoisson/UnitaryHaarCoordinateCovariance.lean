module

public import NHBandPoisson.UnitaryHaarCoordinateProducts
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Probability.Moments.Covariance

/-! Distinct-row mixed moments follow from row permutation invariance
and preservation of the vector norm. This gives the finite covariance
of two coordinate shares for fixed directions of arbitrary overlap. -/

@[expose] public section

noncomputable section

open Function MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ComplexConjugate Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integral_unitaryRotatedCoordinateShare_mul_perm (v w : I → ℂ)
    (σ : Equiv.Perm I) (i j : I) :
    (∫ U, unitaryRotatedCoordinateShare v (σ i) U * unitaryRotatedCoordinateShare w (σ j) U ∂complexUnitaryHaar I) =
      ∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w j U ∂complexUnitaryHaar I := by
  let μ := complexUnitaryHaar I
  let P : ComplexUnitary I := ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr (by
    change σ.permMatrix ℂ * (σ.permMatrix ℂ)ᴴ = 1
    rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one])⟩
  let F (U : ComplexUnitary I) := unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w j U
  have hF : Measurable F := ((continuous_unitaryRotatedCoordinateShare v i).mul
    (continuous_unitaryRotatedCoordinateShare w j)).measurable
  have hEq (U : ComplexUnitary I) :
      unitaryRotatedCoordinateShare v (σ i) U * unitaryRotatedCoordinateShare w (σ j) U = F (P * U) := by
    change _ = ‖((σ.permMatrix ℂ * U.val) *ᵥ v) i‖ ^ 2 * ‖((σ.permMatrix ℂ * U.val) *ᵥ w) j‖ ^ 2
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
    rfl
  have hP := measurePreserving_mul_left μ P
  change (∫ U, unitaryRotatedCoordinateShare v (σ i) U * unitaryRotatedCoordinateShare w (σ j) U ∂μ) = _
  rw [show (fun U ↦ unitaryRotatedCoordinateShare v (σ i) U * unitaryRotatedCoordinateShare w (σ j) U) =
    (fun U ↦ F (P * U)) from funext hEq, ← integral_map hP.aemeasurable hF.aestronglyMeasurable, hP.map_eq]

set_option maxHeartbeats 1700000 in
theorem integral_unitaryRotatedCoordinateShare_mul_distinct_rows (n : ℕ) {v w : Fin (n + 2) → ℂ}
    (hv : directionLengthSq v = 1) (hw : directionLengthSq w = 1) {i j : Fin (n + 2)} (hij : i ≠ j) :
    (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w j U ∂complexUnitaryHaar (Fin (n + 2))) =
      ((n + 2 : ℝ) - ‖∑ k, conj (v k) * w k‖ ^ 2) / ((n + 1 : ℝ) * (n + 2) * (n + 3)) := by
  let I := Fin (n + 2)
  let μ := complexUnitaryHaar I
  let F (k : I) (U : ComplexUnitary I) := unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w k U
  let a (k : I) := ∫ U, F k U ∂μ
  have hEq (k : I) (hki : k ≠ i) : a k = a j := by
    have h := integral_unitaryRotatedCoordinateShare_mul_perm v w (Equiv.swap j k) i j
    rw [Equiv.swap_apply_of_ne_of_ne hij (Ne.symm hki), Equiv.swap_apply_left] at h
    exact h
  have hInt (k : I) : Integrable (F k) μ :=
    (((continuous_unitaryRotatedCoordinateShare v i).mul (continuous_unitaryRotatedCoordinateShare w k))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hF (U : ComplexUnitary I) : (∑ k, F k U) = unitaryRotatedCoordinateShare v i U := by
    have hW : (∑ k : I, unitaryRotatedCoordinateShare w k U) = 1 :=
      (sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one U.val (complexUnitary_conjTranspose_mul U) w).trans hw
    change (∑ k, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w k U) = _
    rw [← Finset.mul_sum, hW, mul_one]
  have hSum : (∑ k, a k) = 1 / (n + 2 : ℝ) := by
    change (∑ k, ∫ U, F k U ∂μ) = _
    rw [← integral_finsetSum _ (fun k _ ↦ hInt k),
      show (fun U ↦ ∑ k, F k U) = unitaryRotatedCoordinateShare v i from funext hF]
    convert integral_unitaryRotatedCoordinateShare (n + 1) hv i using 1 <;> push_cast <;> ring
  have hSumOut : (∑ k ∈ (Finset.univ : Finset I).erase i, a k) = (n + 1 : ℝ) * a j := by
    calc
      _ = ∑ _k ∈ (Finset.univ : Finset I).erase i, a j :=
        Finset.sum_congr rfl (fun k hk ↦ hEq k (Finset.mem_erase.mp hk).1)
      _ = _ := by simp [I, Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul, Nat.cast_add]
  rw [← Finset.sum_erase_add Finset.univ a (Finset.mem_univ i), hSumOut] at hSum
  have hDiag : a i = (1 + ‖∑ k, conj (v k) * w k‖ ^ 2) / ((n + 2 : ℝ) * (n + 3)) := by
    change (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w i U ∂μ) = _
    rw [integral_unitaryRotatedCoordinateShare_mul_same_row (n + 1) hv w i, hw]
    push_cast
    ring
  rw [hDiag] at hSum
  change a j = _
  have hd₁ : (n + 1 : ℝ) ≠ 0 := by positivity
  have hd₂ : (n + 2 : ℝ) ≠ 0 := by positivity
  have hd₃ : (n + 3 : ℝ) ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero hd₁ hd₂) hd₃)).2
  field_simp at hSum
  linarith

theorem memLp_unitaryRotatedCoordinateShare (v : I → ℂ) (i : I) :
    MemLp (unitaryRotatedCoordinateShare v i) 2 (complexUnitaryHaar I) :=
  (continuous_unitaryRotatedCoordinateShare v i).memLp_of_hasCompactSupport (.of_compactSpace _)

set_option maxHeartbeats 1500000 in
theorem covariance_unitaryRotatedCoordinateShare (n : ℕ) {v w : Fin (n + 2) → ℂ}
    (hv : directionLengthSq v = 1) (hw : directionLengthSq w = 1) (i j : Fin (n + 2)) :
    let W : ℝ := n + 2
    let r := ‖∑ k, conj (v k) * w k‖ ^ 2
    covariance (unitaryRotatedCoordinateShare v i) (unitaryRotatedCoordinateShare w j)
      (complexUnitaryHaar (Fin (n + 2))) =
      if i = j then (W * r - 1) / (W ^ 2 * (W + 1))
        else (1 - W * r) / (W ^ 2 * (W - 1) * (W + 1)) := by
  intro W r
  let μ := complexUnitaryHaar (Fin (n + 2))
  have hMean {a : Fin (n + 2) → ℂ} (ha : directionLengthSq a = 1) (k : Fin (n + 2)) :
      (∫ U, unitaryRotatedCoordinateShare a k U ∂μ) = 1 / W := by
    convert integral_unitaryRotatedCoordinateShare (n + 1) ha k using 1 <;> push_cast <;> ring
  rw [covariance_eq_sub (memLp_unitaryRotatedCoordinateShare v i) (memLp_unitaryRotatedCoordinateShare w j),
    hMean hv i, hMean hw j]
  change (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w j U ∂μ) -
    (1 / W) * (1 / W) = _
  have hW : W ≠ 0 := by dsimp [W]; positivity
  have hW₁ : W - 1 ≠ 0 := by dsimp [W]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hW₂ : W + 1 ≠ 0 := by dsimp [W]; positivity
  by_cases hij : i = j
  · subst j
    have h : (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w i U ∂μ) =
        (1 + r) / (W * (W + 1)) := by
      rw [integral_unitaryRotatedCoordinateShare_mul_same_row (n + 1) hv w i, hw]
      dsimp [W, r]
      push_cast
      ring
    rw [h]
    simp only [ite_true]
    field_simp
    ring
  · have h : (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w j U ∂μ) =
        (W - r) / ((W - 1) * W * (W + 1)) := by
      rw [integral_unitaryRotatedCoordinateShare_mul_distinct_rows n hv hw hij]
      dsimp [W, r]
      congr 2 <;> ring
    rw [h, ite_eq_right hij]
    field_simp
    ring

end NHBandPoisson
