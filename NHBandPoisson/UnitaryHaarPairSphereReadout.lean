module

public import NHBandPoisson.UnitaryHaarCoordinateProducts
public import NHBandPoisson.GaussianPairedCoordinateNumerators

/-! The same-row pair of shared-unitary shares can be read from a
single spherical vector after rotating the first direction to a coordinate. -/

@[expose] public section

noncomputable section

open Function MeasureTheory
open scoped ComplexConjugate Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def unitaryRotatedCoordinateSharePair (v w : I → ℂ) (i : I) (U : ComplexUnitary I) : ℝ × ℝ :=
  (unitaryRotatedCoordinateShare v i U, unitaryRotatedCoordinateShare w i U)

theorem continuous_unitaryRotatedCoordinateSharePair (v w : I → ℂ) (i : I) :
    Continuous (unitaryRotatedCoordinateSharePair v w i) :=
  (continuous_unitaryRotatedCoordinateShare v i).prodMk (continuous_unitaryRotatedCoordinateShare w i)

def sphereCoordinateProjectionSharePair {r : ℕ} (a : Fin (r + 1) → ℂ) (x : Fin (r + 1) → ℂ) : ℝ × ℝ :=
  (‖x 0‖ ^ 2, ‖∑ j, conj (a j) * x j‖ ^ 2)

theorem continuous_sphereCoordinateProjectionSharePair {r : ℕ} (a : Fin (r + 1) → ℂ) :
    Continuous (sphereCoordinateProjectionSharePair a) := by
  unfold sphereCoordinateProjectionSharePair
  apply Continuous.prodMk
  · exact (continuous_apply 0).norm.pow 2
  · apply Continuous.pow
    apply Continuous.norm
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)

set_option maxHeartbeats 1600000 in
theorem exists_map_unitaryRotatedCoordinateSharePair_eq_sphere (n : ℕ) {v w : Fin (n + 1) → ℂ}
    (hv : directionLengthSq v = 1) (i : Fin (n + 1)) :
    ∃ a : Fin (n + 1) → ℂ, directionLengthSq a = directionLengthSq w ∧
      a 0 = ∑ j, conj (v j) * w j ∧
      (complexUnitaryHaar (Fin (n + 1))).map (unitaryRotatedCoordinateSharePair v w i) =
        (kernelSphereLaw (Fin (n + 1))).map (sphereCoordinateProjectionSharePair a) := by
  let J := Fin (n + 1)
  let μ := complexUnitaryHaar J
  let e : J → ℂ := Pi.single 0 1
  have he : directionLengthSq e = 1 := by
    simp only [directionLengthSq, e, Pi.single_apply]
    simp_rw [apply_ite (fun z : ℂ ↦ ‖z‖ ^ 2)]
    simp
  obtain ⟨S, hS⟩ := exists_complexUnitary_mulVec_eq he hv
  let a := S.valᴴ *ᵥ w
  have ha : S.val *ᵥ a = w := by
    change S.val *ᵥ (S.valᴴ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, complexUnitary_mul_conjTranspose, Matrix.one_mulVec]
  have haL : directionLengthSq a = directionLengthSq w := by
    apply sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one
    rw [Matrix.conjTranspose_conjTranspose, complexUnitary_mul_conjTranspose]
  have ha0 : a 0 = ∑ j, conj (v j) * w j := by
    have hCol (j : J) : S.val j 0 = v j := by
      have h := congrFun hS j
      simpa [e] using h
    simp [a, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hCol]
    rfl
  refine ⟨a, haL, ha0, ?_⟩
  let F := unitaryRotatedCoordinateSharePair e a i
  have hF : Measurable F := (continuous_unitaryRotatedCoordinateSharePair e a i).measurable
  have hTranslate : unitaryRotatedCoordinateSharePair v w i = F ∘ (· * S) := by
    funext U
    change _ = (‖((U.val * S.val) *ᵥ e) i‖ ^ 2, ‖((U.val * S.val) *ᵥ a) i‖ ^ 2)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS, ha]
    rfl
  have hT := measurePreserving_mul_right μ S
  change μ.map (unitaryRotatedCoordinateSharePair v w i) = _
  rw [hTranslate, ← Measure.map_map hF hT.measurable, hT.map_eq]
  let R (U : ComplexUnitary J) (j : J) := star (U.val i j)
  have hR : Measurable R := Measurable.of_eval fun j ↦ by
    have hRow : Continuous (fun U : ComplexUnitary J ↦ U.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (continuous_star.comp hRow).measurable
  have hRead : F = sphereCoordinateProjectionSharePair a ∘ R := by
    funext U
    apply Prod.ext
    · have h := show (U.val *ᵥ e) i = U.val i 0 by simp [e]
      change ‖(U.val *ᵥ e) i‖ ^ 2 = ‖star (U.val i 0)‖ ^ 2
      rw [h, norm_star]
    · have h : (∑ j, conj (a j) * star (U.val i j)) = conj ((U.val *ᵥ a) i) := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      change ‖(U.val *ᵥ a) i‖ ^ 2 = ‖∑ j, conj (a j) * star (U.val i j)‖ ^ 2
      rw [h, Complex.norm_conj]
  rw [hRead, ← Measure.map_map (continuous_sphereCoordinateProjectionSharePair a).measurable hR,
    show μ.map R = kernelSphereLaw J from map_complexUnitaryHaar_conjugated_row_eq_kernelSphereLaw i]

end NHBandPoisson
