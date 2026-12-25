module

public import NHBandPoisson.UnitaryHaarSymmetries
public import NHBandPoisson.KernelSphereProjectionProducts

/-! For two directions rotated by the same Haar unitary, the mixed same-row
moment is determined by the squared overlap of the directions. -/

@[expose] public section

noncomputable section

open Function MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def unitaryRotatedCoordinateShare (v : I → ℂ) (i : I) (U : ComplexUnitary I) : ℝ :=
  ‖(U.val *ᵥ v) i‖ ^ 2

theorem continuous_unitaryRotatedCoordinateShare (v : I → ℂ) (i : I) :
    Continuous (unitaryRotatedCoordinateShare v i) :=
  ((continuous_apply i).comp (continuous_subtype_val.matrix_mulVec continuous_const)).norm.pow 2

theorem integral_unitaryRotatedCoordinateShare (n : ℕ) {v : Fin (n + 1) → ℂ}
    (hv : directionLengthSq v = 1) (i : Fin (n + 1)) :
    (∫ U, unitaryRotatedCoordinateShare v i U ∂complexUnitaryHaar (Fin (n + 1))) = 1 / (n + 1 : ℝ) := by
  have hS : Measurable (fun z : Fin (n + 1) → ℂ ↦ ‖z i‖ ^ 2) := by fun_prop
  have hm : Measurable (fun U : ComplexUnitary (Fin (n + 1)) ↦ U.val *ᵥ v) :=
    (continuous_subtype_val.matrix_mulVec continuous_const).measurable
  have h := integral_map (μ := complexUnitaryHaar (Fin (n + 1))) hm.aemeasurable hS.aestronglyMeasurable
  rw [map_complexUnitaryHaar_mulVec_eq_kernelSphereLaw hv] at h
  exact h.symm.trans (integral_kernelSphere_coordinate_sq n i)

set_option maxHeartbeats 1600000 in
theorem integral_unitaryRotatedCoordinateShare_mul_same_row (n : ℕ) {v : Fin (n + 1) → ℂ}
    (hv : directionLengthSq v = 1) (w : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w i U
      ∂complexUnitaryHaar (Fin (n + 1))) =
      (directionLengthSq w + ‖∑ j, conj (v j) * w j‖ ^ 2) / ((n + 1 : ℝ) * (n + 2)) := by
  let I := Fin (n + 1)
  let μ := complexUnitaryHaar I
  let e : I → ℂ := Pi.single 0 1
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
    have hCol (j : I) : S.val j 0 = v j := by
      have h := congrFun hS j
      simpa [e] using h
    simp [a, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, hCol]
    rfl
  let F (U : ComplexUnitary I) := unitaryRotatedCoordinateShare e i U * unitaryRotatedCoordinateShare a i U
  have hF : Measurable F := ((continuous_unitaryRotatedCoordinateShare e i).mul
    (continuous_unitaryRotatedCoordinateShare a i)).measurable
  have hTranslate : ∀ U : ComplexUnitary I,
      F (U * S) = unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w i U := by
    intro U
    change ‖((U.val * S.val) *ᵥ e) i‖ ^ 2 * ‖((U.val * S.val) *ᵥ a) i‖ ^ 2 = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS, ha]
    rfl
  have hT := measurePreserving_mul_right μ S
  have hTransfer : (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w i U ∂μ) =
      ∫ U, F U ∂μ := by
    simp_rw [← hTranslate]
    rw [← integral_map hT.aemeasurable hF.aestronglyMeasurable, hT.map_eq]
  change (∫ U, unitaryRotatedCoordinateShare v i U * unitaryRotatedCoordinateShare w i U ∂μ) = _
  rw [hTransfer, ← haL, ← ha0]
  let R (U : ComplexUnitary I) (j : I) := star (U.val i j)
  let G (z : I → ℂ) := ‖z 0‖ ^ 2 * ‖∑ j, conj (z j) * a j‖ ^ 2
  have hR : Measurable R := Measurable.of_eval fun j ↦ by
    have hRow : Continuous (fun U : ComplexUnitary I ↦ U.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    exact (continuous_star.comp hRow).measurable
  have hG : Measurable G := by dsimp [G]; fun_prop
  have hEq (U : ComplexUnitary I) : F U = G (R U) := by
    have heU : (U.val *ᵥ e) i = U.val i 0 := by simp [e]
    change ‖(U.val *ᵥ e) i‖ ^ 2 * ‖(U.val *ᵥ a) i‖ ^ 2 =
      ‖star (U.val i 0)‖ ^ 2 * ‖∑ j, conj (star (U.val i j)) * a j‖ ^ 2
    rw [heU]
    simp [Matrix.mulVec, dotProduct]
  simp_rw [hEq]
  rw [← integral_map hR.aemeasurable hG.aestronglyMeasurable,
    show μ.map R = kernelSphereLaw I from map_complexUnitaryHaar_conjugated_row_eq_kernelSphereLaw i]
  exact integral_kernelSphere_coordinate_sq_mul_projection_sq n 0 a

end NHBandPoisson
