module

public import NHBandPoisson.UnitaryRowFrameExtension
public import NHBandPoisson.ConditionalProductVariation

/-! Right-unitary invariance and support on orthonormal row frames
characterize the law of the corresponding rows of a Haar unitary. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem unitaryRowFrame_mul (e : I ↪ J) (U V : ComplexUnitary J) :
    unitaryRowFrame e (U * V) = unitaryRowFrame e U * V.val := rfl

theorem map_complexUnitaryHaar_right_rowFrame
    (e : I ↪ J) (R : Matrix I J ℂ) (hR : R * Rᴴ = 1) :
    (complexUnitaryHaar J).map (fun U : ComplexUnitary J ↦ R * U.val) =
      (complexUnitaryHaar J).map (unitaryRowFrame e) := by
  obtain ⟨V, hV⟩ := exists_unitaryRowFrame_eq e R hR
  let ν := complexUnitaryHaar J
  have hL := measurePreserving_mul_left ν V
  have hEq : (fun U : ComplexUnitary J ↦ R * U.val) = unitaryRowFrame e ∘ (V * ·) := by
    funext U
    rw [Function.comp_apply, unitaryRowFrame_mul, hV]
  rw [hEq, ← Measure.map_map (continuous_unitaryRowFrame e).measurable hL.measurable, hL.map_eq]

set_option maxHeartbeats 2400000 in
theorem eq_map_unitaryRowFrame_of_prob_right_invariant
    (e : I ↪ J) (μ : Measure (Matrix I J ℂ)) [IsProbabilityMeasure μ]
    (hSupport : ∀ᵐ R ∂μ, R * Rᴴ = 1)
    (hInv : ∀ U : ComplexUnitary J, μ.map (fun R ↦ R * U.val) = μ) :
    μ = (complexUnitaryHaar J).map (unitaryRowFrame e) := by
  let A := Matrix I J ℂ
  let ν := complexUnitaryHaar J
  let τ := ν.map (unitaryRowFrame e)
  let F (p : A × ComplexUnitary J) := p.1 * p.2.val
  have hF : Measurable F := (continuous_fst.matrix_mul (continuous_subtype_val.comp continuous_snd)).measurable
  have hMap : (μ.prod ν).map F = μ := map_prod_stateEndomorphism_of_invariant μ ν F hF hInv
  ext S hS
  have hFibre : ∀ᵐ R ∂μ, ν (Prod.mk R ⁻¹' (F ⁻¹' S)) = τ S := by
    filter_upwards [hSupport] with R hR
    have hRMeas : Measurable (fun U : ComplexUnitary J ↦ R * U.val) :=
      (continuous_const.matrix_mul continuous_subtype_val).measurable
    change ν ((fun U : ComplexUnitary J ↦ R * U.val) ⁻¹' S) = τ S
    rw [← Measure.map_apply hRMeas hS, map_complexUnitaryHaar_right_rowFrame e R hR]
  calc
    μ S = (μ.prod ν) (F ⁻¹' S) := by rw [← Measure.map_apply hF hS, hMap]
    _ = ∫⁻ R, ν (Prod.mk R ⁻¹' (F ⁻¹' S)) ∂μ := Measure.prod_apply (hF hS)
    _ = ∫⁻ _ : A, τ S ∂μ := lintegral_congr_ae hFibre
    _ = τ S := by rw [lintegral_const, measure_univ, mul_one]

end NHBandPoisson
