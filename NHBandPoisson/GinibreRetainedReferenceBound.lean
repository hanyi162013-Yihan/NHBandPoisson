module

public import NHBandPoisson.GinibreRetainedReferenceMass

/-! The retained product reference has mass at most one at every width. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem ginibreFrameNormalizedTrueTangentMeasure_univ_le_one (k l W : ℕ) (q : ℝ) :
    ginibreFrameNormalizedTrueTangentMeasure k l W q univ≤1 := by
  unfold ginibreFrameNormalizedTrueTangentMeasure
  rw [Measure.smul_apply,smul_eq_mul]
  let m := ginibreFrameTrueTangentMeasure k l W q univ
  change m⁻¹*m≤1
  by_cases h₀ : m=0
  · simp [h₀]
  by_cases h₁ : m=⊤
  · simp [h₁]
  · rw [ENNReal.inv_mul_cancel h₀ h₁]

theorem ginibreRetainedReferenceMeasure_univ_le_one (k l W : ℕ) (q d ε : ℝ) :
    let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict
      (ginibreFrameClippingBox (k:=k) (n:=l) ε)
    let ν := (Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))).restrict
      (ginibreScalarWishartTube (k:=k) (l:=l) d)
    (μ.prod ν) univ≤1 := by
  intro μ ν
  let μ₀ := ginibreFrameNormalizedTrueTangentMeasure k l W q
  let ν₀ := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) W
  let _ : IsProbabilityMeasure ν₀ := by unfold ν₀; infer_instance
  let _ : IsFiniteMeasure ν := by unfold ν; infer_instance
  have hμ : μ univ≤1 := (Measure.restrict_le_self (μ:=μ₀) _).trans
    (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W q)
  have hν : ν univ≤1 :=
    (Measure.restrict_le_self (μ:=ν₀) _).trans_eq (measure_univ : ν₀ univ=1)
  rw [← univ_prod_univ,Measure.prod_prod]
  exact (mul_le_mul' hμ hν).trans_eq (one_mul _)

end NHBandPoisson
