module

public import NHBandPoisson.GinibreClosedHaarHeightReadout
public import NHBandPoisson.GinibreSpectralBridgeGaugedMaximum
public import NHBandPoisson.GinibreBorderPerturbationNorms

/-! The heat-bridge prefix maximum bounds the physical angular height
uniformly in the common Haar factor. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ENNReal NNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "G" => ComplexUnitary (Fin k)
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem norm_ginibreClosedHeightReadout_sub_zero_le (a : G) (γ : J → G) (i : J) :
    ‖(ginibreClosedHeightReadout a γ i).val-(ginibreClosedHeightReadout a γ 0).val‖≤
      ginibreHeatPrefixMaximum γ := by
  let p := ginibreGroupIntervalProduct γ 0 i.val
  have he : (ginibreClosedHeightReadout a γ i).val-(ginibreClosedHeightReadout a γ 0).val=
      a.val*(p.val-(1:M)) := by
    rw [ginibreClosedHeightReadout_zero]
    change (a*ginibreOrderedFinProduct (γ ∘ Fin.castLE i.isLt.le)).val-a.val=_
    rw [← ginibreGroupIntervalProduct_prefix γ i.isLt.le,Matrix.mul_sub,Matrix.mul_one]
    rfl
  rw [he,CStarRing.norm_coe_unitary_mul a]
  have hNorm : ‖p.val-1‖≤ginibreUnitaryChordalLength p := by
    unfold ginibreUnitaryChordalLength ginibreAngularStepEnergy
    apply (Real.le_sqrt (norm_nonneg _) (ginibreHilbertSchmidtSq_nonneg' _)).mpr
    refine (sq_norm_ginibreL2Operator_le_frobenius _).trans_eq ?_
    rw [ginibreComplexFrobeniusSq,ginibreHilbertSchmidtSq_eq_sum,Finset.sum_comm]
  refine hNorm.trans ?_
  let j : Fin (l+1+1) := i.castSucc
  exact Finset.le_sup' (fun j : Fin (l+1+1) ↦
    ginibreUnitaryChordalLength (ginibreGroupIntervalProduct γ 0 j.val)) (Finset.mem_univ j)

theorem lintegral_pow_nonneg_le_of_eLpNorm_ginibre {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (hf₀ : ∀ x, 0≤f x) {p : ℕ} (hp : 0<p)
    {B : ℝ} (hB : 0≤B) (h : eLpNorm f (p:ℝ≥0∞) μ≤ENNReal.ofReal B) :
    (∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ)≤ENNReal.ofReal (B^p) := by
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (μ:=μ) (p:=(p:ℝ≥0))
    (by exact_mod_cast hp.ne') hf.aestronglyMeasurable
  push_cast at hpow
  simp_rw [ENNReal.rpow_natCast,← ofReal_norm,Real.norm_of_nonneg (hf₀ _),← ENNReal.ofReal_pow (hf₀ _)] at hpow
  rw [← hpow,ENNReal.ofReal_pow hB]
  exact pow_le_pow_left' h _

end NHBandPoisson
