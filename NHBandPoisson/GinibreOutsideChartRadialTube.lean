module

public import NHBandPoisson.GinibreOutsideChartRadialIntegral
public import NHBandPoisson.GinibreWishartNormTail

/-! Extend the radial exclusion from a lower cone bound to a
two-sided tube around the identity. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal ComplexOrder BigOperators Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l m n : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "I" => J×F
local notation "P" => Fin (k*l)
local notation "R" => F⊕Fin m

def ginibreWishartTubeFailure (k : ℕ) (ε : ℝ) : Set (Matrix (Fin k) (Fin k) ℂ) :=
  {S | 4*ε≤‖S-1‖}

theorem measurableSet_ginibreWishartTubeFailure (k : ℕ) (ε : ℝ) :
    MeasurableSet (ginibreWishartTubeFailure k ε) := by
  let A := Matrix (Fin k) (Fin k) ℂ
  have hM : Measurable (fun S : A ↦ S-1) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact measurable_id.eval_matrix.sub measurable_const
  have hField : Measurable (fun S : A ↦ fun _ : Fin 1 ↦ S-1) :=
    measurable_pi_iff.mpr (fun _ ↦ hM)
  have hN : Measurable (fun S : A ↦ ‖S-1‖) := by
    have hN₀ : Measurable (fun field : Fin 1→A ↦ ‖field‖) := measurable_ginibreMatrixField_norm
    simpa only [Function.comp_def,pi_norm_const] using hN₀.comp hField
  exact measurableSet_le measurable_const hN

theorem ginibreWishartRadialFailure_subset_tubeFailure_of_isHermitian
    {b ε : ℝ} (hε : 0<ε) (hWidth : (k:ℝ)*(4*ε)≤1-b)
    {S : M} (hS : S.IsHermitian) (hFail : S∈ginibreWishartRadialFailure b) :
    S∈ginibreWishartTubeFailure k ε := by
  exact le_of_not_gt fun h ↦ hFail
    (ginibreMatrix_sub_scalar_posSemidef_of_dist_one S hS (mul_pos (by norm_num) hε) hWidth
      (by simpa only [dist_eq_norm] using h))

set_option maxHeartbeats 3500000 in
theorem lintegral_ginibreRingRedistributed_weightedSite_le (hL : 3≤l+1) (hk : 0<k)
    (d : R≃Site (k+n) (l+1)) (u : ComplexUnitary R)
    (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (B : J→M) (hU : Uᴴ*U=1)
    (hB : ∀ i,(B i).PosDef ∧ B i*B i=schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b,Q (i,a) b=B i a b)
    (z : F→ℂ) (A : M) (Y : J→ComplexUnitary F)
    {e δ qMax c : ℝ} (he : 0≤e) (he₁ : e≤1) (hz : ∀ a,‖z a‖≤e) (hδ : 0<δ)
    (heq : e^2≤qMax) (hc : 0≤c) (hc' : c≤ginibreRingRadialAngularRate k δ qMax)
    (B₁ : Set M)
    (hInclude : ∀ S : M,S.IsHermitian → S∈ginibreWishartRadialFailure (e^2+δ) → S∈B₁)
    (f : (J→M)→ℝ≥0∞) (hf : Measurable f) :
    let W := ((k+n:ℕ):ℝ)
    let q := e^2
    let p := 2*ginibreRingSpecialDimension k l
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    let a := ENNReal.ofReal (Real.exp (c*(n:ℝ)*(8*(k:ℝ)^2)))
    (∫⁻ X : J→M, f (ginibreShiftedRadialField q X)*
      ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)) ≤
      ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α)*
      ENNReal.ofReal (Real.exp (-c*(n:ℝ)*(∑ i,ginibreRingAngularGap Y i)))*
      (ginibreAlignedWishartMass W q k n)^(l+1)*
        ∫⁻ S : J→M, f S*ENNReal.ofReal ((1+‖S‖)^p)*
          (∏ i,ginibreFailureWeight B₁ a (S i))
          ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+n) k) := by
  intro W q p α a
  refine (lintegral_ginibreRingRedistributed_weighted_le hL hk d u Q U B hU hB z A Y
    he he₁ hz hδ heq hc hc' f hf).trans ?_
  apply mul_le_mul' le_rfl
  let μ := ginibreScaledWishartLaw W (k+n) k
  have hW : 0<W := Nat.cast_pos.mpr (Nat.add_pos_left hk n)
  have hμ : IsProbabilityMeasure μ := by
    have hm : Measurable (fun S : M ↦ W⁻¹ • S) := measurable_const_smul _
    exact (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw (k+n) k)
      hm.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure μ := hμ
  have hHerm : ∀ᵐ S : J→M ∂Measure.pi (fun _ : J ↦ μ),∀ i,(S i).IsHermitian := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (μ:=fun _ : J ↦ μ) i).quasiMeasurePreserving.ae
      (ae_ginibreScaledWishartLaw_isHermitian W (k+n) k)
  have ha : 1≤a := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by positivity))
  apply lintegral_mono_ae
  filter_upwards [hHerm] with S hS
  apply mul_le_mul' le_rfl
  apply Finset.prod_le_prod
  intro i _
  change ginibreFailureWeight (ginibreWishartRadialFailure (q+δ)) a (S i)≤
    ginibreFailureWeight B₁ a (S i)
  by_cases hOld : S i∈ginibreWishartRadialFailure (q+δ)
  · have hNew := hInclude (S i) (hS i) hOld
    simp [ginibreFailureWeight,Set.piecewise,hOld,hNew]
  · by_cases hNew : S i∈B₁ <;>
      simp [ginibreFailureWeight,Set.piecewise,hOld,hNew,ha]

end NHBandPoisson
