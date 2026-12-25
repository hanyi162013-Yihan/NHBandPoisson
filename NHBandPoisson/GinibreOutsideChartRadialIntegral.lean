module

public import NHBandPoisson.GinibreOutsideChartIntegrand
public import NHBandPoisson.GinibreRedistributedPolarIntegral

/-! Integrate the separated envelope after the exact aligned radial tilt. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal NNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l n m : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "I" => J × F
local notation "P" => Fin (k*l)
local notation "R" => F ⊕ Fin m

def ginibreShiftedRadialField (q : ℝ) (X : J → M) : J → M :=
  fun i ↦ X i+(q:ℂ) • (1:M)

theorem measurable_ginibreShiftedRadialField (q : ℝ) :
    Measurable (ginibreShiftedRadialField (k:=k) (l:=l) q) := by
  have h : Measurable (fun S₀ : M ↦ S₀+(q:ℂ) • (1:M)) := (continuous_id.add continuous_const).measurable
  exact measurable_pi_iff.mpr (fun i ↦ h.comp (measurable_pi_apply i))

set_option maxHeartbeats 3500000 in
/-- The absolute radial integral is bounded by an aligned Wishart integral with a shifted mark. -/
theorem lintegral_ginibreRingRedistributed_weighted_le (hL : 3 ≤ l+1) (hk : 0 < k)
    (d : R ≃ Site (k+n) (l+1)) (u : ComplexUnitary R)
    (Q : Matrix I F ℂ) (U : Matrix I P ℂ) (B : J → M) (hU : Uᴴ*U=1)
    (hB : ∀ i, (B i).PosDef ∧ B i*B i = schurFlagRingBlockMass d (schurFlagUnitaryColumns u) i ∧
      ∀ a b, Q (i,a) b = B i a b)
    (z : F → ℂ) (A : M) (Y : J → ComplexUnitary F)
    {e δ qMax c : ℝ} (he : 0 ≤ e) (he₁ : e ≤ 1) (hz : ∀ a, ‖z a‖ ≤ e) (hδ : 0 < δ)
    (heq : e^2 ≤ qMax) (hc : 0 ≤ c) (hc' : c ≤ ginibreRingRadialAngularRate k δ qMax)
    (f : (J → M) → ℝ≥0∞) (hf : Measurable f) :
    let W : ℝ := (k+n:ℕ)
    let q := e^2
    let p := 2*ginibreRingSpecialDimension k l
    let α := schurFlagRingSchurCost d (schurFlagUnitaryColumns u) A
    let a := ENNReal.ofReal (Real.exp (c*(n:ℝ)*(8*(k:ℝ)^2)))
    let P₀ := ginibreWishartRadialFailure (k:=k) (q+δ)
    (∫⁻ X : J → M, f (ginibreShiftedRadialField q X) *
      ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖
      ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W k k)) ≤
      ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α) *
      ENNReal.ofReal (Real.exp (-c*(n:ℝ)*(∑ i, ginibreRingAngularGap Y i))) *
      (ginibreAlignedWishartMass W q k n)^(l+1) *
      ∫⁻ S : J → M, f S*ENNReal.ofReal ((1+‖S‖)^p)*
        (∏ i, ginibreFailureWeight P₀ a (S i))
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+n) k) := by
  intro W q p α a P₀
  let ν := ginibreScaledWishartLaw W k k
  let μ := Measure.pi (fun _ : J ↦ ν)
  let μ' := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw W (k+n) k)
  let T := ginibreShiftedRadialField (k:=k) (l:=l) q
  let K := ENNReal.ofReal (ginibreRingSpecialEnvelopeScale k l q α) *
    ENNReal.ofReal (Real.exp (-c*(n:ℝ)*(∑ i, ginibreRingAngularGap Y i)))
  let g (S : J → M) := f S*ENNReal.ofReal ((1+‖S‖)^p)*(∏ i, ginibreFailureWeight P₀ a (S i))
  have hW₀ : 0 < k+n := by omega
  have hW : 0 < W := by
    change (0:ℝ) < ((k+n:ℕ):ℝ)
    exact_mod_cast hW₀
  have hK : K≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hg : Measurable g := by
    have hPower : Measurable (fun S : J → M ↦ ENNReal.ofReal ((1+‖S‖)^p)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_ginibreMatrixField_norm).pow_const p)
    have hSite := measurable_ginibreFailureWeight (measurableSet_ginibreWishartRadialFailure (k:=k) (q+δ)) a
    exact (hf.mul hPower).mul (Finset.measurable_prod _ (fun i _ ↦ hSite.comp (measurable_pi_apply i)))
  have hPD (i : J) : ∀ᵐ X : J → M ∂μ, (X i).PosDef := by
    let W' : ℝ≥0 := (k+n:ℕ)
    have hW' : 0 < W' := by
      change (0:ℝ≥0) < ((k+n:ℕ):ℝ≥0)
      exact_mod_cast hW₀
    have h := ae_ginibreScaledWishartLaw_posDef (k:=k) W' hW'
    change ∀ᵐ X ∂ν, X.PosDef at h
    have hProb : IsProbabilityMeasure ν := by
      have hS : Measurable (fun S₀ : M ↦ (W⁻¹:ℝ) • S₀) := (continuous_id.const_smul W⁻¹).measurable
      exact (Measure.isProbabilityMeasure_map_iff (μ:=complexWishartLaw k k) hS.aemeasurable).mpr inferInstance
    exact (measurePreserving_eval (μ := fun _ : J ↦ ν) i).quasiMeasurePreserving.ae h
  have hPSD : ∀ᵐ X : J → M ∂μ, ∀ i, (X i).PosSemidef :=
    (ae_all_iff.mpr hPD).mono (fun _ h i ↦ (h i).posSemidef)
  change (∫⁻ X : J → M, f (T X)*ENNReal.ofReal ‖ginibreRingRedistributedIntegrand z A Q U X Y n‖ ∂μ) ≤
    K * (ginibreAlignedWishartMass W q k n)^(l+1)*∫⁻ S, g S ∂μ'
  calc
    _ ≤ ∫⁻ X : J → M, K*((∏ i, ginibreAlignedWishartWeight q n (X i))*g (T X)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hPSD] with X hX
      have h := ofReal_norm_ginibreRingRedistributedIntegrand_le hL hk d u Q U B hU hB
        z A X Y hX he he₁ hz hδ heq hc hc'
      refine (mul_le_mul' le_rfl h).trans_eq ?_
      unfold K g T ginibreShiftedRadialField
      dsimp only [q,p,α,a,P₀]
      ac_rfl
    _ = K*((ginibreAlignedWishartMass W q k n)^(l+1)*
        ∫⁻ S : J → M in univ.pi (fun _ : J ↦ ginibreWishartShiftedCone q), g S ∂μ') := by
      rw [lintegral_const_mul' _ _ hK]
      change K*(∫⁻ X : J → M, (∏ i, ginibreAlignedWishartWeight q n (X i))*g (T X) ∂μ) = _
      rw [show (∫⁻ X : J → M, (∏ i, ginibreAlignedWishartWeight q n (X i))*g (T X) ∂μ) =
        _ from lintegral_ginibreAlignedWishartField W q hW (sq_nonneg e) n hg,Fintype.card_fin]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

end NHBandPoisson
