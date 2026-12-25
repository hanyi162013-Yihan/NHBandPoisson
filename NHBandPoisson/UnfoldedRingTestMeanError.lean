module

public import NHBandPoisson.UnfoldedRingMean
public import NHBandPoisson.UnfoldedRingDensityRate

/-! The local unfolded density error controls the first moment of
every nonnegative compactly supported test bounded by one. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

set_option maxHeartbeats 950000 in
theorem abs_integral_unfoldedRingTest_sub_volume_le
    {W L : ℕ} (hW : 0<W) (hL : 0<L) (z : ℂ) (hν : 0<bulkMeanDensityLimit W z)
    {g : ℂ→ℝ} (hg : Continuous g) (hgCpt : HasCompactSupport g)
    (hg₀ : ∀ w,0≤g w) (hg₁ : ∀ w,g w≤1)
    {η : ℝ} (hρ : ∀ w,g w≠0 → |unfoldedRingDensity W L z w-1|≤η) :
    let s := Real.sqrt (((W*L:ℕ):ℝ)*bulkMeanDensityLimit W z)
    |(∫ A : BandMatrix W L,∑ j,g ((s:ℂ)*(orderedEigenvalues A j-z)) ∂matrixLaw W L)-
      (∫ w,g w)|≤η*(∫ w,g w) := by
  intro s
  let ν := bulkMeanDensityLimit W z
  let N : ℝ := ((W*L:ℕ):ℝ)
  let d (u : ℂ) := unfoldedRingDensity W L z u
  have hN : 0<N := by
    change (0:ℝ)<((W*L:ℕ):ℝ)
    exact_mod_cast Nat.mul_pos hW hL
  have hs : 0<s := Real.sqrt_pos_of_pos (mul_pos hN hν)
  have hFactor : N/s^2=ν⁻¹ := by
    have hSq : s^2=N*ν := Real.sq_sqrt (mul_nonneg hN.le hν.le)
    rw [hSq]
    field_simp [hN.ne',hν.ne']
  have hd : Continuous d :=
    ((continuous_finiteRingDensity_toReal hW hL).comp
      (continuous_const.add (continuous_id.div_const _))).div_const _
  have hProdCpt : HasCompactSupport (fun w ↦ g w*d w) := hgCpt.mul_right
  have hProd : Integrable (fun w ↦ g w*d w) := (hg.mul hd).integrable_of_hasCompactSupport hProdCpt
  have hI : Integrable g := hg.integrable_of_hasCompactSupport hgCpt
  have hE : (∫ A : BandMatrix W L,∑ j,g ((s:ℂ)*(orderedEigenvalues A j-z)) ∂matrixLaw W L)=
      ∫ w,g w*d w := by
    rw [integral_unfoldedRingTest_eq_meanDensity hW hL hs z hg.measurable hg₀ hg₁]
    change (N/s^2)*(∫ w,g w*(finiteRingDensity W L (z+w/(s:ℂ))).toReal)=_
    rw [hFactor,← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    change ν⁻¹*(g w*(finiteRingDensity W L (z+w/(s:ℂ))).toReal)=
      g w*((finiteRingDensity W L (z+w/(s:ℂ))).toReal/ν)
    ring
  rw [hE,← integral_sub hProd hI,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hI.const_mul η)
  apply ae_of_all
  intro w
  by_cases hw : g w=0
  · simp only [hw,zero_mul,sub_zero,norm_zero,mul_zero,le_refl]
  · change ‖g w*d w-g w‖≤η*g w
    rw [show g w*d w-g w=g w*(d w-1) by ring,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hg₀ _)]
    exact (mul_le_mul_of_nonneg_left (hρ w hw) (hg₀ w)).trans_eq (mul_comm _ _)

end NHBandPoisson
