module

public import NHBandPoisson.CenteredBridgeEnergyCDFSeries

/-! The first positive Gaussian term determines the complete leading
small-energy asymptotic, including the inverse square-root prefactor. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace NHBandPoisson

private theorem tendsto_centeredBridgeEnergy_normalizedSeries {q : ℝ} (hq : q < 1) :
    let b := centeredBridgeEnergyCDFSeriesParameter q
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, Real.exp (-((b n)^2-(b 0)^2)/x))
      (𝓝[>] 0) (𝓝 1) := by
  intro b
  let d := quadraticRingCenteredBridgeEnergyRootScale q
  let r (x : ℝ) := Real.exp (-d^2/x)
  let F (x : ℝ) (n : ℕ) := Real.exp (-((b n)^2-(b 0)^2)/x)
  have hd : 0 < d := quadraticRingCenteredBridgeEnergyRootScale_pos hq
  have hExp : Tendsto r (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos (sq_pos_of_pos hd))).comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop))
    simpa only [r,Function.comp_def,div_eq_mul_inv,id_eq] using h
  have hUpper : Tendsto (fun x ↦ (1-r x)⁻¹) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h := hExp.const_sub (1:ℝ)
    rw [sub_zero] at h
    simpa only [inv_one] using h.inv₀ one_ne_zero
  have hBound (x : ℝ) (hx : 0 < x) :
      1 ≤ (∑' n, F x n) ∧ (∑' n, F x n) ≤ (1-r x)⁻¹ := by
    have hr : r x < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hd)) hx)
    have hR := hasSum_geometric_of_lt_one (Real.exp_nonneg (-d^2/x)) hr
    have hNonneg (n : ℕ) : 0 ≤ F x n := Real.exp_nonneg _
    have hLe (n : ℕ) : F x n ≤ (r x)^n := by
      unfold F r
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      rw [show (n:ℝ)*(-d^2/x) = -(d^2*n)/x by ring]
      exact div_le_div_of_nonneg_right (neg_le_neg (centeredBridgeEnergyCDFSeriesParameter_sq_sub_ge q n)) hx.le
    have hS := hR.summable.of_nonneg_of_le hNonneg hLe
    have hLow := hS.sum_le_tsum {0} (fun n _ ↦ hNonneg n)
    have hU := hS.tsum_le_tsum hLe hR.summable
    refine ⟨?_,hU.trans_eq hR.tsum_eq⟩
    simpa only [Finset.sum_singleton,F,sub_self,neg_zero,zero_div,Real.exp_zero] using hLow
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (hPos.mono fun x hx ↦ (hBound x hx).1) (hPos.mono fun x hx ↦ (hBound x hx).2)

theorem tendsto_sqrt_mul_exp_mul_cdf_quadraticRingCenteredBridgeEnergyLaw
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    let d := quadraticRingCenteredBridgeEnergyRootScale q
    Tendsto (fun x : ℝ ↦ Real.sqrt x*Real.exp ((d^2/4)/x)*
      cdf (quadraticRingCenteredBridgeEnergyLaw q hq hq' : Measure ℝ) x)
      (𝓝[>] 0) (𝓝 (2*d/Real.sqrt Real.pi)) := by
  intro d
  let b := centeredBridgeEnergyCDFSeriesParameter q
  have hB : (b 0)^2 = d^2/4 := by
    simp only [b,centeredBridgeEnergyCDFSeriesParameter,Nat.cast_zero,mul_zero,zero_add,one_mul,d]
    ring
  have h := (tendsto_centeredBridgeEnergy_normalizedSeries hq').const_mul (2*d/Real.sqrt Real.pi)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin] with x hx
  rw [cdf_quadraticRingCenteredBridgeEnergyLaw_eq_tsum hq hq' hx]
  change 2*d/Real.sqrt Real.pi*(∑' n : ℕ, Real.exp (-((b n)^2-(b 0)^2)/x)) =
    Real.sqrt x*Real.exp ((d^2/4)/x)*(2*d/(Real.sqrt Real.pi*Real.sqrt x)*
      ∑' n : ℕ, Real.exp (-(b n)^2/x))
  have he : Real.sqrt x*Real.exp ((d^2/4)/x)*(2*d/(Real.sqrt Real.pi*Real.sqrt x)) =
      2*d/Real.sqrt Real.pi*Real.exp ((d^2/4)/x) := by
    field_simp [(Real.sqrt_pos.mpr hx).ne',(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [← mul_assoc,he,mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← Real.exp_add,hB]
  congr 1
  ring

theorem tendsto_sqrt_mul_exp_mul_cdf_quadraticRingCenteredBridgeEnergyLaw_origin :
    Tendsto (fun x : ℝ ↦ Real.sqrt x*Real.exp ((3/16)/x)*
      cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ) x)
      (𝓝[>] 0) (𝓝 (Real.sqrt (3/Real.pi))) := by
  let d := quadraticRingCenteredBridgeEnergyRootScale 0
  have hD : d = Real.sqrt 3/2 := by
    unfold d quadraticRingCenteredBridgeEnergyRootScale
    rw [show (1/(2*(1-(0:ℝ))/3))/2 = 3/(2:ℝ)^2 by norm_num,
      Real.sqrt_div (by norm_num),Real.sqrt_sq (by norm_num)]
  have hD₂ : d^2/4 = 3/16 := by
    rw [hD,div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have hPref : 2*d/Real.sqrt Real.pi = Real.sqrt (3/Real.pi) := by
    rw [hD,Real.sqrt_div (by norm_num)]
    ring
  have h := tendsto_sqrt_mul_exp_mul_cdf_quadraticRingCenteredBridgeEnergyLaw le_rfl zero_lt_one
  change Tendsto (fun x : ℝ ↦ Real.sqrt x*Real.exp ((d^2/4)/x)*
    cdf (quadraticRingCenteredBridgeEnergyLaw 0 le_rfl zero_lt_one : Measure ℝ) x)
      (𝓝[>] 0) (𝓝 (2*d/Real.sqrt Real.pi)) at h
  rwa [hD₂,hPref] at h

end NHBandPoisson
