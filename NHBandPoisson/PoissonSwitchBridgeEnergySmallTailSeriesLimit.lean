module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailScaledSeries
public import NHBandPoisson.ReciprocalGaussianGammaFactorLimit
public import Mathlib.Analysis.Normed.Group.Tannery

/-! After division by the leading exponential, the first term survives
and the remaining positive series tends to zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample


theorem poissonSwitchBridgeEnergySeriesPrefactor :
    Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)*
      (1/(Real.sqrt Real.pi*Real.sqrt (poissonSwitchBridgeEnergySmallTailSeriesParameter 0))) =
      2*Real.sqrt 2/Real.sqrt Real.pi := by
  let k := poissonSwitchBridgeEnergyLaplaceRootScale
  have hk : 0 < k := poissonSwitchBridgeEnergyLaplaceRootScale_pos
  have hK : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hB : poissonSwitchBridgeEnergySmallTailSeriesParameter 0 = k/4 := by
    unfold poissonSwitchBridgeEnergySmallTailSeriesParameter k
    norm_num
    ring
  change Real.sqrt (2*k)*(1/(Real.sqrt Real.pi*Real.sqrt (poissonSwitchBridgeEnergySmallTailSeriesParameter 0))) = _
  rw [hB,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_div hk.le,show Real.sqrt (4:ℝ) = 2 by norm_num]
  field_simp [hK.ne',hπ.ne']

set_option maxHeartbeats 6500000 in
theorem tendsto_exp_mul_poissonSwitchBridgeEnergySmallTailSeries :
    let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
    Tendsto (fun x : ℝ ↦ Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal)
      (𝓝[>] 0) (𝓝 (2*Real.sqrt 2/Real.sqrt Real.pi)) := by
  intro β
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
  let Z := 1/(Real.sqrt Real.pi*Real.sqrt (b 0))
  let r := Real.exp (-8*β)
  let C := reciprocalSqrtSeriesCoefficient
  let F := poissonSwitchBridgeEnergyScaledSmallTailTerm
  let G (n : ℕ) := if n = 0 then Z else 0
  have hb (n : ℕ) : 0 < b n := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos n
  have hβ : 0 < β := sq_pos_of_pos (hb 0)
  have hr₀ : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hZ : 0 ≤ Z := by unfold Z; positivity [hb 0]
  have hS : Summable (fun n ↦ C n*r^n*Z) := (hasSum_reciprocalSqrtSeries hr₀ hr₁).summable.mul_right _
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with x hx h1
    exact ⟨hx,h1.le⟩
  have hF₀ (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ F x n :=
    mul_nonneg (mul_nonneg (reciprocalSqrtSeriesCoefficient_pos n).le (Real.exp_pos _).le)
      (reciprocalGaussianGammaFactor_bounds (hb n) hx).1
  have hBound (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) (n : ℕ) : ‖F x n‖ ≤ C n*r^n*Z := by
    have hd := poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge n
    have hd₀ : 0 ≤ (b n)^2-β := (mul_nonneg (by positivity [hβ]) (Nat.cast_nonneg n)).trans hd
    have hd' : 8*β*(n:ℝ) ≤ ((b n)^2-β)/x :=
      hd.trans ((le_div_iff₀ hx.1).mpr
        ((mul_le_mul_of_nonneg_left hx.2 hd₀).trans_eq (mul_one _)))
    have hE : Real.exp ((β-(b n)^2)/x) ≤ r^n := by
      unfold r
      rw [← Real.exp_nat_mul,show (β-(b n)^2)/x = -(((b n)^2-β)/x) by ring]
      exact Real.exp_le_exp.mpr (by linarith only [hd'])
    have hB : b 0 ≤ b n := by
      unfold b poissonSwitchBridgeEnergySmallTailSeriesParameter
      have hk := poissonSwitchBridgeEnergyLaplaceRootScale_pos
      exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hk.le
    have hFac := (reciprocalGaussianGammaFactor_bounds (hb n) hx.1.le).2
    have hFac' : 1/(Real.sqrt Real.pi*Real.sqrt (b n)) ≤ Z :=
      div_le_div_of_nonneg_left zero_le_one (by positivity [hb 0])
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _))
    rw [Real.norm_of_nonneg (hF₀ x hx.1.le n)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hE (reciprocalSqrtSeriesCoefficient_pos n).le)
      (hFac.trans hFac') (reciprocalGaussianGammaFactor_bounds (hb n) hx.1.le).1
      (mul_nonneg (reciprocalSqrtSeriesCoefficient_pos n).le (pow_nonneg hr₀ _))
  have hPoint (n : ℕ) : Tendsto (fun x ↦ F x n) (𝓝[>] 0) (𝓝 (G n)) := by
    by_cases hn : n = 0
    · subst n
      have hβ' : β = (b 0)^2 := rfl
      simpa only [F,poissonSwitchBridgeEnergyScaledSmallTailTerm,G,C,hβ',reciprocalSqrtSeriesCoefficient_zero,sub_self,zero_div,Real.exp_zero,
        one_mul,ite_eq_left rfl] using tendsto_reciprocalGaussianGammaFactor_nhdsGT_zero (hb 0)
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hd := poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge n
    have hD : 0 < 8*β*(n:ℝ) := mul_pos (mul_pos (by norm_num) hβ) hn₀
    have hneg : β-(b n)^2 < 0 := sub_neg.mpr (sub_pos.mp (hD.trans_le hd))
    have hE : Tendsto (fun x : ℝ ↦ Real.exp ((β-(b n)^2)/x)) (𝓝[>] 0) (𝓝 0) := by
      have h := Real.tendsto_exp_atBot.comp ((tendsto_id.const_mul_atTop_of_neg hneg).comp
        (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop))
      refine h.congr fun x ↦ ?_
      change Real.exp ((β-(b n)^2)*x⁻¹) = Real.exp ((β-(b n)^2)/x)
      rw [div_eq_mul_inv]
    have hh := (hE.const_mul (C n)).mul (tendsto_reciprocalGaussianGammaFactor_nhdsGT_zero (hb n))
    simpa only [F,poissonSwitchBridgeEnergyScaledSmallTailTerm,β,b,C,G,ite_eq_right hn,mul_zero,zero_mul] using hh
  have hL := tendsto_tsum_of_dominated_convergence hS hPoint (hX.mono fun x hx n ↦ hBound x hx n)
  have hG : (∑' n, G n) = Z := by simp [G]
  rw [hG] at hL
  have hMain := hL.const_mul K
  rw [show K*Z = 2*Real.sqrt 2/Real.sqrt Real.pi from poissonSwitchBridgeEnergySeriesPrefactor] at hMain
  refine hMain.congr' ?_
  filter_upwards [hX] with x hx
  exact (exp_mul_poissonSwitchBridgeEnergySmallTailSeries_eq_tsum hx.1
    (hS.of_norm_bounded (hBound x hx))).symm

end NHBandPoisson.PlanarPoissonSample
