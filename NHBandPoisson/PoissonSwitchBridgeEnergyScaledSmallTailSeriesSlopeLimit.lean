module

public import NHBandPoisson.PoissonSwitchBridgeEnergyScaledSmallTailSeriesSlope

/-! The derivative of the regularized series is negligible after
multiplication by the small positive threshold. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 5100000 in
theorem tendsto_mul_poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope :
    Tendsto (fun x : ℝ ↦ x*poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let β := (b 0)^2
  let δ := 3/(16*β)
  let Z := 1/(Real.sqrt Real.pi*Real.sqrt (b 0))
  let B := (2+δ)*Z
  let c := reciprocalSqrtSeriesCoefficient
  let q := Real.exp (-4*β)
  let F (x : ℝ) (n : ℕ) := x*poissonSwitchBridgeEnergyScaledSmallTailTermSlope x n
  have hb : 0 < b 0 := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0
  have hβ : 0 < β := sq_pos_of_pos hb
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hA : Summable (fun n ↦ B*(c n*q^n)) :=
    (hasSum_reciprocalSqrtSeries (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).summable.mul_left _
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with x hx h1
    exact ⟨hx,h1.le⟩
  have hBound (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) (n : ℕ) :
      ‖F x n‖ ≤ B*c n*Real.exp (-((b n)^2-β)/(2*x)) := by
    have hX : 0 < x := hx.1
    let e := Real.exp (-((b n)^2-β)/(2*x))
    have hE : 0 ≤ e := (Real.exp_pos _).le
    have hc : 0 ≤ c n := (reciprocalSqrtSeriesCoefficient_pos n).le
    have hs := norm_poissonSwitchBridgeEnergyScaledSmallTailTermSlope_le hX n
    change ‖poissonSwitchBridgeEnergyScaledSmallTailTermSlope x n‖ ≤ (2/x+δ)*Z*c n*e at hs
    unfold F
    rw [norm_mul,Real.norm_of_nonneg hX.le]
    calc
      _ ≤ x*((2/x+δ)*Z*c n*e) := mul_le_mul_of_nonneg_left hs hX.le
      _ = (2+δ*x)*Z*c n*e := by field_simp [hX.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_right hδ hx.2)) hZ) hc) hE
  have hUniform : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ n, ‖F x n‖ ≤ B*(c n*q^n) := by
    filter_upwards [hX] with x hx n
    have hE : Real.exp (-((b n)^2-β)/(2*x)) ≤ q^n := by
      simpa only [q,div_one] using exp_poissonSwitchBridgeEnergySeriesParameter_sq_gap_le_geometric hx.1 hx.2 n
    refine (hBound x hx n).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hE (by positivity [(reciprocalSqrtSeriesCoefficient_pos n).le])
  have hPoint (n : ℕ) : Tendsto (fun x : ℝ ↦ F x n) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    by_cases hn : n = 0
    · subst n
      have h := (continuous_id.mul_const (δ*Z)).continuousAt (x:=(0:ℝ)).tendsto
      simp only [id_eq,zero_mul] at h
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (h.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
      filter_upwards [hX] with x hx
      unfold F
      rw [norm_mul,Real.norm_of_nonneg hx.1.le,poissonSwitchBridgeEnergyScaledSmallTailTermSlope_zero,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_reciprocalGaussianGammaFactorSlope_le hb hx.1) hx.1.le
    · have hGap := poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge n
      have hD : 0 < (b n)^2-β := (show 0 < 8*β*(n:ℝ) by positivity [Nat.pos_of_ne_zero hn]).trans_le hGap
      have hE : Tendsto (fun x : ℝ ↦ Real.exp (-((b n)^2-β)/(2*x))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.comp
          ((tendsto_id.const_mul_atTop_of_neg (show -((b n)^2-β)/2 < 0 by linarith)).comp
            (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop))
        refine h.congr fun x ↦ ?_
        change Real.exp ((-((b n)^2-β)/2)*x⁻¹) = _
        rw [← div_eq_mul_inv,div_div]
      have h := hE.const_mul (B*c n)
      rw [mul_zero] at h
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hX.mono fun x hx ↦ hBound x hx n) h
  have h := tendsto_tsum_of_dominated_convergence hA hPoint hUniform
  rw [tsum_zero] at h
  refine h.congr fun x ↦ ?_
  unfold F poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope
  rw [tsum_mul_left]

end NHBandPoisson.PlanarPoissonSample
