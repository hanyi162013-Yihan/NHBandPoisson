module

public import NHBandPoisson.PoissonSwitchBlockingGaussianLimit
public import NHBandPoisson.PoissonSwitchBlockingPredecessor
public import NHBandPoisson.PoissonSwitchCountRealMoments

/-! The Gaussian limit holds along all real observation lengths.
The centered count on the short remainder between adjacent blocking
lengths has vanishing variance after normalization. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonCenteredSwitchCount_eq {r : ℝ} (hr : 0 ≤ r) (p : State) :
    poissonCenteredSwitchCount r p = (poissonLineSwitchCountReal r p-(4/Real.pi)*r)/Real.sqrt r := by
  simp only [poissonCenteredSwitchCount,centeredObservation,poissonLineSwitchCountScaled,integral_const_mul,
    integral_poissonLineSwitchCountReal hr,← mul_sub,div_eq_inv_mul]

private theorem tendsto_variance_poissonLineSwitchCountScaled_sub_predecessor :
    Tendsto (fun r : ℝ ↦ Var[poissonLineSwitchCountScaled r -
      poissonLineSwitchCountScaled (poissonSwitchBlockingLength (poissonSwitchBlockingPredecessor r):ℝ);law])
      atTop (𝓝 0) := by
  let s (r : ℝ) := (poissonSwitchBlockingLength (poissonSwitchBlockingPredecessor r):ℝ)
  let X := poissonLineSwitchCountScaled
  let c (r : ℝ) := Real.sqrt (s r/r)-1
  have hs₀ (r : ℝ) : 0 ≤ s r := Nat.cast_nonneg _
  have hs : Tendsto s atTop atTop :=
    tendsto_cast_poissonSwitchBlockingLength.comp tendsto_poissonSwitchBlockingPredecessor
  have hS : Tendsto (fun r ↦ s r/r) atTop (𝓝 1) := tendsto_poissonSwitchBlockingPredecessor_length_div_self
  have hC : Tendsto c atTop (𝓝 0) := by
    simpa only [c,Function.comp_apply,Real.sqrt_one,sub_self] using
      ((Real.continuous_sqrt.tendsto 1).comp hS).sub_const (1:ℝ)
  have hSVar : Tendsto (fun r ↦ Var[X (s r);law]) atTop (𝓝 poissonSwitchVarianceRate) := by
    simp_rw [X,variance_poissonLineSwitchCountScaled (hs₀ _)]
    exact tendsto_poissonLineSwitchCountReal_varianceRate.comp hs
  have hTailRatio : Tendsto (fun r ↦ (r-s r+1)/r) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub hS).add
      (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0))
    simp only [sub_self,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    field_simp [hr.ne']
  obtain ⟨C,hCpos,hCV⟩ := exists_variance_poissonLineSwitchCountReal_le_affine
  have hUpper : Tendsto (fun r ↦ 2*C*((r-s r+1)/r)+2*(c r)^2*Var[X (s r);law]) atTop (𝓝 0) := by
    have h := (hTailRatio.const_mul (2*C)).add (((hC.pow 2).const_mul 2).mul hSVar)
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero] using h
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ variance_nonneg _ _) _ hUpper
  filter_upwards [eventually_gt_atTop (0:ℝ),hs.eventually (eventually_gt_atTop (0:ℝ))] with r hr hSp
  have hSR : s r ≤ r := (poissonSwitchBlockingPredecessor_bounds hr.le).1
  let D (p : State) := (Real.sqrt r)⁻¹ * poissonSwitchCountRealBetween (s r) r p
  let W (p : State) := c r * X (s r) p
  have hD : MemLp D 2 law := (memLp_poissonSwitchCountRealBetween (hs₀ r) hSR).const_mul _
  have hW : MemLp W 2 law := (memLp_poissonLineSwitchCountScaled (hs₀ r)).const_mul _
  have he : X r-X (s r) =ᵐ[law] D+W := by
    filter_upwards [ae_poissonLineSwitchCountReal_split (hs₀ r) hSR] with p hp
    change poissonLineSwitchCountReal r p =
      poissonLineSwitchCountReal (s r) p+poissonSwitchCountRealBetween (s r) r p at hp
    change (Real.sqrt r)⁻¹ * poissonLineSwitchCountReal r p -
      (Real.sqrt (s r))⁻¹ * poissonLineSwitchCountReal (s r) p =
      (Real.sqrt r)⁻¹ * poissonSwitchCountRealBetween (s r) r p +
        c r*((Real.sqrt (s r))⁻¹ * poissonLineSwitchCountReal (s r) p)
    rw [hp]
    dsimp [c]
    rw [Real.sqrt_div' _ hr.le]
    field_simp [(Real.sqrt_pos.mpr hr).ne',(Real.sqrt_pos.mpr hSp).ne']
    ring
  have hDV : Var[D;law] ≤ C*((r-s r+1)/r) := by
    unfold D
    rw [variance_const_mul,inv_pow,Real.sq_sqrt hr.le,variance_poissonSwitchCountRealBetween_translate]
    calc
      _ ≤ r⁻¹*(C*(r-s r+1)) :=
        mul_le_mul_of_nonneg_left (hCV _ (sub_nonneg.mpr hSR)) (inv_nonneg.mpr hr.le)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hWV : Var[W;law] = (c r)^2*Var[X (s r);law] := variance_const_mul _ _ _
  rw [variance_congr he]
  exact (variance_add_le_two_mul_add hD hW).trans (by rw [hWV]; linarith)

theorem tendsto_charFun_poissonCenteredSwitchCount (t : ℝ) :
    Tendsto (fun r : ℝ ↦ charFun (law.map (poissonCenteredSwitchCount r)) t) atTop
      (𝓝 (charFun (gaussianReal 0 poissonSwitchVarianceRate.toNNReal) t)) := by
  let s (r : ℝ) := (poissonSwitchBlockingLength (poissonSwitchBlockingPredecessor r):ℝ)
  let A (r : ℝ) := charFun (law.map (poissonCenteredSwitchCount r)) t
  have hAlong : Tendsto (fun r ↦ A (s r)) atTop
      (𝓝 (charFun (gaussianReal 0 poissonSwitchVarianceRate.toNNReal) t)) :=
    (tendsto_charFun_poissonCenteredSwitchCount_blocking t).comp tendsto_poissonSwitchBlockingPredecessor
  have hCompare : ∀ᶠ r : ℝ in atTop, ‖A r-A (s r)‖ ≤
      2*|t| * Real.sqrt (Var[poissonLineSwitchCountScaled r-poissonLineSwitchCountScaled (s r);law]) := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact norm_charFun_centeredObservation_map_sub_le (memLp_poissonLineSwitchCountScaled hr)
      (memLp_poissonLineSwitchCountScaled (Nat.cast_nonneg _)) t
  have hError : Tendsto (fun r ↦ 2*|t| * Real.sqrt
      (Var[poissonLineSwitchCountScaled r-poissonLineSwitchCountScaled (s r);law])) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
      (((Real.continuous_sqrt.tendsto 0).comp tendsto_variance_poissonLineSwitchCountScaled_sub_predecessor).const_mul (2*|t|))
  have hClose : Tendsto (fun r ↦ A r-A (s r)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hCompare hError)
  simpa only [zero_add,sub_add_cancel] using hClose.add hAlong

theorem tendsto_poissonCenteredSwitchCountLaw :
    Tendsto poissonCenteredSwitchCountLaw atTop (𝓝 poissonSwitchGaussianLimitLaw) := by
  apply Filter.tendsto_of_seq_tendsto
  intro r hr
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  exact (tendsto_charFun_poissonCenteredSwitchCount t).comp hr

end NHBandPoisson.PlanarPoissonSample
