module

public import NHBandPoisson.PoissonSwitchBlockingApproximation
public import NHBandPoisson.BoundedIndependentArrayLimit
public import NHBandPoisson.CharacteristicFunctionL2Comparison
public import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! The centered and normalized switch count on the blocking
schedule converges to a Gaussian with the stationary variance rate. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory BigOperators

namespace NHBandPoisson.PlanarPoissonSample

open FinitePlanarPoisson (stateLaw)

def poissonCenteredSwitchCount (r : ℝ) : State → ℝ :=
  centeredObservation law (poissonLineSwitchCountScaled r)

theorem measurable_poissonCenteredSwitchCount (r : ℝ) :
    Measurable (poissonCenteredSwitchCount r) :=
  measurable_centeredObservation (measurable_poissonLineSwitchCountScaled r)

def poissonCenteredSwitchCountLaw (r : ℝ) : ProbabilityMeasure ℝ :=
  observationLaw law (measurable_poissonCenteredSwitchCount r)

def poissonSwitchGaussianLimitLaw : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 poissonSwitchVarianceRate.toNNReal,inferInstance⟩

set_option maxHeartbeats 8000000 in
theorem tendsto_charFun_poissonCenteredSwitchCount_blocking (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (law.map (poissonCenteredSwitchCount (poissonSwitchBlockingLength n:ℝ))) t)
      atTop (𝓝 (charFun (gaussianReal 0 poissonSwitchVarianceRate.toNNReal) t)) := by
  obtain ⟨P,hP,hQ,hDiff⟩ := exists_poissonSwitchBlockingCouplings
  have (n : ℕ) : IsProbabilityMeasure (P n) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp (hP n ▸ inferInstance)
  let ν := poissonSwitchBlockingMeasure
  let r (n : ℕ) := (poissonSwitchBlockingLength n:ℝ)
  let X (n : ℕ) (p : State × PoissonSwitchBlockState n) := poissonLineSwitchCountScaled (r n) p.1
  let Y (n : ℕ) (p : State × PoissonSwitchBlockState n) := poissonSwitchBlockingScaledSum n p.2
  let W (n : ℕ) (i : Fin (n^6)) (q : PoissonSwitchBlockState n) := poissonSwitchBlockingScaledWindow n i (q i)
  let Z (n : ℕ) (i : Fin (n^6)) := centeredObservation (ν n) (W n i)
  have hR n : 0 ≤ r n := Nat.cast_nonneg _
  have hW n i : Measurable (W n i) :=
    (measurable_poissonSwitchBlockingScaledWindow n i).comp (measurable_pi_apply i)
  have hWBound (n : ℕ) i q : W n i q ∈ Icc 0 (n:ℝ)⁻¹ :=
    poissonSwitchBlockingScaledWindow_mem_Icc n i (q i)
  have hWL n i : MemLp (W n i) 2 (ν n) :=
    (memLp_const (n:ℝ)⁻¹).mono' (hW n i).aestronglyMeasurable (ae_of_all _ (fun q ↦ by
      rw [Real.norm_of_nonneg (hWBound n i q).1]
      exact (hWBound n i q).2))
  have hZ n i : Measurable (Z n i) := measurable_centeredObservation (hW n i)
  have hZI n i : MemLp (Z n i) 2 (ν n) := (hWL n i).sub (memLp_const _)
  have hZMean n i : (∫ q, Z n i q ∂ν n) = 0 :=
    integral_centeredObservation ((hWL n i).integrable (by norm_num))
  have hZB n i : ∀ᵐ q ∂ν n, |Z n i q| ≤ (n:ℝ)⁻¹ := by
    have hLow : 0 ≤ ∫ q, W n i q ∂ν n := integral_nonneg (fun q ↦ (hWBound n i q).1)
    have hUp : (∫ q, W n i q ∂ν n) ≤ (n:ℝ)⁻¹ := by
      have he : (∫ _ : PoissonSwitchBlockState n, (n:ℝ)⁻¹ ∂ν n) = (n:ℝ)⁻¹ := by simp
      rw [← he]
      exact integral_mono ((hWL n i).integrable (by norm_num)) (integrable_const _) (fun q ↦ (hWBound n i q).2)
    apply ae_of_all
    intro q
    change |W n i q-(∫ p, W n i p ∂ν n)| ≤ _
    exact abs_le.mpr ⟨by linarith [(hWBound n i q).1],by linarith [(hWBound n i q).2]⟩
  have hInd (n : ℕ) : iIndepFun (Z n) (ν n) := by
    let f (i : Fin (n^6)) (q : FinitePlanarPoisson.State) :=
      poissonSwitchBlockingScaledWindow n i q-(∫ v,W n i v ∂ν n)
    exact iIndepFun_pi (μ:=fun i ↦ stateLaw (poissonSwitchBlockingIntensity n i))
      (X:=f) (fun i ↦ ((measurable_poissonSwitchBlockingScaledWindow n i).sub_const _).aemeasurable)
  have hSum (n : ℕ) :
      centeredObservation (ν n) (poissonSwitchBlockingScaledSum n) = fun q ↦ ∑ i, Z n i q := by
    funext q
    exact centeredObservation_finsetSum _ (fun i _ ↦ (hWL n i).integrable (by norm_num)) q
  have hSL (n : ℕ) : MemLp (poissonSwitchBlockingScaledSum n) 2 (ν n) := by
    convert memLp_finsetSum' (Finset.univ : Finset (Fin (n^6))) (fun i _ ↦ hWL n i) using 1
    funext p
    simp only [poissonSwitchBlockingScaledSum,Finset.sum_apply,W]
  let π (n : ℕ) : MeasurePreserving Prod.fst (P n) law := ⟨measurable_fst,hP n⟩
  let τ (n : ℕ) : MeasurePreserving Prod.snd (P n) (ν n) := ⟨measurable_snd,hQ n⟩
  have hXL n : MemLp (X n) 2 (P n) := (memLp_poissonLineSwitchCountScaled (hR n)).comp_measurePreserving (π n)
  have hYL n : MemLp (Y n) 2 (P n) := (hSL n).comp_measurePreserving (τ n)
  have hVarX (n : ℕ) : Var[X n;P n] = Var[poissonLineSwitchCountReal (r n);law]/r n := by
    change Var[poissonLineSwitchCountScaled (r n) ∘ Prod.fst;P n] = _
    rw [← variance_map (measurable_poissonLineSwitchCountScaled (r n)).aemeasurable measurable_fst.aemeasurable,hP n,
      variance_poissonLineSwitchCountScaled (hR n)]
  have hVarY (n : ℕ) : Var[Y n;P n] = ∑ i, Var[Z n i;ν n] := by
    change Var[poissonSwitchBlockingScaledSum n ∘ Prod.snd;P n] = _
    rw [← variance_map (measurable_poissonSwitchBlockingScaledSum n).aemeasurable measurable_snd.aemeasurable,hQ n]
    have he : Var[centeredObservation (ν n) (poissonSwitchBlockingScaledSum n);ν n] =
        Var[poissonSwitchBlockingScaledSum n;ν n] :=
      variance_sub_const (measurable_poissonSwitchBlockingScaledSum n).aestronglyMeasurable _
    rw [← he,hSum]
    have h := IndepFun.variance_sum (s:=Finset.univ) (fun i _ ↦ hZI n i)
      (fun i _ j _ hij ↦ (hInd n).indepFun hij)
    convert h using 2
    funext q
    exact (Finset.sum_apply q _ _).symm
  have hVT : Tendsto (fun n ↦ Var[X n;P n]) atTop (𝓝 poissonSwitchVarianceRate) := by
    simp_rw [hVarX]
    exact tendsto_poissonLineSwitchCountReal_varianceRate.comp tendsto_cast_poissonSwitchBlockingLength
  have hYD : Tendsto (fun n ↦ Var[Y n-X n;P n]) atTop (𝓝 0) := hDiff
  have hTVY : Tendsto (fun n ↦ ∑ i, Var[Z n i;ν n]) atTop (𝓝 poissonSwitchVarianceRate) := by
    simpa only [hVarY] using tendsto_variance_of_sub hXL hYL hVT hYD
  have hRow := tendsto_charFun_sum_bounded_independent_rows hZ hInd hZMean
    (fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg n)) hZB
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    poissonSwitchVarianceRate_nonneg hTVY t
  have hMapX (n : ℕ) :
      (P n).map (centeredObservation (P n) (X n)) = law.map (poissonCenteredSwitchCount (r n)) := by
    change (P n).map (centeredObservation (P n) (poissonLineSwitchCountScaled (r n) ∘ Prod.fst)) = _
    rw [centeredObservation_comp_measurePreserving (π n) (measurable_poissonLineSwitchCountScaled (r n))]
    rw [← Measure.map_map (measurable_centeredObservation (measurable_poissonLineSwitchCountScaled (r n)))
      measurable_fst,hP n]
    rfl
  have hMapY (n : ℕ) :
      (P n).map (centeredObservation (P n) (Y n)) = (ν n).map (fun q ↦ ∑ i, Z n i q) := by
    change (P n).map (centeredObservation (P n) (poissonSwitchBlockingScaledSum n ∘ Prod.snd)) = _
    rw [centeredObservation_comp_measurePreserving (τ n) (measurable_poissonSwitchBlockingScaledSum n)]
    rw [← Measure.map_map (measurable_centeredObservation (measurable_poissonSwitchBlockingScaledSum n))
      measurable_snd,hQ n,hSum]
  let A (n : ℕ) := charFun (law.map (poissonCenteredSwitchCount (r n))) t
  let B (n : ℕ) := charFun ((ν n).map (fun q ↦ ∑ i, Z n i q)) t
  have hChar (n : ℕ) : ‖A n-B n‖ ≤ 2*|t| * Real.sqrt (Var[Y n-X n;P n]) := by
    have hEq : Y n-X n = -(X n-Y n) := by abel
    have he : Var[Y n-X n;P n] = Var[X n-Y n;P n] := by
      rw [hEq,variance_neg]
    rw [he]
    have h := norm_charFun_centeredObservation_map_sub_le (hXL n) (hYL n) t
    rwa [hMapX n,hMapY n] at h
  have hZero : Tendsto (fun n ↦ 2*|t| * Real.sqrt (Var[Y n-X n;P n])) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,Function.comp_apply] using
      (((Real.continuous_sqrt.tendsto 0).comp hYD).const_mul (2*|t|))
  have hClose : Tendsto (fun n ↦ A n-B n) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hChar hZero)
  simpa only [B,A,r,zero_add,sub_add_cancel] using hClose.add hRow

theorem tendsto_poissonCenteredSwitchCountLaw_blocking :
    Tendsto (fun n : ℕ ↦ poissonCenteredSwitchCountLaw (poissonSwitchBlockingLength n:ℝ))
      atTop (𝓝 poissonSwitchGaussianLimitLaw) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  exact tendsto_charFun_poissonCenteredSwitchCount_blocking

end NHBandPoisson.PlanarPoissonSample
