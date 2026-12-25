module

public import NHBandPoisson.PoissonSwitchBrownianReflection
public import NHBandPoisson.UnitIntervalSupremum

/-! The one-sided Brownian maximum has the law of the absolute
value of the Gaussian endpoint. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBrownianPathLaw_eval_zero :
    poissonSwitchBrownianPathLaw.map (fun f : C(unitInterval, ℝ) ↦ f 0) = diracProba 0 := by
  let e (f : C(unitInterval, ℝ)) := f 0
  have he : Continuous e := continuous_eval_const 0
  have h := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp
    tendsto_poissonInterpolatedCenteredSwitchPathLaw
  have hm (n : ℕ) : (poissonInterpolatedCenteredSwitchPathLaw n).map e = diracProba 0 := by
    apply ProbabilityMeasure.toMeasure_injective
    change (law.map (poissonInterpolatedCenteredSwitchPath n)).map e = Measure.dirac 0
    rw [Measure.map_map he.measurable (measurable_poissonInterpolatedCenteredSwitchPath n)]
    simp [Function.comp_def,e]
  have ht : Tendsto (fun _ : ℕ ↦ diracProba (0:ℝ)) atTop (𝓝 (poissonSwitchBrownianPathLaw.map e)) :=
    h.congr fun n ↦ hm n
  exact (tendsto_nhds_unique ht tendsto_const_nhds)

theorem ae_poissonSwitchBrownianPathLaw_eval_zero :
    ∀ᵐ f ∂(poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)), f 0 = 0 := by
  let e (f : C(unitInterval, ℝ)) := f 0
  have he : Measurable e := ContinuousMap.measurable_eval 0
  apply (ae_map_iff he.aemeasurable (measurableSet_singleton (0:ℝ))).mp
  change ∀ᵐ x : ℝ ∂(poissonSwitchBrownianPathLaw.map e:Measure ℝ), x = 0
  rw [poissonSwitchBrownianPathLaw_eval_zero]
  change ∀ᵐ x : ℝ ∂Measure.dirac 0, x = 0
  simp [ae_dirac_eq]

private theorem measureReal_gaussian_endpoint_abs_preimage {a : ℝ} (ha : 0 ≤ a) :
    (poissonSwitchGaussianLimitLaw:Measure ℝ).real ((fun x : ℝ ↦ |x|) ⁻¹' Ioi a) =
      2*(poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a) := by
  let μ := (poissonSwitchGaussianLimitLaw:Measure ℝ)
  have hSym : μ.map (fun x : ℝ ↦ -x) = μ := by
    change (gaussianReal 0 poissonSwitchVarianceRate.toNNReal).map (fun x : ℝ ↦ -x) = _
    rw [gaussianReal_map_neg,neg_zero]
    rfl
  have hTail : μ.real (Iio (-a)) = μ.real (Ioi a) := by
    have h := congrArg (fun ν : Measure ℝ ↦ ν (Ioi a)) hSym
    rw [Measure.map_apply continuous_neg.measurable measurableSet_Ioi] at h
    have he : (fun x : ℝ ↦ -x) ⁻¹' Ioi a = Iio (-a) := by
      ext x
      change a < -x ↔ x < -a
      constructor <;> intro hh <;> linarith
    rw [he] at h
    exact congrArg ENNReal.toReal h
  have he : (fun x : ℝ ↦ |x|) ⁻¹' Ioi a = Ioi a ∪ Iio (-a) := by
    ext x
    change a < |x| ↔ a < x ∨ x < -a
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      constructor
      · exact Or.inl
      · rintro (h' | h') <;> linarith
    · rw [abs_of_nonpos h]
      constructor
      · intro h'
        exact Or.inr (by linarith)
      · rintro (h' | h') <;> linarith
  have hd : Disjoint (Ioi a) (Iio (-a)) := by
    apply disjoint_left.mpr
    intro x hx hy
    change a < x at hx
    change x < -a at hy
    linarith
  change μ.real _ = 2*μ.real _
  rw [he,measureReal_union hd measurableSet_Iio,hTail,two_mul]

theorem poissonSwitchBrownianPathLaw_map_upperMaximum :
    poissonSwitchBrownianPathLaw.map unitIntervalSupremum =
      poissonSwitchGaussianLimitLaw.map (fun x : ℝ ↦ |x|) := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite (range (Ioi : ℝ → Set ℝ))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioi ℝ)) isPiSystem_Ioi ?_ (by simp)
  rintro _ ⟨a,rfl⟩
  change (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).map unitIntervalSupremum (Ioi a) =
    (poissonSwitchGaussianLimitLaw:Measure ℝ).map (fun x : ℝ ↦ |x|) (Ioi a)
  rw [Measure.map_apply continuous_unitIntervalSupremum.measurable measurableSet_Ioi,
    Measure.map_apply continuous_abs.measurable measurableSet_Ioi]
  by_cases ha : 0 ≤ a
  · apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have he : unitIntervalSupremum ⁻¹' Ioi a = pathAbove a := by
      ext f
      exact lt_unitIntervalSupremum_iff a f
    rw [he]
    exact (measureReal_poissonSwitchBrownianPathLaw_crossing ha).trans
      (measureReal_gaussian_endpoint_abs_preimage ha).symm
  · have hE : unitIntervalSupremum ⁻¹' Ioi a =ᵐ[(poissonSwitchBrownianPathLaw:Measure _)] univ := by
      filter_upwards [ae_poissonSwitchBrownianPathLaw_eval_zero] with f hf
      have hF := le_unitIntervalSupremum f 0
      rw [hf] at hF
      have hf' : a < unitIntervalSupremum f := (lt_of_not_ge ha).trans_le hF
      simp [mem_preimage,hf']
    have hG : (fun x : ℝ ↦ |x|) ⁻¹' Ioi a = univ := by
      ext x
      have hx : a < |x| := (lt_of_not_ge ha).trans_le (abs_nonneg _)
      simp [hx]
    rw [measure_congr hE,hG,measure_univ,measure_univ]

end NHBandPoisson.PlanarPoissonSample
