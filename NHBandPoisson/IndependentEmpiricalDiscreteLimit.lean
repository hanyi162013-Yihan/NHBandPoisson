module

public import NHBandPoisson.IndependentEmpiricalWeakLimit
public import NHBandPoisson.DiscreteProbabilityVariation

/-! Empirical laws of independent countable-valued observations
converge in total variation if each singleton probability converges. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators

namespace NHBandPoisson

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem ae_tendsto_sampleAverage_of_mean_tendsto
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → ℝ)
    (hY : ∀ i,Measurable (Y i)) {B : ℝ} (hB : 0<B) (hBound : ∀ i ω,‖Y i ω‖≤B)
    (hInd : iIndepFun Y μ) {p : ℝ} (hMean : Tendsto (fun i ↦ ∫ ω,Y i ω ∂μ) atTop (𝓝 p)) :
    ∀ᵐ ω ∂μ,Tendsto (fun n ↦ (((n+1:ℕ):ℝ)⁻¹)*∑ i∈Finset.range (n+1),Y i ω) atTop (𝓝 p) := by
  have hCes := hMean.cesaro.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ae_tendsto_centeredAverage_of_iIndepFun_norm_le μ Y hY hB hBound hInd] with ω hω
  have h := (hω.comp (tendsto_add_atTop_nat 1)).add hCes
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n ↦ ?_)
  change centeredAverage μ Y (n+1) ω+(((n+1:ℕ):ℝ)⁻¹)*∑ i∈Finset.range (n+1),(∫ x,Y i x ∂μ)=_
  unfold centeredAverage
  rw [Finset.sum_sub_distrib,div_eq_mul_inv]
  ring

theorem ae_tendstoUniformly_empiricalObservationLaw_discrete
    [Countable X] [MeasurableSingletonClass X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ℕ → Ω → X)
    (hY : ∀ i,Measurable (Y i)) (hInd : iIndepFun Y μ)
    (Q : Measure X) [IsProbabilityMeasure Q]
    (hQ : ∀ x,Tendsto (fun n ↦ (μ.map (Y n)).real {x}) atTop (𝓝 (Q.real {x}))) :
    ∀ᵐ ω ∂μ,TendstoUniformly (fun n S ↦
      (empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X).real S) (fun S ↦ Q.real S) atTop := by
  have hAll (x : X) : ∀ᵐ ω ∂μ,Tendsto (fun n ↦
      (empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X).real {x}) atTop (𝓝 (Q.real {x})) := by
    let f := ({x}:Set X).indicator (1:X→ℝ)
    have hf : Measurable f := measurable_const.indicator (measurableSet_singleton x)
    let g (i : ℕ) (ω : Ω) := f (Y i ω)
    have hg i : Measurable (g i) := hf.comp (hY i)
    have hG : iIndepFun g μ := hInd.comp (fun _ ↦ f) (fun _ ↦ hf)
    have hBound (i : ℕ) (ω : Ω) : ‖g i ω‖≤1 := by
      classical
      by_cases h : Y i ω∈({x}:Set X)
      · change ‖({x}:Set X).indicator (1:X→ℝ) (Y i ω)‖≤1
        rw [indicator_of_mem h,Pi.one_apply,norm_one]
      · change ‖({x}:Set X).indicator (1:X→ℝ) (Y i ω)‖≤1
        rw [indicator_of_notMem h,norm_zero]
        exact zero_le_one
    have hMean i : (∫ ω,g i ω ∂μ)=(μ.map (Y i)).real {x} := by
      change (∫ ω,f (Y i ω) ∂μ)=_
      rw [← integral_map (hY i).aemeasurable hf.aestronglyMeasurable]
      exact integral_indicator_one (measurableSet_singleton x)
    have hMean' : Tendsto (fun i ↦ ∫ ω,g i ω ∂μ) atTop (𝓝 (Q.real {x})) := by simpa only [hMean] using hQ x
    filter_upwards [ae_tendsto_sampleAverage_of_mean_tendsto μ g hg zero_lt_one hBound hG hMean'] with ω hω
    refine hω.congr' (Eventually.of_forall fun n ↦ ?_)
    change (((n+1:ℕ):ℝ)⁻¹)*∑ i∈Finset.range (n+1),g i ω =
      (empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X).real {x}
    rw [← integral_indicator_one (measurableSet_singleton x),integral_empiricalObservationLaw]
  filter_upwards [ae_all_iff.mpr hAll] with ω hω
  exact tendstoUniformly_discreteProbability_of_singletons
    (fun n ↦ (empiricalObservationLaw (fun i ↦ Y i ω) n : Measure X)) Q hω

end NHBandPoisson
