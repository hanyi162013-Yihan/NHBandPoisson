module

public import NHBandPoisson.PoissonInterpolatedSwitchMarginals
public import NHBandPoisson.UnitDyadicPathLaw
public import NHBandPoisson.UnitDyadicPathTightness
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The interpolated centered switch process converges weakly in the
uniform topology to the Brownian law with the switch variance rate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_fourth_bound_poissonInterpolatedCenteredSwitchPathLaws :
    ∃ B > (0:ℝ),
      (∀ n, ∀ᵐ f ∂(poissonInterpolatedCenteredSwitchPathLaw n : Measure C(unitInterval, ℝ)), f 0 = 0) ∧
      ∀ n (s t : unitInterval),
        Integrable (fun f ↦ dist (f s) (f t)^4) (poissonInterpolatedCenteredSwitchPathLaw n : Measure C(unitInterval, ℝ)) ∧
        (∫ f, dist (f s) (f t)^4 ∂(poissonInterpolatedCenteredSwitchPathLaw n : Measure C(unitInterval, ℝ))) ≤ B*dist s t ^2 := by
  obtain ⟨B,hB,hStep⟩ := exists_integrable_poissonInterpolatedCenteredSwitchPath_sub_four_and_le
  refine ⟨B,hB,?_,?_⟩
  · intro n
    change ∀ᵐ f ∂law.map (poissonInterpolatedCenteredSwitchPath n), f 0 = 0
    have hE : MeasurableSet {f : C(unitInterval, ℝ) | f 0 = 0} :=
      (measurableSet_singleton _).preimage (ContinuousMap.measurable_eval 0)
    exact (ae_map_iff (measurable_poissonInterpolatedCenteredSwitchPath n).aemeasurable hE).mpr
      (ae_of_all _ (poissonInterpolatedCenteredSwitchPath_zero n))
  · intro n s t
    let g (f : C(unitInterval, ℝ)) := dist (f s) (f t)^4
    have hG : Measurable g := ((ContinuousMap.measurable_eval s).dist (ContinuousMap.measurable_eval t)).pow_const _
    have hEq (f : C(unitInterval, ℝ)) : g f = (f t-f s)^4 := by
      unfold g
      rw [Real.dist_eq,← abs_pow,abs_of_nonneg (by positivity)]
      ring
    have hD : dist s t ^2 = ((t:ℝ)-(s:ℝ))^2 := by
      change |(s:ℝ)-(t:ℝ)|^2 = _
      rw [sq_abs]
      ring
    let P := poissonInterpolatedCenteredSwitchPath n
    have hP : Measurable P := measurable_poissonInterpolatedCenteredSwitchPath n
    have h := hStep n s t
    change Integrable g (law.map P) ∧ (∫ f, g f ∂law.map P) ≤ B*dist s t ^2
    rw [integrable_map_measure hG.aestronglyMeasurable hP.aemeasurable,
      integral_map hP.aemeasurable hG.aestronglyMeasurable,hD]
    have he : g ∘ P = fun p ↦ (P p t-P p s)^4 := funext fun p ↦ hEq (P p)
    rw [he]
    simpa only [Function.comp_apply,hEq,P] using h

theorem isTightMeasureSet_poissonInterpolatedCenteredSwitchPathLaws :
    IsTightMeasureSet (range fun n ↦
      (poissonInterpolatedCenteredSwitchPathLaw n : Measure C(unitInterval, ℝ))) := by
  obtain ⟨B,hB,hZero,hStep⟩ := exists_fourth_bound_poissonInterpolatedCenteredSwitchPathLaws
  exact isTightMeasureSet_range_of_fourth_bound poissonInterpolatedCenteredSwitchPathLaw hB.le hZero hStep

private theorem poissonSwitchPathLaw_map_of_clusterPt {Q : ProbabilityMeasure C(unitInterval, ℝ)}
    (hQ : MapClusterPt Q atTop poissonInterpolatedCenteredSwitchPathLaw)
    {k : ℕ} (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) :
    Q.map (poissonInterpolatedSwitchPathEval t) = poissonCumulativeSwitchBrownianLaw (fun i ↦ (t i:ℝ)) := by
  obtain ⟨ψ,hψ,hQψ⟩ := hQ.tendsto_subseq
  have h₁ := (ProbabilityMeasure.continuous_map
    (continuous_poissonInterpolatedSwitchPathEval t)).continuousAt.tendsto.comp hQψ
  have h₂ := (tendsto_poissonInterpolatedCenteredSwitchPathLaw_eval t hT h₀).comp hψ.tendsto_atTop
  have hs : Monotone (fun i ↦ (t i:ℝ)) := fun _ _ h ↦ hT h
  have hz : ((t 0:unitInterval):ℝ) = 0 := by rw [h₀]; rfl
  rw [poissonCumulativeSwitchGaussianLimitLaw_eq_Brownian _ hs hz] at h₂
  exact tendsto_nhds_unique h₁ h₂

set_option maxHeartbeats 4000000 in
theorem exists_poissonInterpolatedSwitchBrownianPathLaw :
    ∃ Q : ProbabilityMeasure C(unitInterval, ℝ),
      Tendsto poissonInterpolatedCenteredSwitchPathLaw atTop (𝓝 Q) ∧
      ∀ (k : ℕ) (t : Fin (k+1) → unitInterval) (_hT : Monotone t) (_h₀ : t 0 = 0),
        Q.map (poissonInterpolatedSwitchPathEval t) =
          poissonCumulativeSwitchBrownianLaw (fun i ↦ (t i:ℝ)) := by
  let P := poissonInterpolatedCenteredSwitchPathLaw
  let S := range P
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure C(unitInterval, ℝ)) : Measure C(unitInterval, ℝ)) | μ ∈ S} := by
    convert isTightMeasureSet_poissonInterpolatedCenteredSwitchPathLaws using 1
    ext M
    constructor
    · rintro ⟨μ,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨P n,mem_range_self n,rfl⟩
  have hC : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hT
  have he : ∀ᶠ n in (atTop : Filter ℕ), P n ∈ closure S := Eventually.of_forall fun n ↦
    subset_closure (mem_range_self n)
  obtain ⟨Q,_,hQ⟩ := hC.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr he))
  have hMarg {R} (hR : MapClusterPt R atTop P) (k : ℕ) (t : Fin (k+1) → unitInterval)
      (hMono : Monotone t) (hZ : t 0 = 0) :
      R.map (poissonInterpolatedSwitchPathEval t) = poissonCumulativeSwitchBrownianLaw (fun i ↦ (t i:ℝ)) :=
    poissonSwitchPathLaw_map_of_clusterPt hR t hMono hZ
  refine ⟨Q,hC.tendsto_nhds_of_unique_mapClusterPt he (fun R _ hR ↦ ?_),hMarg hQ⟩
  apply probabilityMeasure_eq_of_unitDyadicPathEval
  intro m
  let t := unitDyadicGrid m
  have hMono := monotone_unitDyadicGrid m
  have h0 := unitDyadicGrid_zero m
  exact (hMarg hR (2^m) t hMono h0).trans (hMarg hQ (2^m) t hMono h0).symm

def poissonSwitchBrownianPathLaw : ProbabilityMeasure C(unitInterval, ℝ) :=
  Classical.choose exists_poissonInterpolatedSwitchBrownianPathLaw

theorem tendsto_poissonInterpolatedCenteredSwitchPathLaw :
    Tendsto poissonInterpolatedCenteredSwitchPathLaw atTop (𝓝 poissonSwitchBrownianPathLaw) :=
  (Classical.choose_spec exists_poissonInterpolatedSwitchBrownianPathLaw).1

theorem poissonSwitchBrownianPathLaw_eval {k : ℕ} (t : Fin (k+1) → unitInterval)
    (hT : Monotone t) (h₀ : t 0 = 0) :
    poissonSwitchBrownianPathLaw.map (poissonInterpolatedSwitchPathEval t) =
      poissonCumulativeSwitchBrownianLaw (fun i ↦ (t i:ℝ)) :=
  (Classical.choose_spec exists_poissonInterpolatedSwitchBrownianPathLaw).2 k t hT h₀

end NHBandPoisson.PlanarPoissonSample
