module

public import NHBandPoisson.PlanarVagueWindowContinuity
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The open-set portmanteau inequality for the vague topology follows
by separating compact subsets in the ambient Laplace cube. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NHBandPoisson.PlanarVagueMeasure

theorem le_liminf_measure_open_of_weak_tendsto
    {J : Type*} {l : Filter J} {P : J→ProbabilityMeasure PlanarVagueMeasure}
    {Q : ProbabilityMeasure PlanarVagueMeasure}
    (hQ : (Q:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen)
    (h : Tendsto P l (𝓝 Q)) {U : Set PlanarVagueMeasure} (hU : IsOpen U) :
    (Q:Measure PlanarVagueMeasure) U≤l.liminf (fun j ↦ (P j:Measure PlanarVagueMeasure) U) := by
  let Y := PlanarLaplaceTest → Set.Icc (0:ℝ) 1
  let T : C(PlanarVagueMeasure,Y) := ⟨laplace,continuous_laplace⟩
  let : T2Space PlanarVagueMeasure :=
    (show Topology.IsEmbedding laplace from ⟨isInducing_laplace,injective_laplace⟩).t2Space
  apply le_of_forall_lt
  intro r hr
  obtain ⟨K,hKU,hK,hrK⟩ := hQ hU r hr
  obtain ⟨V,hV,hVU⟩ := isInducing_laplace.isOpen_iff.mp hU
  have hTV : T '' K⊆V := by
    rintro _ ⟨w,hw,rfl⟩
    have he : w∈laplace ⁻¹' V := by rw [hVU]; exact hKU hw
    exact he
  obtain ⟨g,hgOne,hgC,hgS,hgBound⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (hK.image T.continuous) hV hTV
  let G : C(Y,ℝ≥0) := ⟨Real.toNNReal ∘ g,continuous_real_toNNReal.comp g.continuous⟩
  let F := (BoundedContinuousFunction.mkOfCompact G).compContinuous T
  have hFe (p : PlanarVagueMeasure) : (F p:ℝ≥0∞)=ENNReal.ofReal (g (T p)) := rfl
  have hLow : (Q:Measure PlanarVagueMeasure) K≤∫⁻ p,F p ∂(Q:Measure PlanarVagueMeasure) := by
    rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro p
    change K.indicator 1 p≤(F p:ℝ≥0∞)
    by_cases hp : p∈K
    · rw [Set.indicator_of_mem hp,hFe,hgOne (mem_image_of_mem _ hp)]
      change (1:ℝ≥0∞)≤ENNReal.ofReal 1
      rw [ENNReal.ofReal_one]
    · rw [Set.indicator_of_notMem hp]
      exact zero_le
  have hUp (j : J) : (∫⁻ p,F p ∂(P j:Measure PlanarVagueMeasure))≤(P j:Measure PlanarVagueMeasure) U := by
    rw [← lintegral_indicator_one hU.measurableSet]
    apply lintegral_mono
    intro p
    change (F p:ℝ≥0∞)≤U.indicator 1 p
    rw [hFe]
    by_cases hp : p∈U
    · rw [Set.indicator_of_mem hp,Pi.one_apply,← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hgBound (T p)).2
    · rw [Set.indicator_of_notMem hp]
      have hz : g (T p)=0 := Function.notMem_support.mp (fun hc ↦
        hp (hVU ▸ hgS (subset_tsupport _ hc)))
      rw [hz,ENNReal.ofReal_zero]
  have hF := ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp h F
  obtain ⟨s,hrs,hs⟩ := exists_between (hrK.trans_le hLow)
  have hNear : ∀ᶠ j in l,s<∫⁻ p,F p ∂(P j:Measure PlanarVagueMeasure) :=
    hF.eventually (isOpen_Ioi.mem_nhds hs)
  exact hrs.trans_le (le_liminf_of_le (by isBoundedDefault) (hNear.mono fun j hj ↦ hj.le.trans (hUp j)))

theorem tendsto_measure_of_null_frontier_of_weak_tendsto
    {J : Type*} {l : Filter J} {P : J→ProbabilityMeasure PlanarVagueMeasure}
    {Q : ProbabilityMeasure PlanarVagueMeasure}
    (hQ : (Q:Measure PlanarVagueMeasure).InnerRegularWRT IsCompact IsOpen)
    (h : Tendsto P l (𝓝 Q)) {E : Set PlanarVagueMeasure}
    (hE : (Q:Measure PlanarVagueMeasure) (frontier E)=0) :
    Tendsto (fun j ↦ (P j:Measure PlanarVagueMeasure) E) l (𝓝 ((Q:Measure PlanarVagueMeasure) E)) :=
  tendsto_measure_of_null_frontier (fun _ hU ↦ le_liminf_measure_open_of_weak_tendsto hQ h hU) hE

end NHBandPoisson.PlanarVagueMeasure
