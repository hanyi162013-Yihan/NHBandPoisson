module

public import NHBandPoisson.PoissonSwitchBrownianGridCrossing
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Passing from dyadic grids to continuous paths gives the
one-sided Brownian reflection principle for the switch limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def pathAbove (a : ℝ) : Set C(unitInterval, ℝ) :=
  {f | ∃ t : unitInterval, a < f t}

theorem iUnion_dyadicPathAbove (a : ℝ) : (⋃ m, dyadicPathAbove m a) = pathAbove a := by
  ext f
  constructor
  · intro hf
    obtain ⟨m,i,hi⟩ := mem_iUnion.mp hf
    exact ⟨unitDyadicGrid m i,hi⟩
  · rintro ⟨t,ht⟩
    have h := f.continuous.continuousAt.tendsto.comp (tendsto_unitDyadicLower t)
    obtain ⟨m,hm⟩ := (h.eventually (lt_mem_nhds ht)).exists
    exact mem_iUnion.mpr ⟨m,unitDyadicIndex m t,hm⟩

theorem measurableSet_pathAbove (a : ℝ) : MeasurableSet (pathAbove a) := by
  rw [← iUnion_dyadicPathAbove]
  exact MeasurableSet.iUnion fun m ↦ measurableSet_dyadicPathAbove m a

private theorem monotone_dyadicPathAbove (a : ℝ) : Monotone (fun m ↦ dyadicPathAbove m a) := by
  intro m n h f hf
  obtain ⟨i,hi⟩ := hf
  refine ⟨unitDyadicInclusion h i,?_⟩
  rwa [unitDyadicGrid_inclusion]

private theorem tendsto_measureReal_dyadicPathAbove_inter (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q]
    (a : ℝ) (B : Set C(unitInterval, ℝ)) :
    Tendsto (fun m : ℕ ↦ Q.real (dyadicPathAbove m a ∩ B)) atTop (𝓝 (Q.real (pathAbove a ∩ B))) := by
  have hM : Monotone (fun m ↦ dyadicPathAbove m a ∩ B) := fun _ _ h ↦
    inter_subset_inter_left B (monotone_dyadicPathAbove a h)
  have h := tendsto_measure_iUnion_atTop (μ:=Q) hM
  rw [← iUnion_inter,iUnion_dyadicPathAbove] at h
  exact (ENNReal.continuousAt_toReal (measure_ne_top Q _)).tendsto.comp h

private theorem tendsto_measureReal_dyadicPathLargeIncrement (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q]
    {δ : ℝ} (hδ : 0 < δ) : Tendsto (fun m : ℕ ↦ Q.real (dyadicPathLargeIncrement m δ)) atTop (𝓝 0) := by
  apply tendsto_measureReal_zero_of_ae_eventually_notMem Q (fun m ↦ measurableSet_dyadicPathLargeIncrement m δ)
  apply ae_of_all
  intro f
  obtain ⟨η,hη,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous f.continuous) δ hδ
  have hMesh : Tendsto (fun m : ℕ ↦ ((2:ℝ)^m)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  filter_upwards [hMesh.eventually (gt_mem_nhds hη)] with m hm
  rintro ⟨i,hi⟩
  have hi' : dist (unitDyadicGrid m i.succ) (unitDyadicGrid m i.castSucc) < η := by
    rw [dist_unitDyadicGrid_adjacent]
    exact hm
  have hD := h hi'
  rw [Real.dist_eq] at hD
  exact not_lt_of_ge hD.le hi

private theorem tendsto_measureReal_pathEndpointAbove_add_inv_pow
    (Q : Measure C(unitInterval, ℝ)) [IsFiniteMeasure Q] (a : ℝ) :
    Tendsto (fun m : ℕ ↦ Q.real (pathEndpointAbove (a+((2:ℝ)^m)⁻¹))) atTop
      (𝓝 (Q.real (pathEndpointAbove a))) := by
  let d (m : ℕ) := ((2:ℝ)^m)⁻¹
  have hd : Tendsto d atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop
  have hM : Monotone (fun m ↦ pathEndpointAbove (a+d m)) := by
    intro m n h f hf
    have hP : (2:ℝ)^m ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) h
    have hD : d n ≤ d m := inv_anti₀ (by positivity) hP
    change a+d n < f 1
    exact (add_le_add_right hD a).trans_lt hf
  have hU : (⋃ m, pathEndpointAbove (a+d m)) = pathEndpointAbove a := by
    ext f
    constructor
    · intro hf
      obtain ⟨m,hm⟩ := mem_iUnion.mp hf
      change a < f 1
      have h : a+d m < f 1 := hm
      have hD : 0 ≤ d m := by unfold d; positivity
      linarith
    · intro hf
      have hA : a < f 1 := hf
      have h := hd.const_add a
      rw [add_zero] at h
      obtain ⟨m,hm⟩ := (h.eventually (gt_mem_nhds hA)).exists
      exact mem_iUnion.mpr ⟨m,hm⟩
  have h := tendsto_measure_iUnion_atTop (μ:=Q) hM
  rw [hU] at h
  exact (ENNReal.continuousAt_toReal (measure_ne_top Q _)).tendsto.comp h

theorem measureReal_poissonSwitchBrownianPathLaw_endpointAbove (b : ℝ) :
    (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).real (pathEndpointAbove b) =
      (poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi b) := by
  have h := congrArg (fun P : ProbabilityMeasure ℝ ↦ (P:Measure ℝ) (Ioi b)) poissonSwitchBrownianPathLaw_eval_one
  change (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).map
    (fun f : C(unitInterval, ℝ) ↦ f 1) (Ioi b) = (poissonSwitchGaussianLimitLaw:Measure ℝ) (Ioi b) at h
  rw [Measure.map_apply (ContinuousMap.measurable_eval _) measurableSet_Ioi] at h
  exact congrArg ENNReal.toReal h

theorem measureReal_poissonSwitchBrownianPathLaw_crossing_endpoint_le {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ a) :
    (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).real (pathAbove a ∩ pathEndpointAtMost b) =
      (poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi (2*a-b)) := by
  let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  let E := pathAbove a ∩ pathEndpointAtMost b
  let c := 2*a-b
  have hE := tendsto_measureReal_dyadicPathAbove_inter Q a (pathEndpointAtMost b)
  have hUpper : Q.real E ≤ Q.real (pathEndpointAbove c) :=
    le_of_tendsto hE (Eventually.of_forall fun m ↦
      (poissonSwitchBrownianPathLaw_grid_endpoint_crossing_estimates m ha hb (δ:=0) le_rfl).1)
  have hLower (δ : ℝ) (hδ : 0 < δ) : Q.real (pathEndpointAbove (c+2*δ)) ≤ Q.real E := by
    have h := hE.add (tendsto_measureReal_dyadicPathLargeIncrement Q hδ)
    rw [add_zero] at h
    exact ge_of_tendsto h (Eventually.of_forall fun m ↦
      (poissonSwitchBrownianPathLaw_grid_endpoint_crossing_estimates m ha hb hδ.le).2)
  have hL : Q.real (pathEndpointAbove c) ≤ Q.real E := by
    apply le_of_tendsto (tendsto_measureReal_pathEndpointAbove_add_inv_pow Q c)
    apply Eventually.of_forall
    intro m
    have h' := hLower ((((2:ℝ)^m)⁻¹)/2) (by positivity)
    have he : (2:ℝ)*(((2:ℝ)^m)⁻¹/2) = ((2:ℝ)^m)⁻¹ := by ring
    rwa [he] at h'
  exact (hUpper.antisymm hL).trans (measureReal_poissonSwitchBrownianPathLaw_endpointAbove c)

theorem measureReal_poissonSwitchBrownianPathLaw_crossing {a : ℝ} (ha : 0 ≤ a) :
    (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).real (pathAbove a) =
      2*(poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a) := by
  let Q := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  let E := pathAbove a
  let T := pathEndpointAbove a
  let B := E ∩ pathEndpointAtMost a
  have hT : T ⊆ E := fun f hf ↦ ⟨1,hf⟩
  have hU : T ∪ B = E := by
    apply Subset.antisymm (union_subset hT inter_subset_left)
    intro f hf
    rcases le_or_gt (f 1) a with h | h
    · exact Or.inr ⟨hf,h⟩
    · exact Or.inl h
  have hd : Disjoint T B :=
    disjoint_left.mpr fun f hf hb ↦ (show a < f 1 from hf).not_ge hb.2
  change Q.real E = _
  rw [← hU,measureReal_union hd ((measurableSet_pathAbove a).inter (measurableSet_pathEndpointAtMost a))]
  have h := measureReal_poissonSwitchBrownianPathLaw_crossing_endpoint_le ha (b:=a) le_rfl
  rw [show 2*a-a = a by ring] at h
  change Q.real B = _ at h
  change Q.real (pathEndpointAbove a)+Q.real B = _
  rw [h,measureReal_poissonSwitchBrownianPathLaw_endpointAbove,two_mul]

end NHBandPoisson.PlanarPoissonSample
