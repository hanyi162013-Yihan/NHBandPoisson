module

public import NHBandPoisson.FullSequenceLabelCoupling
public import NHBandPoisson.DiscreteProbabilityVariation
public import NHBandPoisson.IndependentEmpiricalWeakLimit
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Metrizable.Uniformity

/-! Transfer a weak observation limit to a full-sequence almost-sure
coupling while preserving the laws of the underlying samples. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped Topology ENNReal

namespace NHBandPoisson

theorem exists_small_continuityLabels {X : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [Nonempty X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (Q : Measure X) [IsFiniteMeasure Q] {ε : ℝ} (hε : 0<ε) :
    ∃ l : X→ℕ,Measurable l ∧ (∀ j,Q (frontier (l ⁻¹' {j}))=0) ∧
      ∀ x y,l x=l y → dist x y≤ε := by
  classical
  obtain ⟨c,hc⟩ := exists_dense_seq X
  have hRadius (j : ℕ) : ∃ r∈Ioo (ε/4) (ε/2),Q (frontier (ball (c j) r))=0 := by
    obtain ⟨r,hr,hNull⟩ := exists_null_frontier_thickening Q {c j}
      (show ε/4<ε/2 by linarith)
    exact ⟨r,hr,by simpa only [thickening_singleton] using hNull⟩
  choose r hr hNull using hRadius
  let U (j : ℕ) := ball (c j) (r j)
  have hCover (x : X) : ∃ j,x∈U j := by
    obtain ⟨j,hj⟩ := hc.exists_dist_lt x (show 0<ε/4 by positivity)
    exact ⟨j,hj.trans (hr j).1⟩
  let l (x : X) := Nat.find (hCover x)
  let V (j : ℕ) := ⋃ i∈Finset.range j,U i
  have hCell j : l ⁻¹' {j}=U j \ V j := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,Set.mem_sdiff,V,mem_iUnion,Finset.mem_range,
      not_exists]
    change Nat.find (hCover x)=j ↔ x∈U j ∧ ∀ i,i<j → x∉U i
    exact Nat.find_eq_iff _
  have hM j : MeasurableSet (l ⁻¹' {j}) := by
    rw [hCell]
    exact isOpen_ball.measurableSet.diff ((Finset.range j).measurableSet_biUnion (fun _ _ ↦ isOpen_ball.measurableSet))
  refine ⟨l,measurable_to_countable' hM,?_,?_⟩
  · intro j
    have hB : Q (frontier (V j))=0 := by
      apply measure_mono_null (Finset.frontier_biUnion_subset _ _)
      exact measure_biUnion_null_iff (Finset.range j).finite_toSet.countable |>.mpr (fun i _ ↦ hNull i)
    rw [hCell,sdiff_eq]
    apply measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))
    rw [frontier_compl]
    exact measure_union_null (hNull j) hB
  · intro x y hxy
    have hx : dist x (c (l x))<r (l x) := Nat.find_spec (hCover x)
    have hy : dist y (c (l x))<r (l x) := by
      rw [hxy]
      exact Nat.find_spec (hCover y)
    have ht := dist_triangle_right x y (c (l x))
    linarith only [hx,hy,ht,(hr (l x)).2]

/-- Weak convergence of observations in a separable pseudometric space
can be realized almost surely, with the original law of every input sample. -/
theorem exists_fullSequenceObservationCoupling_of_weak
    {X Y : Type*} {Ω : ℕ→Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (A : ∀ n,Ω n→X) (hA : ∀ n,Measurable (A n)) (Z : Y→X) (hZ : Measurable Z)
    (h : Tendsto (fun n ↦ observationLaw (μ n) (hA n)) atTop (𝓝 (observationLaw ν hZ))) :
    ∃ P : Measure ((Y×ℝ)×(∀ n,Ω n)),
      P.map (fun p ↦ p.1.1)=ν ∧ (∀ n,P.map (fun p ↦ p.2 n)=μ n) ∧
        ∀ᵐ p ∂P,Tendsto (fun n ↦ A n (p.2 n)) atTop (𝓝 (Z p.1.1)) := by
  let P n := observationLaw (μ n) (hA n)
  let Q := observationLaw ν hZ
  letI : Nonempty X := nonempty_of_isProbabilityMeasure (Q:Measure X)
  let ε (j : ℕ) := (1/2:ℝ)^j
  have hε j : 0<ε j := by unfold ε; positivity
  choose l hl hNull hClose using fun j ↦ exists_small_continuityLabels (Q:Measure X) (hε j)
  let f j n := l j ∘ A n
  let g j := l j ∘ Z
  have hf j n : Measurable (f j n) := (hl j).comp (hA n)
  have hg j : Measurable (g j) := (hl j).comp hZ
  have hTV j : TendstoUniformly (fun n S ↦ ((μ n).map (f j n)).real S)
      (fun S ↦ (ν.map (g j)).real S) atTop := by
    let P' n := (μ n).map (f j n)
    let Q' := ν.map (g j)
    have hP' (n : ℕ) : IsProbabilityMeasure (P' n) :=
      (Measure.isProbabilityMeasure_map_iff (hf j n).aemeasurable).mpr inferInstance
    have hQ' : IsProbabilityMeasure Q' :=
      (Measure.isProbabilityMeasure_map_iff (hg j).aemeasurable).mpr inferInstance
    apply tendstoUniformly_discreteProbability_of_singletons P' Q'
    intro k
    have hRead n : (P' n).real {k}=(P n:Measure X).real (l j ⁻¹' {k}) := by
      change ((μ n).map (l j ∘ A n)).real {k}=((μ n).map (A n)).real _
      rw [← Measure.map_map (hl j) (hA n),measureReal_def,Measure.map_apply (hl j) (measurableSet_singleton _)]
      rfl
    have hReadQ : Q'.real {k}=(Q:Measure X).real (l j ⁻¹' {k}) := by
      change (ν.map (l j ∘ Z)).real {k}=(ν.map Z).real _
      rw [← Measure.map_map (hl j) hZ,measureReal_def,Measure.map_apply (hl j) (measurableSet_singleton _)]
      rfl
    simp_rw [hRead,hReadQ,measureReal_def]
    exact (ENNReal.continuousAt_toReal (measure_ne_top (Q:Measure X) _)).tendsto.comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h (hNull j k))
  obtain ⟨d,hd,P₀,hP₀,hMarg,hAgree⟩ := exists_fullSequenceCommonUniformLabelCoupling μ ν f g hf hg
    (fun j η hη ↦ by
      filter_upwards [Metric.tendstoUniformly_iff.mp (hTV j) η hη] with n hn S
      exact le_of_lt (by simpa only [Real.dist_eq,abs_sub_comm] using hn S))
  refine ⟨P₀,?_,hMarg,?_⟩
  · change P₀.map (Prod.fst ∘ Prod.fst)=ν
    rw [← Measure.map_map measurable_fst measurable_fst,hP₀,Measure.map_fst_prod,measure_univ,one_smul]
  have hSmall : Tendsto (ε ∘ d) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp hd
  filter_upwards [hAgree] with p hp
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hp,hSmall.eventually (gt_mem_nhds hη)] with n hLabel hn
  exact (hClose (d n) _ _ hLabel).trans_lt hn

theorem exists_fullSequenceObservationCoupling_of_pseudometrizable
    {X Y : Type*} {Ω : ℕ→Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (A : ∀ n,Ω n→X) (hA : ∀ n,Measurable (A n)) (Z : Y→X) (hZ : Measurable Z)
    (h : Tendsto (fun n ↦ observationLaw (μ n) (hA n)) atTop (𝓝 (observationLaw ν hZ))) :
    ∃ P : Measure ((Y×ℝ)×(∀ n,Ω n)),
      P.map (fun p ↦ p.1.1)=ν ∧ (∀ n,P.map (fun p ↦ p.2 n)=μ n) ∧
        ∀ᵐ p ∂P,Tendsto (fun n ↦ A n (p.2 n)) atTop (𝓝 (Z p.1.1)) := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  exact exists_fullSequenceObservationCoupling_of_weak μ ν A hA Z hZ h

end NHBandPoisson
