module

public import NHBandPoisson.WeakObservationAlmostSureCoupling
public import NHBandPoisson.DiscreteObservationMismatch

/-! A coupling with nearly matching discrete observations can be
replaced by one that eventually matches every specified observation
and preserves almost-sure convergence of the continuous observations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped Topology ENNReal symmDiff

namespace NHBandPoisson

private theorem abs_map_real_sub_le_mismatch
    {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K]
    (μ : Measure Ω) [IsFiniteMeasure μ] {A B : Ω→K} (hA : Measurable A) (hB : Measurable B)
    {E : Set K} (hE : MeasurableSet E) :
    |(μ.map A).real E-(μ.map B).real E|≤μ.real {x | A x≠B x} := by
  rw [measureReal_def,measureReal_def,Measure.map_apply hA hE,Measure.map_apply hB hE]
  apply (abs_measureReal_sub_le_measureReal_symmDiff (hA hE).nullMeasurableSet (hB hE).nullMeasurableSet).trans
  refine measureReal_mono (fun x hx h ↦ ?_) (measure_ne_top μ _)
  simp [Set.mem_symmDiff,h] at hx

set_option maxHeartbeats 1600000 in
theorem exists_fullSequenceObservationCoupling_with_countableLabels
    {X Y K : Type*} {Ω : ℕ→Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace K] [Countable K] [DiscreteMeasurableSpace K]
    [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (A : ∀ n,Ω n→X) (hA : ∀ n,Measurable (A n)) (Z : Y→X) (hZ : Measurable Z)
    (U : ∀ n,ℕ→Ω n→K) (hU : ∀ n i,Measurable (U n i))
    (V : ℕ→Y→K) (hV : ∀ i,Measurable (V i))
    (P₀ : Measure ((Y×ℝ)×(∀ n,Ω n))) [IsProbabilityMeasure P₀]
    (hMargY : P₀.map (fun p ↦ p.1.1)=ν) (hMargA : ∀ n,P₀.map (fun p ↦ p.2 n)=μ n)
    (hAS : ∀ᵐ p ∂P₀,Tendsto (fun n ↦ A n (p.2 n)) atTop (𝓝 (Z p.1.1)))
    (hMatch : ∀ i,Tendsto (fun n ↦ P₀.real {p | U n i (p.2 n)≠V i p.1.1}) atTop (𝓝 0)) :
    ∃ P : Measure ((Y×ℝ)×(∀ n,Ω n)),
      P.map (fun p ↦ p.1.1)=ν ∧ (∀ n,P.map (fun p ↦ p.2 n)=μ n) ∧
        ∀ᵐ p ∂P,Tendsto (fun n ↦ A n (p.2 n)) atTop (𝓝 (Z p.1.1)) ∧
          ∀ i,∀ᶠ n in atTop,U n i (p.2 n)=V i p.1.1 := by
  let S := (Y×ℝ)×(∀ n,Ω n)
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  let Q := observationLaw ν hZ
  let : Nonempty X := nonempty_of_isProbabilityMeasure (Q:Measure X)
  let ε (j : ℕ) := (1/2:ℝ)^j
  have hε j : 0<ε j := by unfold ε; positivity
  choose l hl hFront hSmall using fun j ↦ exists_small_continuityLabels (Q:Measure X) (hε j)
  let I (j : ℕ) := ℕ×(Fin j→K)
  let F j n (x : Ω n) : I j := (l j (A n x),fun i ↦ U n i.val x)
  let G j (y : Y) : I j := (l j (Z y),fun i ↦ V i.val y)
  have hF j n : Measurable (F j n) :=
    ((hl j).comp (hA n)).prodMk (Measurable.of_eval fun i ↦ hU n i.val)
  have hG j : Measurable (G j) :=
    ((hl j).comp hZ).prodMk (Measurable.of_eval fun i ↦ hV i.val)
  have hLabel j : Tendsto (fun n ↦ P₀.real {p : S | l j (A n (π n p))≠l j (Z (τ p))}) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P₀
    · intro n
      exact (measurableSet_eq_fun ((hl j).comp ((hA n).comp (hπ n)))
        ((hl j).comp (hZ.comp hτ))).compl
    have hGood : ∀ᵐ q ∂(Q:Measure X),∀ k,q∉frontier (l j ⁻¹' {k}) := by
      rw [ae_all_iff]
      exact fun k ↦ measure_eq_zero_iff_ae_notMem.mp (hFront j k)
    have hMapQ : P₀.map (Z ∘ τ)=(Q:Measure X) := by
      rw [← Measure.map_map hZ hτ,hMargY]
      rfl
    have hLift := ae_of_ae_map (hZ.comp hτ).aemeasurable (hMapQ.symm ▸ hGood)
    filter_upwards [hAS,hLift] with p hp hGood
    let k := l j (Z (τ p))
    let D := l j ⁻¹' {k}
    have hD : Z (τ p)∈D := rfl
    have hInterior : Z (τ p)∈interior D := by
      by_contra! h
      exact hGood k ⟨subset_closure hD,h⟩
    exact (hp.eventually (mem_interior_iff_mem_nhds.mp hInterior)).mono fun n hn ↦ not_not.mpr hn
  have hTuple j : Tendsto (fun n ↦ P₀.real {p : S | F j n (π n p)≠G j (τ p)}) atTop (𝓝 0) := by
    let B n := {p : S | l j (A n (π n p))≠l j (Z (τ p))}
    let D n (i : Fin j) := {p : S | U n i.val (π n p)≠V i.val (τ p)}
    have hLe n : P₀.real {p : S | F j n (π n p)≠G j (τ p)}≤
        P₀.real (B n)+∑ i : Fin j,P₀.real (D n i) := by
      have hSub : {p : S | F j n (π n p)≠G j (τ p)}⊆B n∪⋃ i,D n i := by
        intro p hp
        by_contra! hn
        apply hp
        apply Prod.ext
        · exact not_not.mp (fun h ↦ hn (Or.inl h))
        · funext i
          exact not_not.mp (fun h ↦ hn (Or.inr (mem_iUnion.mpr ⟨i,h⟩)))
      apply (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans ?_)
      exact add_le_add le_rfl (measureReal_iUnion_fintype_le (μ:=P₀) (D n))
    have hSum : Tendsto (fun n ↦ ∑ i : Fin j,P₀.real (D n i)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun (i : Fin j) _ ↦ hMatch i.val)
    have hTotal : Tendsto (fun n ↦ P₀.real (B n)+∑ i : Fin j,P₀.real (D n i)) atTop (𝓝 0) := by
      simpa only [zero_add] using (hLabel j).add hSum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTotal (fun _ ↦ measureReal_nonneg) hLe
  have hVar j η (hη : 0<η) : ∀ᶠ n in atTop,∀ E : Set (I j),
      |((μ n).map (F j n)).real E-(ν.map (G j)).real E|≤η := by
    filter_upwards [(hTuple j).eventually (gt_mem_nhds hη)] with n hn E
    have hE : MeasurableSet E := MeasurableSet.of_discrete
    have hMA : P₀.map (F j n ∘ π n)=(μ n).map (F j n) := by
      rw [← Measure.map_map (hF j n) (hπ n),hMargA n]
    have hMY : P₀.map (G j ∘ τ)=ν.map (G j) := by
      rw [← Measure.map_map (hG j) hτ,hMargY]
    rw [← hMA,← hMY]
    exact (abs_map_real_sub_le_mismatch P₀ ((hF j n).comp (hπ n)) ((hG j).comp hτ) hE).trans hn.le
  obtain ⟨d,hd,P,hProduct,hMarg,hAgree⟩ :=
    exists_fullSequenceCommonUniformLabelCoupling μ ν F G hF hG hVar
  refine ⟨P,?_,hMarg,?_⟩
  · change P.map (Prod.fst ∘ Prod.fst)=ν
    rw [← Measure.map_map measurable_fst measurable_fst,hProduct,Measure.map_fst_prod,measure_univ,one_smul]
  have hLim : Tendsto (ε ∘ d) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp hd
  filter_upwards [hAgree] with p hp
  refine ⟨?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hp,hLim.eventually (gt_mem_nhds hη)] with n hn hSmallN
    exact (hSmall (d n) _ _ (congrArg Prod.fst hn)).trans_lt hSmallN
  · intro i
    filter_upwards [hp,hd.eventually (eventually_gt_atTop i)] with n hn hi
    exact congrFun (congrArg Prod.snd hn) (⟨i,hi⟩ : Fin (d n))

theorem exists_fullSequenceObservationCoupling_with_countableLabels_of_pseudometrizable
    {X Y K : Type*} {Ω : ℕ→Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace K] [Countable K] [DiscreteMeasurableSpace K]
    [∀ n,MeasurableSpace (Ω n)]
    (μ : ∀ n,Measure (Ω n)) [∀ n,IsProbabilityMeasure (μ n)]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (A : ∀ n,Ω n→X) (hA : ∀ n,Measurable (A n)) (Z : Y→X) (hZ : Measurable Z)
    (U : ∀ n,ℕ→Ω n→K) (hU : ∀ n i,Measurable (U n i))
    (V : ℕ→Y→K) (hV : ∀ i,Measurable (V i))
    (P₀ : Measure ((Y×ℝ)×(∀ n,Ω n))) [IsProbabilityMeasure P₀]
    (hMargY : P₀.map (fun p ↦ p.1.1)=ν) (hMargA : ∀ n,P₀.map (fun p ↦ p.2 n)=μ n)
    (hAS : ∀ᵐ p ∂P₀,Tendsto (fun n ↦ A n (p.2 n)) atTop (𝓝 (Z p.1.1)))
    (hMatch : ∀ i,Tendsto (fun n ↦ P₀.real {p | U n i (p.2 n)≠V i p.1.1}) atTop (𝓝 0)) :
    ∃ P : Measure ((Y×ℝ)×(∀ n,Ω n)),
      P.map (fun p ↦ p.1.1)=ν ∧ (∀ n,P.map (fun p ↦ p.2 n)=μ n) ∧
        ∀ᵐ p ∂P,Tendsto (fun n ↦ A n (p.2 n)) atTop (𝓝 (Z p.1.1)) ∧
          ∀ i,∀ᶠ n in atTop,U n i (p.2 n)=V i p.1.1 := by
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  exact exists_fullSequenceObservationCoupling_with_countableLabels μ ν A hA Z hZ U hU V hV
    P₀ hMargY hMargA hAS hMatch

end NHBandPoisson
