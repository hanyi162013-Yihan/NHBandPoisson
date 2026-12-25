module

public import NHBandPoisson.LocallyFiniteVagueSecondCountable

/-! A finite observation converges weakly exactly when it converges
vaguely and its total mass converges. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Topology NNReal ENNReal CompactlySupported

namespace NHBandPoisson.FiniteBorelObservation

open LocallyFiniteBorelObservation (finite testIntegral continuous_iff_testIntegral)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem continuous_finite : Continuous (finite : FiniteBorelObservation X→LocallyFiniteBorelObservation X) := by
  apply continuous_iff_testIntegral.mpr
  intro f
  exact (FiniteMeasure.continuous_integral_boundedContinuousFunction f.toBoundedContinuousFunction).comp
    isEmbedding_finiteMeasure.continuous

def finiteMassCoordinates (p : FiniteBorelObservation X) : LocallyFiniteBorelObservation X×ℝ :=
  (finite p,(p.finiteMeasure:Measure X).real univ)

theorem continuous_finiteMassCoordinates : Continuous (finiteMassCoordinates (X:=X)) := by
  refine continuous_finite.prodMk ?_
  exact NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp isEmbedding_finiteMeasure.continuous)

private def truncateTest (χ : C_c(X,ℝ)) (f : BoundedContinuousFunction X ℝ) : C_c(X,ℝ) :=
  ⟨⟨fun x ↦ χ x*f x,χ.continuous.mul f.continuous⟩,χ.hasCompactSupport.mul_right⟩

private theorem abs_integral_sub_truncateTest_le (μ : FiniteBorelObservation X)
    (χ : C_c(X,ℝ)) (f : BoundedContinuousFunction X ℝ) (hχ : ∀ x,χ x∈Icc (0:ℝ) 1) :
    |(∫ x,f x ∂(μ.finiteMeasure:Measure X))-testIntegral (truncateTest χ f) (finite μ)|≤
      ‖f‖*((μ.finiteMeasure:Measure X).real univ-testIntegral χ (finite μ)) := by
  let ν : Measure X := μ.finiteMeasure
  have hf : Integrable f ν := BoundedContinuousFunction.integrable (μ:=ν) f
  have hχI : Integrable χ ν := χ.integrable
  have hGi : Integrable (truncateTest χ f) ν := (truncateTest χ f).integrable
  have hH : Integrable (fun x ↦ ‖f‖*(1-χ x)) ν := ((integrable_const (1:ℝ)).sub hχI).const_mul _
  change |(∫ x,f x ∂ν)-(∫ x,truncateTest χ f x ∂ν)|≤‖f‖*(ν.real univ-∫ x,χ x ∂ν)
  have hOne : (∫ _ : X,(1:ℝ) ∂ν)=ν.real univ := by simp
  rw [← integral_sub hf hGi,← Real.norm_eq_abs,← hOne,← integral_sub (integrable_const _) hχI,
    ← integral_const_mul]
  apply norm_integral_le_of_norm_le hH
  refine ae_of_all _ fun x ↦ ?_
  change ‖f x-χ x*f x‖≤‖f‖*(1-χ x)
  rw [show f x-χ x*f x=(1-χ x)*f x by ring,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (hχ x).2),mul_comm ‖f‖]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (sub_nonneg.mpr (hχ x).2)

variable [T2Space X] [RegularSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]

private theorem exists_truncateTest_small_complement (μ : FiniteBorelObservation X)
    {η : ℝ} (hη : 0<η) :
    ∃ χ : C_c(X,ℝ),(∀ x,χ x∈Icc (0:ℝ) 1) ∧
      (μ.finiteMeasure:Measure X).real univ-testIntegral χ (finite μ)<η := by
  let ν : Measure X := μ.finiteMeasure
  let K := CompactExhaustion.choice X
  have hK : Tendsto (fun n ↦ ν (K n)) atTop (𝓝 (ν univ)) := by
    rw [← K.iUnion_eq]
    exact tendsto_measure_iUnion_atTop (fun _ _ h ↦ K.subset h)
  have hReal : Tendsto (fun n ↦ ν.real (K n)) atTop (𝓝 (ν.real univ)) :=
    (ENNReal.continuousAt_toReal (measure_ne_top ν univ)).tendsto.comp hK
  obtain ⟨n,hn⟩ := ((tendsto_order.mp hReal).1 (ν.real univ-η) (by linarith)).exists
  obtain ⟨g,hOne,_,hCompact,hRange⟩ :=
    exists_continuous_one_zero_of_isCompact (K.isCompact n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
  let χ : C_c(X,ℝ) := ⟨g,hCompact⟩
  have hBound : ν.real (K n)≤testIntegral χ (finite μ) :=
    LocallyFiniteBorelObservation.measureReal_le_testIntegral_of_eq_one (K.isCompact n)
      (finite μ) χ (fun x ↦ (hRange x).1) hOne
  exact ⟨χ,hRange,by change ν.real univ-testIntegral χ (finite μ)<η; linarith⟩

theorem tendsto_of_finiteMassCoordinates {I : Type*} {l : Filter I}
    {p : I→FiniteBorelObservation X} {q : FiniteBorelObservation X}
    (h : Tendsto (finiteMassCoordinates ∘ p) l (𝓝 (finiteMassCoordinates q))) :
    Tendsto p l (𝓝 q) := by
  apply isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff.mpr
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := (ε/4)/(‖f‖+1)
  have hη : 0<η := by unfold η; positivity
  obtain ⟨χ,hχ,hq⟩ := exists_truncateTest_small_complement q hη
  have hTrunc : Tendsto (fun i ↦ testIntegral (truncateTest χ f) (finite (p i))) l
      (𝓝 (testIntegral (truncateTest χ f) (finite q))) :=
    (LocallyFiniteBorelObservation.continuous_testIntegral _).continuousAt.tendsto.comp h.fst_nhds
  have hχConv : Tendsto (fun i ↦ testIntegral χ (finite (p i))) l (𝓝 (testIntegral χ (finite q))) :=
    (LocallyFiniteBorelObservation.continuous_testIntegral _).continuousAt.tendsto.comp h.fst_nhds
  have hMass : Tendsto (fun i ↦ ((p i).finiteMeasure:Measure X).real univ-testIntegral χ (finite (p i))) l
      (𝓝 ((q.finiteMeasure:Measure X).real univ-testIntegral χ (finite q))) := h.snd_nhds.sub hχConv
  have hηBound : ‖f‖*η≤ε/4 := by
    have he : (‖f‖+1)*η=ε/4 := mul_div_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le).trans_eq he
  filter_upwards [hMass.eventually (gt_mem_nhds hq),Metric.tendsto_nhds.mp hTrunc (ε/4) (by positivity)]
    with i hi hNear
  let a := ∫ x,f x ∂((p i).finiteMeasure:Measure X)
  let b := testIntegral (truncateTest χ f) (finite (p i))
  let c := testIntegral (truncateTest χ f) (finite q)
  let d := ∫ x,f x ∂(q.finiteMeasure:Measure X)
  change dist a d<ε
  change dist b c<ε/4 at hNear
  rw [Real.dist_eq] at hNear ⊢
  have hl : |a-b|≤ε/4 := (abs_integral_sub_truncateTest_le (p i) χ f hχ).trans
    ((mul_le_mul_of_nonneg_left hi.le (norm_nonneg _)).trans hηBound)
  have hr : |c-d|≤ε/4 := by
    rw [abs_sub_comm]
    exact (abs_integral_sub_truncateTest_le q χ f hχ).trans
      ((mul_le_mul_of_nonneg_left hq.le (norm_nonneg _)).trans hηBound)
  linarith only [hl,hr,hNear,hε,abs_sub_le a b d,abs_sub_le b c d]

theorem isEmbedding_finiteMassCoordinates : IsEmbedding (finiteMassCoordinates (X:=X)) := by
  refine ⟨?_,?_⟩
  · apply isInducing_iff_nhds.mpr
    intro p
    refine le_antisymm (Filter.map_le_iff_le_comap.mp continuous_finiteMassCoordinates.continuousAt.tendsto) ?_
    exact tendsto_id'.mp (tendsto_of_finiteMassCoordinates tendsto_comap)
  · intro p q hpq
    have hF : finite p=finite q := congrArg Prod.fst hpq
    cases p
    cases q
    congr
    apply FiniteMeasure.toMeasure_injective
    exact congrArg LocallyFiniteBorelObservation.measure hF

theorem measurable_of_measurable_underlying_measure {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → FiniteBorelObservation X}
    (hF : Measurable (fun p ↦ ((F p).finiteMeasure : Measure X))) : Measurable F := by
  have hV : Measurable (fun p ↦ finite (F p)) :=
    LocallyFiniteBorelObservation.measurable_of_measurable_underlying_measure hF
  have hM : Measurable (fun p ↦ ((F p).finiteMeasure : Measure X).real univ) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp hF).ennreal_toReal
  have hC : Measurable (finiteMassCoordinates ∘ F) := hV.prodMk hM
  apply Measurable.of_comap_le
  change (borel (FiniteBorelObservation X)).comap F ≤ _
  have he : borel (FiniteBorelObservation X) =
      (inferInstance : MeasurableSpace (LocallyFiniteBorelObservation X × ℝ)).comap finiteMassCoordinates := by
    rw [isEmbedding_finiteMassCoordinates.isInducing.eq_induced,borel_comap,
      ← BorelSpace.measurable_eq (α := LocallyFiniteBorelObservation X × ℝ)]
  rw [he,MeasurableSpace.comap_comp]
  exact hC.comap_le

instance : SecondCountableTopology (FiniteBorelObservation X) :=
  isEmbedding_finiteMassCoordinates.isInducing.secondCountableTopology

instance : TopologicalSpace.PseudoMetrizableSpace (FiniteBorelObservation X) :=
  isEmbedding_finiteMassCoordinates.isInducing.pseudoMetrizableSpace

end NHBandPoisson.FiniteBorelObservation
