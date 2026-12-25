module

public import NHBandPoisson.UnitDyadicInterpolationLinearMap
public import NHBandPoisson.WeakObservationLawStability
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! Tightness of the mark and path marginals and convergence
of all dyadic readouts determine the joint path limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

local notation "Path" => C(unitInterval,ℝ)

theorem eq_of_marked_path_readouts
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Z : ℕ → Type*} [∀ d, MeasurableSpace (Z d)]
    (P Q : ProbabilityMeasure (X×Y)) (E : ∀ d, Y → Z d) (I : ∀ d, Z d → Y)
    (hE : ∀ d, Measurable (E d)) (hI : ∀ d, Measurable (I d))
    (hClose : ∀ y, Tendsto (fun d ↦ I d (E d y)) atTop (𝓝 y))
    (h : ∀ d, P.map (Prod.map id (E d)) = Q.map (Prod.map id (E d))) : P=Q := by
  let A (d : ℕ) := Prod.map (id : X → X) (E d)
  let B (d : ℕ) := Prod.map (id : X → X) (I d)
  let G (d : ℕ) := B d ∘ A d
  have hA (d : ℕ) : Measurable (A d) := measurable_id.prodMap (hE d)
  have hB (d : ℕ) : Measurable (B d) := measurable_id.prodMap (hI d)
  have hG (d : ℕ) : Measurable (G d) := (hB d).comp (hA d)
  have hMap (d : ℕ) : P.map (G d)=Q.map (G d) := by
    have he := congrArg (fun R : ProbabilityMeasure (X×Z d) ↦
      (R : Measure _).map (B d)) (h d)
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map] at he ⊢
    rwa [Measure.map_map (hB d) (hA d),Measure.map_map (hB d) (hA d)] at he
  have hPoint (p : X×Y) : Tendsto (fun d ↦ G d p) atTop (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (hClose p.2)
  have hW (R : ProbabilityMeasure (X×Y)) : Tendsto (fun d ↦ R.map (G d)) atTop (𝓝 R) := by
    have hT := tendsto_observationLaw_of_ae_tendsto (R : Measure (X×Y)) hG measurable_id (ae_of_all _ hPoint)
    have he : observationLaw (R : Measure (X×Y)) measurable_id=R :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rwa [he] at hT
  exact tendsto_nhds_unique ((hW P).congr hMap) (hW Q)

private theorem isTightMeasureSet_probabilityMeasure_range_of_tendsto {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (R : ℕ → ProbabilityMeasure Y) (S : ProbabilityMeasure Y)
    (hR : Tendsto R atTop (𝓝 S)) :
    IsTightMeasureSet {((μ : ProbabilityMeasure Y) : Measure Y) | μ∈range R} := by
  have hC := hR.isCompact_insert_range
  exact isTightMeasureSet_of_isCompact_closure
    (hC.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hC.isClosed))

set_option maxHeartbeats 2400000 in
theorem tendsto_markedPathLaw_of_marginals_and_readouts
    {X Y : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {Z : ℕ → Type*} [∀ d, MetricSpace (Z d)] [∀ d, SecondCountableTopology (Z d)]
    [∀ d, MeasurableSpace (Z d)] [∀ d, BorelSpace (Z d)]
    (P : ℕ → ProbabilityMeasure (X×Y)) (Q : ProbabilityMeasure (X×Y))
    (E : ∀ d, Y → Z d) (I : ∀ d, Z d → Y)
    (hE : ∀ d, Continuous (E d)) (hI : ∀ d, Continuous (I d))
    (hClose : ∀ y, Tendsto (fun d ↦ I d (E d y)) atTop (𝓝 y))
    (h₁ : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 (Q.map Prod.fst)))
    (h₂ : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 (Q.map Prod.snd)))
    (hD : ∀ d, Tendsto (fun n ↦ (P n).map (Prod.map id (E d)))
      atTop (𝓝 (Q.map (Prod.map id (E d))))) :
    Tendsto P atTop (𝓝 Q) := by
  let R₁ (n : ℕ) := (P n).map Prod.fst
  let R₂ (n : ℕ) := (P n).map Prod.snd
  have hT₁ := isTightMeasureSet_probabilityMeasure_range_of_tendsto R₁ _ h₁
  have hT₂ := isTightMeasureSet_probabilityMeasure_range_of_tendsto R₂ _ h₂
  have hPT : IsTightMeasureSet {((μ : ProbabilityMeasure (X×Y)) : Measure (X×Y)) | μ∈range P} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hε' : 0<ε/2 := ENNReal.div_pos_iff.mpr ⟨hε.ne',by norm_num⟩
    obtain ⟨A,hA,hB₁⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT₁ (ε/2) hε'
    obtain ⟨B,hB,hB₂⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hT₂ (ε/2) hε'
    refine ⟨A×ˢB,hA.prod hB,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
    have hS : (A×ˢB)ᶜ=(Prod.fst ⁻¹' Aᶜ)∪(Prod.snd ⁻¹' Bᶜ) := by
      ext p
      simp only [mem_compl_iff,mem_prod,mem_union,mem_preimage]
      tauto
    let μ := (P n : Measure (X×Y))
    have hM₁ : μ (Prod.fst ⁻¹' Aᶜ)≤ε/2 := by
      rw [← Measure.map_apply measurable_fst hA.isClosed.measurableSet.compl]
      exact hB₁ _ ⟨R₁ n,mem_range_self n,rfl⟩
    have hM₂ : μ (Prod.snd ⁻¹' Bᶜ)≤ε/2 := by
      rw [← Measure.map_apply measurable_snd hB.isClosed.measurableSet.compl]
      exact hB₂ _ ⟨R₂ n,mem_range_self n,rfl⟩
    rw [hS]
    exact (measure_union_le _ _).trans ((add_le_add hM₁ hM₂).trans_eq (ENNReal.add_halves ε))
  have hCompact := isCompact_closure_of_isTightMeasureSet hPT
  apply Filter.tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨S,_,ψ,hψ,hS⟩ := hCompact.isSeqCompact (fun n ↦ subset_closure (mem_range_self (φ n)))
  refine ⟨ψ,?_⟩
  have he : S=Q := by
    apply eq_of_marked_path_readouts S Q E I (fun d ↦ (hE d).measurable) (fun d ↦ (hI d).measurable) hClose
    intro d
    let F := Prod.map (id : X → X) (E d)
    have hF : Continuous F := continuous_id.prodMap (hE d)
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hS hF
    have h2 := (hD d).comp (hφ.comp hψ.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  exact he ▸ hS

theorem tendsto_markedPathLaw_of_marginals_and_dyadic
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → ProbabilityMeasure (X×Path)) (Q : ProbabilityMeasure (X×Path))
    (h₁ : Tendsto (fun n ↦ (P n).map Prod.fst) atTop (𝓝 (Q.map Prod.fst)))
    (h₂ : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 (Q.map Prod.snd)))
    (hD : ∀ d, Tendsto (fun n ↦ (P n).map (Prod.map id (unitDyadicPathEvalCLM d)))
      atTop (𝓝 (Q.map (Prod.map id (unitDyadicPathEvalCLM d))))) :
    Tendsto P atTop (𝓝 Q) := by
  exact tendsto_markedPathLaw_of_marginals_and_readouts P Q
    (fun d ↦ unitDyadicPathEvalCLM d) (fun d ↦ unitDyadicGridInterpolateCLM d)
    (fun d ↦ (unitDyadicPathEvalCLM d).continuous)
    (fun d ↦ (unitDyadicGridInterpolateCLM d).continuous)
    tendsto_unitDyadicGridInterpolateCLM_eval h₁ h₂ hD

end NHBandPoisson
