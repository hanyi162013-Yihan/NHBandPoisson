module

public import PeriodicBands.IndependentComplexPairSampling

/-! # Symmetric pair tests can localize fresh fair randomness without changing the law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem event_restricted_map_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Ω → Ω) (hT : MeasurePreserving T μ μ)
    (E : Set Ω) [DecidablePred (· ∈ E)] (hE : MeasurableSet E) (hInv : T ⁻¹' E = E) :
    MeasurePreserving (fun x => if x ∈ E then T x else x) μ μ := by
  classical
  let f := fun x => if x ∈ E then T x else x
  have hfm : Measurable f := Measurable.ite hE hT.measurable measurable_id
  have hRestr : MeasurePreserving T (μ.restrict E) (μ.restrict E) := by
    simpa only [hInv] using hT.restrict_preimage hE
  have hMapE : Measure.map f (μ.restrict E) = μ.restrict E := by
    calc
      _ = Measure.map T (μ.restrict E) := Measure.map_congr (by
        filter_upwards [ae_restrict_mem hE] with x hx
        simp only [f, if_pos hx])
      _ = _ := hRestr.map_eq
  have hMapC : Measure.map f (μ.restrict Eᶜ) = μ.restrict Eᶜ := by
    calc
      _ = Measure.map id (μ.restrict Eᶜ) := Measure.map_congr (by
        filter_upwards [ae_restrict_mem hE.compl] with x hx
        simp only [f, if_neg hx, id_eq])
      _ = _ := Measure.map_id
  refine ⟨hfm, ?_⟩
  calc
    _ = Measure.map f (μ.restrict E + μ.restrict Eᶜ) := by rw [Measure.restrict_add_restrict_compl hE]
    _ = μ.restrict E + μ.restrict Eᶜ := by rw [Measure.map_add _ _ hfm, hMapE, hMapC]
    _ = μ := Measure.restrict_add_restrict_compl hE

theorem fair_readout_choice_measurePreserving {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ : Measure Ω) [SFinite μ] (ν : Measure Λ) (f g : Ω → Λ)
    (hf : MeasurePreserving f μ ν) (hg : MeasurePreserving g μ ν) :
    MeasurePreserving (fun q : Bool × Ω => if q.1 then f q.2 else g q.2)
      ((bernoulliMeasure true false fairChoiceParameter).prod μ) ν := by
  classical
  let F := fun q : Bool × Ω => if q.1 then f q.2 else g q.2
  have hF : Measurable F := Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hf.measurable.comp measurable_snd) (hg.measurable.comp measurable_snd)
  have hTrue : Measure.map F ((Measure.dirac true).prod μ) = ν := by
    rw [Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
    exact hf.map_eq
  have hFalse : Measure.map F ((Measure.dirac false).prod μ) = ν := by
    rw [Measure.dirac_prod, Measure.map_map hF measurable_prodMk_left]
    exact hg.map_eq
  refine ⟨hF, ?_⟩
  rw [bernoulliMeasure, Measure.add_prod]
  simp only [Measure.prod_smul_left]
  rw [Measure.map_add _ _ hF, Measure.map_smul _ hF.aemeasurable,
    Measure.map_smul _ hF.aemeasurable, hTrue, hFalse, ← add_smul]
  have hSum : unitInterval.toNNReal fairChoiceParameter +
      unitInterval.toNNReal (unitInterval.symm fairChoiceParameter) = 1 := by
    ext
    norm_num [fairChoiceParameter, unitInterval.coe_toNNReal]
  rw [hSum, one_smul]

def selectiveComplexPairSample (E : Set (ℂ × ℂ)) (q : (ℂ × ℂ) × Bool) : ℂ := by
  classical
  exact if q.1 ∈ E then (if q.2 then q.1.1 else q.1.2) else q.1.1

theorem selective_complex_pair_sample_measurePreserving (μ : Measure ℂ) [IsProbabilityMeasure μ]
    (E : Set (ℂ × ℂ)) (hE : MeasurableSet E) (hSymm : Prod.swap ⁻¹' E = E) :
    MeasurePreserving (selectiveComplexPairSample E)
      ((μ.prod μ).prod (bernoulliMeasure true false fairChoiceParameter)) μ := by
  classical
  let T := fun q : ℂ × ℂ => if q ∈ E then q.swap else q
  have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) := event_restricted_map_measurePreserving
    (μ.prod μ) Prod.swap (Measure.measurePreserving_swap (μ := μ) (ν := μ)) E hE hSymm
  have hg : MeasurePreserving (fun q : ℂ × ℂ => if q ∈ E then q.2 else q.1) (μ.prod μ) μ := by
    convert measurePreserving_fst.comp hT using 1
    funext q
    by_cases he : q ∈ E <;> simp [T, he]
  have hChoice := fair_readout_choice_measurePreserving (μ.prod μ) μ Prod.fst
    (fun q : ℂ × ℂ => if q ∈ E then q.2 else q.1) measurePreserving_fst hg
  have h := hChoice.comp (Measure.measurePreserving_swap (μ := μ.prod μ))
  convert h using 1
  funext q
  by_cases he : q.1 ∈ E <;> cases q.2 <;> simp [selectiveComplexPairSample, he]

def selectiveComplexPairVectorSample {ι : Type*} (E : Set (ℂ × ℂ))
    (q : (ι → ℂ × ℂ) × (ι → Bool)) : ι → ℂ := fun i => selectiveComplexPairSample E (q.1 i, q.2 i)

theorem selective_complex_pair_vector_sample_measurePreserving {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] (E : Set (ℂ × ℂ)) (hE : MeasurableSet E)
    (hSymm : Prod.swap ⁻¹' E = E) :
    MeasurePreserving (selectiveComplexPairVectorSample (ι := ι) E)
      ((Measure.pi (fun _ : ι => μ.prod μ)).prod (EllipticLaw.subsetSamplingMeasure fairChoiceParameter))
      (Measure.pi (fun _ : ι => μ)) := by
  have hSplit := measurePreserving_arrowProdEquivProdArrow (ℂ × ℂ) Bool ι
    (fun _ => μ.prod μ) (fun _ => bernoulliMeasure true false fairChoiceParameter)
  exact (measurePreserving_pi _ _ (fun _ : ι =>
    selective_complex_pair_sample_measurePreserving μ E hE hSymm)).comp hSplit.symm

end PeriodicBands
