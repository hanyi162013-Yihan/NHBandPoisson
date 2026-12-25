module

public import PeriodicBands.IndependentMixtureChoice
public import PeriodicBands.FairProductSmallBall

/-! # An arbitrary complex law sampled by an independent pair and a fair bit -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def complexIndependentPairChoice (q : Bool × (ℂ × ℂ)) : ℂ :=
  if q.1 then q.2.1 else q.2.2

theorem complex_independent_pair_choice_measurable : Measurable complexIndependentPairChoice :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_snd.fst measurable_snd.snd

theorem complex_independent_pair_choice_true_map (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Measure.map complexIndependentPairChoice ((Measure.dirac true).prod (μ.prod μ)) = μ := by
  rw [Measure.dirac_prod, Measure.map_map complex_independent_pair_choice_measurable measurable_prodMk_left]
  change Measure.map Prod.fst (μ.prod μ) = μ
  simp

theorem complex_independent_pair_choice_false_map (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    Measure.map complexIndependentPairChoice ((Measure.dirac false).prod (μ.prod μ)) = μ := by
  rw [Measure.dirac_prod, Measure.map_map complex_independent_pair_choice_measurable measurable_prodMk_left]
  change Measure.map Prod.snd (μ.prod μ) = μ
  simp

theorem complex_independent_pair_choice_measurePreserving (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    MeasurePreserving complexIndependentPairChoice
      ((bernoulliMeasure true false fairChoiceParameter).prod (μ.prod μ)) μ := by
  refine ⟨complex_independent_pair_choice_measurable, ?_⟩
  rw [bernoulliMeasure, Measure.add_prod]
  simp only [Measure.prod_smul_left]
  rw [Measure.map_add _ _ complex_independent_pair_choice_measurable,
    Measure.map_smul _ complex_independent_pair_choice_measurable.aemeasurable,
    Measure.map_smul _ complex_independent_pair_choice_measurable.aemeasurable,
    complex_independent_pair_choice_true_map, complex_independent_pair_choice_false_map, ← add_smul]
  have hSum : unitInterval.toNNReal fairChoiceParameter +
      unitInterval.toNNReal (unitInterval.symm fairChoiceParameter) = 1 := by
    ext
    norm_num [fairChoiceParameter, unitInterval.coe_toNNReal]
  rw [hSum, one_smul]

def complexPairSample (q : (ℂ × ℂ) × Bool) : ℂ := if q.2 then q.1.1 else q.1.2

theorem complex_pair_sample_measurePreserving (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    MeasurePreserving complexPairSample
      ((μ.prod μ).prod (bernoulliMeasure true false fairChoiceParameter)) μ :=
  (complex_independent_pair_choice_measurePreserving μ).comp (Measure.measurePreserving_swap (μ := μ.prod μ))

def complexPairVectorSample {ι : Type*} (q : (ι → ℂ × ℂ) × (ι → Bool)) : ι → ℂ :=
  fun i => complexPairSample (q.1 i, q.2 i)

theorem complex_pair_vector_sample_measurePreserving {ι : Type*} [Fintype ι]
    (μ : Measure ℂ) [IsProbabilityMeasure μ] :
    MeasurePreserving (complexPairVectorSample (ι := ι))
      ((Measure.pi (fun _ : ι => μ.prod μ)).prod (EllipticLaw.subsetSamplingMeasure fairChoiceParameter))
      (Measure.pi (fun _ : ι => μ)) := by
  have hSplit := measurePreserving_arrowProdEquivProdArrow (ℂ × ℂ) Bool ι
    (fun _ => μ.prod μ) (fun _ => bernoulliMeasure true false fairChoiceParameter)
  exact (measurePreserving_pi _ _ (fun _ : ι => complex_pair_sample_measurePreserving μ)).comp hSplit.symm

end PeriodicBands
