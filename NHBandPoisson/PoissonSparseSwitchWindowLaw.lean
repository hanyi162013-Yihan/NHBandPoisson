module

public import NHBandPoisson.PoissonSeparatedShortMarkWindows
public import NHBandPoisson.BernoulliIIDObservationVariation

/-! Collecting all rescaled marks from a finite family of well-separated
short windows gives a Poisson number of independent limiting marks
with a quantitative bound in total variation. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

open FiniteBorelObservation

set_option synthInstance.maxSize 1024

def poissonSparseSwitchObservation {I : Type*} [Fintype I] (a r : I → ℝ) (p : State) :
    FiniteBorelObservation SegmentSwitchMark :=
  finiteSum (fun i ↦ poissonFractionMarkWindowAt (a i) (r i) p)

theorem measurable_poissonSparseSwitchObservation {I : Type*} [Fintype I] (a r : I → ℝ) :
    Measurable (poissonSparseSwitchObservation a r) :=
  continuous_finiteSum.measurable.comp (measurable_pi_iff.mpr fun i ↦ measurable_poissonFractionMarkWindowAt _ _)

def aggregateSwitchMarkProbability (q : ℝ≥0) : ProbabilityMeasure (FiniteBorelObservation SegmentSwitchMark) :=
  poissonIIDObservationProbability q (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark)

set_option maxHeartbeats 17000000 in
theorem abs_poissonSparseSwitchLaw_sub_aggregate_le {I : Type*} [Fintype I]
    (a r : I → ℝ) {R d : ℝ} (hR : 0 ≤ R) (hd : 8*R ≤ d)
    (hr : ∀ i, 0 < r i ∧ r i ≤ R) (hShort : ∀ i, 4*Real.pi*r i ≤ 1/2)
    (hSep : ∀ i j, i ≠ j → d ≤ dist (a i) (a j))
    {B : Set (FiniteBorelObservation SegmentSwitchMark)} (hB : MeasurableSet B) :
    |(law.map (poissonSparseSwitchObservation a r)).real B -
      (aggregateSwitchMarkProbability (∑ i, (r i*(4/Real.pi)).toNNReal) :
        Measure (FiniteBorelObservation SegmentSwitchMark)).real B| ≤
        2*(Fintype.card I:ℝ)*Real.exp (-(Real.pi*d^2/16)) +
          (64*Real.exp 2*Real.pi^2+(4/Real.pi)^2)*∑ i,(r i)^2 := by
  let X (p : State) (i : I) := poissonFractionMarkWindowAt (a i) (r i) p
  let G := finiteSum (I := I) (X := SegmentSwitchMark)
  let U := (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark)
  let A (i : I) := shortFractionMarkBernoulliLaw (r i)
  let Q (i : I) := (aggregateSwitchMarkProbability (r i*(4/Real.pi)).toNNReal :
    Measure (FiniteBorelObservation SegmentSwitchMark))
  have hX : Measurable X := measurable_pi_iff.mpr fun i ↦ measurable_poissonFractionMarkWindowAt _ _
  have hG : Measurable G := continuous_finiteSum.measurable
  have hRate (i : I) : r i*(4/Real.pi) ≤ 1 := by
    have h : 4/Real.pi ≤ 4*Real.pi := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    have h' := mul_le_mul_of_nonneg_left h (hr i).1.le
    linarith [hShort i]
  let b (i : I) : Icc (0:ℝ) 1 := ⟨r i*(4/Real.pi),by have := (hr i).1; positivity,hRate i⟩
  have hBq (i : I) : A i = bernoulliIIDObservationMeasure (b i) U := by
    rw [bernoulliIIDObservationMeasure_eq]
    rfl
  have (i : I) : IsProbabilityMeasure (A i) := shortFractionMarkBernoulliLaw_isProbability (hr i).1.le (hRate i)
  have (i : I) : IsProbabilityMeasure (Q i) := by unfold Q; infer_instance
  have hRare := abs_poissonFractionMarkWindowFamilyLaw_sub_pi_bernoulli_le a r hR hd hr hShort hSep (hG hB)
  change |(law.map X).real (G ⁻¹' B)-(Measure.pi A).real (G ⁻¹' B)| ≤ _ at hRare
  rw [← map_measureReal_apply hG hB,← map_measureReal_apply hG hB,Measure.map_map hG hX] at hRare
  have hPoi := abs_pi_measureReal_sub_le_sum A Q (fun i ↦ (r i*(4/Real.pi))^2)
    (fun i S hS ↦ by
      rw [hBq i]
      have hPos : 0 ≤ r i*(4/Real.pi) := by have := (hr i).1; positivity
      have hb : unitInterval.toNNReal (b i) = (r i*(4/Real.pi)).toNNReal := by
        apply NNReal.eq
        rw [unitInterval.coe_toNNReal,Real.coe_toNNReal _ hPos]
      have hLocal := abs_bernoulliIIDObservationMeasure_sub_poisson_le (b i) U hS
      rw [hb] at hLocal
      exact hLocal) (hG hB)
  rw [← map_measureReal_apply hG hB,← map_measureReal_apply hG hB] at hPoi
  have hSuper : (Measure.pi Q).map G =
      (aggregateSwitchMarkProbability (∑ i,(r i*(4/Real.pi)).toNNReal) :
        Measure (FiniteBorelObservation SegmentSwitchMark)) :=
    map_pi_poissonIIDObservationProbability_finiteSum _ U
  rw [hSuper] at hPoi
  have h := (abs_sub_le _ (((Measure.pi A).map G).real B) _).trans (add_le_add hRare hPoi)
  refine h.trans_eq ?_
  rw [add_assoc,← Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

end NHBandPoisson.PlanarPoissonSample
