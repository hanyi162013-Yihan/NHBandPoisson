module

public import NHBandPoisson.PoissonShortMarkedWindowBernoulli
public import NHBandPoisson.PoissonCenteredSwitchSeparation

/-! Gaussian separation and the local quadratic approximation give a
product of independent zero-or-one marked windows. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ENNReal Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def packLocalFractionMarkWindow (a r : ℝ) (M : Measure SegmentSwitchMark) :
    FiniteBorelObservation SegmentSwitchMark :=
  ⟨finiteOrZeroMeasure (M.map (unitTimeSwitchMark r ∘ translateCenteredSwitchMark a))⟩

theorem measurable_packLocalFractionMarkWindow (a r : ℝ) :
    Measurable (packLocalFractionMarkWindow a r) := by
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  exact measurable_subtype_coe.comp (measurable_finiteOrZeroMeasure.comp
    (Measure.measurable_map _ ((continuous_unitTimeSwitchMark r).comp
      (continuous_translateCenteredSwitchMark a)).measurable))

def poissonFractionMarkWindowAt (a r : ℝ) (p : State) : FiniteBorelObservation SegmentSwitchMark :=
  packLocalFractionMarkWindow a r (poissonLocalCenteredSwitchMeasure a r p)

theorem measurable_poissonFractionMarkWindowAt (a r : ℝ) :
    Measurable (poissonFractionMarkWindowAt a r) :=
  (measurable_packLocalFractionMarkWindow a r).comp (measurable_poissonLocalCenteredSwitchMeasure a r)

theorem map_law_poissonFractionMarkWindowAt (a r : ℝ) :
    law.map (poissonFractionMarkWindowAt a r) = law.map (poissonFractionMarkWindowObservation r) := by
  let S := (Prod.fst : SegmentSwitchMark → ℝ) ⁻¹' Ioo 0 r
  let F (M : Measure SegmentSwitchMark) :=
    (⟨finiteOrZeroMeasure ((M.restrict S).map (unitTimeSwitchMark r))⟩ :
      FiniteBorelObservation SegmentSwitchMark)
  let G (M : Measure SegmentSwitchMark) := M.map (translateCenteredSwitchMark a)
  have hS : MeasurableSet S := measurable_fst measurableSet_Ioo
  have hT := (continuous_translateCenteredSwitchMark a).measurable
  have hU := (continuous_unitTimeSwitchMark r).measurable
  have hG : Measurable G := Measure.measurable_map _ hT
  have hF : Measurable F := by
    apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
    exact measurable_subtype_coe.comp (measurable_finiteOrZeroMeasure.comp
      ((Measure.measurable_map _ hU).comp (measurable_restrict_measure hS)))
  have hPre : (translateCenteredSwitchMark a) ⁻¹' S = Prod.fst ⁻¹' Ioo a (a+r) := by
    ext p
    change (0 < p.1-a ∧ p.1-a < r) ↔ (a < p.1 ∧ p.1 < a+r)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hEq : poissonFractionMarkWindowAt a r = (F ∘ G) ∘ poissonCenteredLineSwitchMeasure := by
    funext p
    change (⟨finiteOrZeroMeasure (((poissonCenteredLineSwitchMeasure p).restrict (Prod.fst ⁻¹' Ioo a (a+r))).map
        (unitTimeSwitchMark r ∘ translateCenteredSwitchMark a))⟩ : FiniteBorelObservation SegmentSwitchMark) =
      ⟨finiteOrZeroMeasure (((G (poissonCenteredLineSwitchMeasure p)).restrict S).map (unitTimeSwitchMark r))⟩
    rw [show G (poissonCenteredLineSwitchMeasure p) = (poissonCenteredLineSwitchMeasure p).map (translateCenteredSwitchMark a) from rfl,
      Measure.restrict_map hT hS,hPre,Measure.map_map hU hT]
  rw [hEq,← Measure.map_map (hF.comp hG) measurable_poissonCenteredLineSwitchMeasure,
    ← Measure.map_map hF hG,map_law_translatePoissonCenteredLineSwitchMeasure,
    Measure.map_map hF measurable_poissonCenteredLineSwitchMeasure]
  congr 1
  funext p
  simp only [Function.comp_apply,F,poissonFractionMarkWindowObservation,poissonFractionMarkWindow,
    poissonLocalCenteredSwitchMeasure,zero_add]
  rfl

set_option maxHeartbeats 15500000 in
theorem abs_poissonFractionMarkWindowFamilyLaw_sub_pi_bernoulli_le {I : Type*} [Fintype I]
    (a r : I → ℝ) {R d : ℝ} (hR : 0 ≤ R) (hd : 8*R ≤ d)
    (hr : ∀ i, 0 < r i ∧ r i ≤ R) (hShort : ∀ i, 4*Real.pi*r i ≤ 1/2)
    (hSep : ∀ i j, i ≠ j → d ≤ dist (a i) (a j))
    {B : Set (I → FiniteBorelObservation SegmentSwitchMark)} (hB : MeasurableSet B) :
    |(law.map (fun p i ↦ poissonFractionMarkWindowAt (a i) (r i) p)).real B -
      (Measure.pi (fun i ↦ shortFractionMarkBernoulliLaw (r i))).real B| ≤
        2*(Fintype.card I:ℝ)*Real.exp (-(Real.pi*d^2/16)) + ∑ i, 4*Real.exp 2*(4*Real.pi*r i)^2 := by
  let X (p : State) (i : I) := poissonLocalCenteredSwitchMeasure (a i) (r i) p
  let F (M : I → Measure SegmentSwitchMark) (i : I) := packLocalFractionMarkWindow (a i) (r i) (M i)
  let A (i : I) := law.map (poissonFractionMarkWindowAt (a i) (r i))
  let C (i : I) := shortFractionMarkBernoulliLaw (r i)
  have hX : Measurable X := measurable_pi_iff.mpr fun i ↦ measurable_poissonLocalCenteredSwitchMeasure _ _
  have hF : Measurable F := measurable_pi_iff.mpr fun i ↦
    (measurable_packLocalFractionMarkWindow _ _).comp (measurable_pi_apply i)
  have hJ := abs_poissonLocalCenteredSwitchLaw_sub_pi_marginals_le_of_sep a r hR hd
    (fun i ↦ ⟨(hr i).1.le,(hr i).2⟩) hSep (hF hB)
  rw [← map_measureReal_apply hF hB,← map_measureReal_apply hF hB,Measure.map_map hF hX] at hJ
  have hP (i : I) : IsProbabilityMeasure (law.map (X · i)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_poissonLocalCenteredSwitchMeasure _ _).aemeasurable).mpr inferInstance
  have hPi : (Measure.pi (fun i ↦ law.map (X · i))).map F = Measure.pi A := by
    have := hP
    rw [Measure.pi_map_pi (fun i ↦ (measurable_packLocalFractionMarkWindow (a i) (r i)).aemeasurable)]
    congr 1
    funext i
    rw [Measure.map_map (measurable_packLocalFractionMarkWindow _ _) (measurable_poissonLocalCenteredSwitchMeasure _ _)]
    rfl
  change |(law.map (F ∘ X)).real (B : Set (I → FiniteBorelObservation SegmentSwitchMark)) -
    ((Measure.pi (fun i ↦ law.map (X · i))).map F).real B| ≤ _ at hJ
  rw [hPi] at hJ
  have hRate (i : I) : r i*(4/Real.pi) ≤ 1 := by
    have h : 4/Real.pi ≤ 4*Real.pi := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three]
    have h' := mul_le_mul_of_nonneg_left h (hr i).1.le
    linarith [hShort i]
  have (i : I) : IsProbabilityMeasure (A i) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_poissonFractionMarkWindowAt _ _).aemeasurable).mpr inferInstance
  have (i : I) : IsProbabilityMeasure (C i) :=
    shortFractionMarkBernoulliLaw_isProbability (hr i).1.le (hRate i)
  have hProd := abs_pi_measureReal_sub_le_sum A C (fun i ↦ 4*Real.exp 2*(4*Real.pi*r i)^2)
    (fun i S hS ↦ by
      change |(law.map (poissonFractionMarkWindowAt (a i) (r i))).real S -
        (shortFractionMarkBernoulliLaw (r i)).real S| ≤ _
      rw [map_law_poissonFractionMarkWindowAt]
      exact abs_real_poissonFractionMarkWindowLaw_sub_bernoulli_le_quadratic (hr i).1 (hShort i) hS) hB
  exact (abs_sub_le _ ((Measure.pi A).real B) _).trans (add_le_add hJ hProd)

end NHBandPoisson.PlanarPoissonSample
