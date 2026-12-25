module

public import NHBandPoisson.BulkUniqueSwitchFractionObservation
public import NHBandPoisson.PoissonUniqueSwitchVariationRate
public import NHBandPoisson.TwoComponentMeasureVariation

/-! The full short-window marked process is approximated by an empty
window or a single mark sampled from the stationary fraction-and-mark law. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

open FiniteBorelObservation

set_option synthInstance.maxSize 1024

def poissonFractionMarkWindowObservation (r : ℝ) (p : State) : FiniteBorelObservation SegmentSwitchMark :=
  ⟨finiteOrZeroMeasure (poissonFractionMarkWindow r p)⟩

theorem measurable_poissonFractionMarkWindowObservation (r : ℝ) :
    Measurable (poissonFractionMarkWindowObservation r) := by
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  exact measurable_subtype_coe.comp
    (measurable_finiteOrZeroMeasure.comp (measurable_poissonFractionMarkWindow r))

def emptyFractionMarkObservation : FiniteBorelObservation SegmentSwitchMark := ⟨0⟩

def shortFractionMarkBernoulliLaw (r : ℝ) : Measure (FiniteBorelObservation SegmentSwitchMark) :=
  ENNReal.ofReal (r*(4/Real.pi)) •
    (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark).map singleAtom +
  ENNReal.ofReal (1-r*(4/Real.pi)) • Measure.dirac emptyFractionMarkObservation

theorem shortFractionMarkBernoulliLaw_isProbability {r : ℝ} (hr : 0 ≤ r) (hRate : r*(4/Real.pi) ≤ 1) :
    IsProbabilityMeasure (shortFractionMarkBernoulliLaw r) := by
  constructor
  rw [shortFractionMarkBernoulliLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.map_apply continuous_singleAtom.measurable MeasurableSet.univ,preimage_univ,
    measure_univ,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr hRate),add_sub_cancel,ENNReal.ofReal_one]

theorem restrict_unique_map_poissonFractionMarkWindowObservation (r : ℝ) :
    (law.restrict (poissonUniqueSwitchEvent r)).map (poissonFractionMarkWindowObservation r) =
      ((law.restrict (poissonUniqueSwitchEvent r)).bind (poissonFractionMarkWindow r)).map
        (singleAtom (X := SegmentSwitchMark)) := by
  let D := poissonUniqueSwitchEvent r
  let Y := poissonFractionMarkWindowObservation r
  let K := poissonFractionMarkWindow r
  let M := poissonUniqueSwitchFractionMark r
  let J := singleAtom (X := SegmentSwitchMark)
  have hD : MeasurableSet D := measurableSet_poissonUniqueSwitchEvent r
  have hK : ∀ᵐ p ∂law.restrict D, K p = Measure.dirac (M p) :=
    (ae_restrict_iff' hD).mpr (ae_poissonFractionMarkWindow_eq_dirac_on_uniqueSwitchEvent r)
  have hY : ∀ᵐ p ∂law.restrict D, Y p = (J ∘ M) p := by
    filter_upwards [hK] with p hp
    apply isEmbedding_finiteMeasure.injective
    apply FiniteMeasure.toMeasure_injective
    change (finiteOrZeroMeasure (K p) : Measure SegmentSwitchMark) = Measure.dirac (M p)
    rw [hp,finiteOrZeroMeasure_coe]
  change (law.restrict D).map Y = ((law.restrict D).bind K).map J
  rw [Measure.map_congr hY,Measure.bind_congr_right hK,
    Measure.bind_dirac_eq_map _ (measurable_poissonUniqueSwitchFractionMark r),
    Measure.map_map continuous_singleAtom.measurable (measurable_poissonUniqueSwitchFractionMark r)]

theorem ofReal_one_sub_mean_smul_dirac_le_window_complement {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal (1-r*(4/Real.pi)) • Measure.dirac emptyFractionMarkObservation ≤
      (law.restrict (poissonUniqueSwitchEvent r)ᶜ).map (poissonFractionMarkWindowObservation r) := by
  let O : Set State := {p | poissonFractionMarkWindow r p univ = 0}
  let Y := poissonFractionMarkWindowObservation r
  have hO : MeasurableSet O :=
    (measurableSet_singleton (0:ℝ≥0∞)).preimage
      ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_poissonFractionMarkWindow r))
  have hOY : ∀ᵐ p ∂law.restrict O, Y p = emptyFractionMarkObservation := by
    filter_upwards [ae_restrict_mem hO] with p hp
    have h : poissonFractionMarkWindow r p = 0 := Measure.measure_univ_eq_zero.mp hp
    apply isEmbedding_finiteMeasure.injective
    apply FiniteMeasure.toMeasure_injective
    change (finiteOrZeroMeasure (poissonFractionMarkWindow r p) : Measure SegmentSwitchMark) = 0
    rw [h,finiteOrZeroMeasure_coe]
  have hInd : ∀ᵐ p ∂law, Oᶜ.indicator (fun _ ↦ (1:ℝ≥0∞)) p ≤ poissonFractionMarkWindow r p univ := by
    filter_upwards [ae_poissonFractionMarkWindow_mass_eq r,ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger hr]
      with p hM hN
    have hN' : poissonLineSwitchCount (Ioo 0 r) p = (segmentNearestSwitchInteger 0 (r:ℂ) p:ℝ≥0∞) := by
      simpa only [Complex.ofReal_zero] using hN
    by_cases hp : p ∈ O
    · rw [Set.indicator_of_notMem (show p ∉ Oᶜ from fun hn ↦ hn hp)]
      exact zero_le
    · rw [Set.indicator_of_mem (mem_compl hp),hM,hN']
      have hNz : segmentNearestSwitchInteger 0 (r:ℂ) p ≠ 0 := by
        intro h
        apply hp
        change poissonFractionMarkWindow r p univ = 0
        rw [hM,hN',h,Nat.cast_zero]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hNz
  have hLin := lintegral_mono_ae hInd
  have hMean := congrArg (fun μ : Measure SegmentSwitchMark ↦ μ univ) (law_bind_poissonFractionMarkWindow hr)
  rw [Measure.bind_apply MeasurableSet.univ (measurable_poissonFractionMarkWindow r).aemeasurable,
    Measure.smul_apply,smul_eq_mul,measure_univ,mul_one] at hMean
  change (∫⁻ p, Oᶜ.indicator (1 : State → ℝ≥0∞) p ∂law) ≤ _ at hLin
  rw [lintegral_indicator_one hO.compl,hMean] at hLin
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLin
  rw [ENNReal.toReal_ofReal (by positivity),← measureReal_def,measureReal_compl hO,probReal_univ] at hReal
  have hLo : ENNReal.ofReal (1-r*(4/Real.pi)) ≤ law O := by
    rw [← ofReal_measureReal (measure_ne_top law O)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hEq : (law.restrict O).map Y = law O • Measure.dirac emptyFractionMarkObservation := by
    rw [Measure.map_congr hOY,Measure.map_const,Measure.restrict_apply_univ]
  have hSub : O ⊆ (poissonUniqueSwitchEvent r)ᶜ := by
    intro p hp hz
    have h₀ : poissonFractionMarkWindow r p univ = 0 := hp
    have h₁ : poissonFractionMarkWindow r p univ = 1 := hz
    rw [h₀] at h₁
    exact zero_ne_one h₁
  calc
    _ ≤ law O • Measure.dirac emptyFractionMarkObservation := by
      intro B
      simp only [Measure.smul_apply,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hLo zero_le
    _ = (law.restrict O).map Y := hEq.symm
    _ ≤ _ := Measure.map_mono (Measure.restrict_mono hSub le_rfl) (measurable_poissonFractionMarkWindowObservation r)

set_option maxHeartbeats 13500000 in
theorem abs_real_poissonFractionMarkWindowLaw_sub_bernoulli_le {r : ℝ}
    (hr : 0 < r) (hRate : r*(4/Real.pi) ≤ 1)
    {B : Set (FiniteBorelObservation SegmentSwitchMark)} (hB : MeasurableSet B) :
    |(law.map (poissonFractionMarkWindowObservation r)).real B -
        (shortFractionMarkBernoulliLaw r).real B| ≤ r*(4/Real.pi)-law.real (poissonUniqueSwitchEvent r) := by
  let D := poissonUniqueSwitchEvent r
  let Y := poissonFractionMarkWindowObservation r
  let J := singleAtom (X := SegmentSwitchMark)
  let A := (law.restrict D).map Y
  let R := (law.restrict Dᶜ).map Y
  let M := (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark).map J
  let t := ENNReal.ofReal (r*(4/Real.pi))
  let A' := t • M
  let R' := ENNReal.ofReal (1-r*(4/Real.pi)) • Measure.dirac emptyFractionMarkObservation
  have hD := measurableSet_poissonUniqueSwitchEvent r
  have hY := measurable_poissonFractionMarkWindowObservation r
  have hM : Measurable J := continuous_singleAtom.measurable
  have hA : A ≤ A' := by
    change (law.restrict D).map Y ≤ t • M
    rw [restrict_unique_map_poissonFractionMarkWindowObservation r,← Measure.map_smul t hM.aemeasurable,
      ← law_bind_poissonFractionMarkWindow hr]
    exact Measure.map_mono (bind_restrict_le_bind law D (measurable_poissonFractionMarkWindow r)) hM
  have hR : R' ≤ R := ofReal_one_sub_mean_smul_dirac_le_window_complement hr
  have hS : A+R = law.map Y := by
    change (law.restrict D).map Y + (law.restrict Dᶜ).map Y = law.map Y
    rw [← Measure.map_add _ _ hY,Measure.restrict_add_restrict_compl hD]
  have hS' : A'+R' = shortFractionMarkBernoulliLaw r := rfl
  have : IsFiniteMeasure A := by unfold A; infer_instance
  have : IsFiniteMeasure R := by unfold R; infer_instance
  have : IsFiniteMeasure A' := by
    refine ⟨?_⟩
    change (t • M) univ < ∞
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top M _)
  have : IsFiniteMeasure R' := by
    refine ⟨?_⟩
    change (ENNReal.ofReal (1-r*(4/Real.pi)) • Measure.dirac emptyFractionMarkObservation) univ < ∞
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have : IsProbabilityMeasure (law.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (shortFractionMarkBernoulliLaw r) := shortFractionMarkBernoulliLaw_isProbability hr.le hRate
  have hEq : (A+R).real univ = (A'+R').real univ := by rw [hS,hS',probReal_univ,probReal_univ]
  have hOne : A.real univ = law.real D := by
    change ((law.restrict D).map Y).real univ = law.real D
    rw [measureReal_def,Measure.map_apply hY MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    rfl
  have hOne' : A'.real univ = r*(4/Real.pi) := by
    change (t • (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark).map J).real univ = _
    rw [measureReal_def,Measure.smul_apply,Measure.map_apply hM MeasurableSet.univ,preimage_univ,measure_univ,
      smul_eq_mul,mul_one]
    exact ENNReal.toReal_ofReal (by positivity)
  have hBound := abs_real_add_sub_add_le_of_opposite_measure_le hA hR hEq hB
  rw [hS,hS',hOne,hOne'] at hBound
  exact hBound

theorem exists_measurableSet_attains_shortFractionMarkBernoulli_error {r : ℝ} (hr : 0 < r) :
    ∃ B : Set (FiniteBorelObservation SegmentSwitchMark), MeasurableSet B ∧
      (shortFractionMarkBernoulliLaw r).real B - (law.map (poissonFractionMarkWindowObservation r)).real B =
        r*(4/Real.pi)-law.real (poissonUniqueSwitchEvent r) := by
  let B : Set (FiniteBorelObservation SegmentSwitchMark) :=
    {M | (M.finiteMeasure : Measure SegmentSwitchMark) univ = 1}
  have hB : MeasurableSet B := (measurableSet_singleton (1:ℝ≥0∞)).preimage
    ((Measure.measurable_coe MeasurableSet.univ).comp
      (LocallyFiniteBorelObservation.measurable_measure.comp continuous_finite.measurable))
  refine ⟨B,hB,?_⟩
  have hActual : (law.map (poissonFractionMarkWindowObservation r)).real B =
      law.real (poissonUniqueSwitchEvent r) := by
    rw [map_measureReal_apply (measurable_poissonFractionMarkWindowObservation r) hB]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [ae_poissonFractionMarkWindow_mass_eq r,ae_poissonLineSwitchCount_eq_segmentNearestSwitchInteger hr]
      with p hM hN
    have : IsFiniteMeasure (poissonFractionMarkWindow r p) := ⟨by rw [hM,hN]; exact ENNReal.natCast_lt_top _⟩
    apply propext
    change ((finiteOrZeroMeasure (poissonFractionMarkWindow r p) : FiniteMeasure SegmentSwitchMark) :
      Measure SegmentSwitchMark) univ = 1 ↔ poissonFractionMarkWindow r p univ = 1
    rw [finiteOrZeroMeasure_coe]
  have hEmpty : emptyFractionMarkObservation ∉ B := by simp [B,emptyFractionMarkObservation]
  have hSingle : (singleAtom : SegmentSwitchMark → FiniteBorelObservation SegmentSwitchMark) ⁻¹' B = univ := by
    ext m
    change Measure.dirac m univ = 1 ↔ _
    simp
  rw [hActual,shortFractionMarkBernoulliLaw,measureReal_def,Measure.add_apply,Measure.smul_apply,
    Measure.smul_apply,Measure.map_apply continuous_singleAtom.measurable hB,hSingle,measure_univ,
    Measure.dirac_apply' _ hB,indicator_of_notMem hEmpty,smul_eq_mul,smul_eq_mul,mul_zero,mul_one,
    add_zero,ENNReal.toReal_ofReal (by positivity)]

theorem abs_real_poissonFractionMarkWindowLaw_sub_bernoulli_le_quadratic {r : ℝ}
    (hr : 0 < r) (hR : 4*Real.pi*r ≤ 1/2)
    {B : Set (FiniteBorelObservation SegmentSwitchMark)} (hB : MeasurableSet B) :
    |(law.map (poissonFractionMarkWindowObservation r)).real B -
      (shortFractionMarkBernoulliLaw r).real B| ≤ 4*Real.exp 2*(4*Real.pi*r)^2 := by
  have h : 4/Real.pi ≤ 4*Real.pi := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hRate : r*(4/Real.pi) ≤ 1 := by
    have hr' := mul_le_mul_of_nonneg_left h hr.le
    linarith
  exact (abs_real_poissonFractionMarkWindowLaw_sub_bernoulli_le hr hRate hB).trans
    (shortSwitchCount_mean_sub_oneEvent_le hr hR)

end NHBandPoisson.PlanarPoissonSample
