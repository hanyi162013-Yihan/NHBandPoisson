module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A probability measure supported on a finite set of locations and
a quantitative criterion for its concentration at one location. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace NHBandPoisson

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

def finiteLocationProfile (x : I → X) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) : ProbabilityMeasure X :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i), by
    constructor
    rw [Measure.finsetSum_apply _ _ univ]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), hSum, ENNReal.ofReal_one]⟩

theorem finiteLocationProfile_apply (x : I → X) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) (B : Set X) :
    (finiteLocationProfile x w hw hSum).toMeasure B =
      ∑ i, ENNReal.ofReal (w i) * (Measure.dirac (x i)) B := by
  change (∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i)) B = _
  rw [Measure.finsetSum_apply _ _ B]
  rfl

def locationDirac (x : X) : ProbabilityMeasure X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

theorem measurable_locationDirac : Measurable (locationDirac : X → ProbabilityMeasure X) := by
  unfold locationDirac
  exact Measure.measurable_dirac.subtype_mk

theorem measurable_finiteLocationProfile {A : Type*} [MeasurableSpace A] (x : I → X)
    (w : A → I → ℝ) (hw : ∀ a i, 0 ≤ w a i) (hSum : ∀ a, ∑ i, w a i = 1)
    (hW : ∀ i, Measurable (fun a ↦ w a i)) :
    Measurable (fun a ↦ finiteLocationProfile x (w a) (hw a) (hSum a)) := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B _hB
  change Measurable (fun a ↦ (finiteLocationProfile x (w a) (hw a) (hSum a)).toMeasure B)
  simp only [finiteLocationProfile_apply _ _ _ _ B]
  exact Finset.measurable_fun_sum _ fun i _ ↦ (hW i).ennreal_ofReal.mul_const _

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

theorem levyProkhorovDist_locationDirac_le (x y : X) :
    levyProkhorovDist (Measure.dirac x) (Measure.dirac y) ≤ dist x y := by
  apply levyProkhorovDist_le_of_forall_le _ _ dist_nonneg
  intro ε B hε hB
  by_cases hx : x ∈ B
  · have hy : y ∈ thickening ε B :=
      mem_thickening_iff.mpr ⟨x, hx, (dist_comm y x).trans_lt hε⟩
    rw [Measure.dirac_apply_of_mem hx, Measure.dirac_apply_of_mem hy]
    exact le_self_add
  · rw [Measure.dirac_apply' _ hB, indicator_of_notMem hx]
    exact zero_le

theorem levyProkhorovDist_finiteLocationProfile_le (x : I → X) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hSum : ∑ i, w i = 1) (y : X) {d : ℝ} (hd : 0 ≤ d)
    (hMoment : ∑ i, dist (x i) y * w i ≤ d ^ 2) :
    levyProkhorovDist (finiteLocationProfile x w hw hSum).toMeasure (Measure.dirac y) ≤ d := by
  classical
  apply levyProkhorovDist_le_of_forall_le _ _ hd
  intro ε B hε hB
  by_cases hy : y ∈ thickening ε B
  · rw [Measure.dirac_apply_of_mem hy]
    exact prob_le_one.trans le_self_add
  · have hε₀ := hd.trans_lt hε
    have hSumB : ∑ i, (if x i ∈ B then w i else 0) ≤ ε := by
      have hTerm (i : I) : ε * (if x i ∈ B then w i else 0) ≤ dist (x i) y * w i := by
        by_cases hi : x i ∈ B
        · rw [ite_eq_left hi]
          apply mul_le_mul_of_nonneg_right _ (hw i)
          exact le_of_not_gt fun h ↦ hy (mem_thickening_iff.mpr ⟨x i, hi, (dist_comm y (x i)).trans_lt h⟩)
        · rw [ite_eq_right hi, mul_zero]
          exact mul_nonneg dist_nonneg (hw i)
      apply (le_of_mul_le_mul_left ?_ hε₀)
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i, dist (x i) y * w i := Finset.sum_le_sum fun i _ ↦ hTerm i
        _ ≤ d ^ 2 := hMoment
        _ ≤ ε * ε := by nlinarith only [hd, hε, hε₀]
    rw [Measure.dirac_apply' _ isOpen_thickening.measurableSet, indicator_of_notMem hy, zero_add,
      finiteLocationProfile_apply x w hw hSum B]
    have hOf : ENNReal.ofReal (∑ i, if x i ∈ B then w i else 0) ≤ ENNReal.ofReal ε :=
      ENNReal.ofReal_le_ofReal hSumB
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by split <;> first | exact hw i | exact le_rfl)] at hOf
    convert hOf using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : x i ∈ B
    · simp [hi, Measure.dirac_apply_of_mem]
    · simp [hi, Measure.dirac_apply' _ hB]

end NHBandPoisson
