module

public import PeriodicBands.FiniteFamilySelectors
public import Mathlib.Probability.Moments.Variance

/-! # Bounded nondegenerate components of the original entry law

The selected fair mixture is uniformly bounded on its two fixed intervals.
Its variance is strictly positive: zero variance would make both disjoint
conditional components concentrate at the same mean.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def OriginalSelectorBox.selectedLaw {L : RealEntryLaw} (box : OriginalSelectorBox L) : Measure ℝ :=
  fairComponentMixture L.law[|Icc box.ap box.bp] L.law[|Icc box.an box.bn]

instance OriginalSelectorBox.selectedLaw_probability {L : RealEntryLaw} (box : OriginalSelectorBox L) :
    IsProbabilityMeasure box.selectedLaw := by
  letI := box.positive_probability
  letI := box.negative_probability
  exact fairComponentMixture_probability _ _

def OriginalSelectorBox.magnitudeBound {L : RealEntryLaw} (box : OriginalSelectorBox L) : ℝ :=
  1 + |box.bp| + |box.an|

theorem OriginalSelectorBox.magnitudeBound_pos {L : RealEntryLaw} (box : OriginalSelectorBox L) :
    0 < box.magnitudeBound := by dsimp only [magnitudeBound]; positivity

theorem OriginalSelectorBox.selectedLaw_bounded {L : RealEntryLaw} (box : OriginalSelectorBox L) :
    ∀ᵐ x ∂box.selectedLaw, |x| ≤ box.magnitudeBound := by
  have hPos : ∀ᵐ x ∂L.law[|Icc box.ap box.bp], x ∈ Icc box.ap box.bp := by
    rw [ae_iff]
    exact conditional_component_supported L.law measurableSet_Icc
  have hNeg : ∀ᵐ x ∂L.law[|Icc box.an box.bn], x ∈ Icc box.an box.bn := by
    rw [ae_iff]
    exact conditional_component_supported L.law measurableSet_Icc
  rw [selectedLaw, fairComponentMixture, ae_add_measure_iff,
    Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ENNReal)⁻¹ ≠ 0),
    Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ENNReal)⁻¹ ≠ 0)]
  constructor
  · filter_upwards [hPos] with x hx
    rw [abs_of_nonneg (by linarith [hx.1, box.positive])]
    dsimp only [magnitudeBound]
    linarith [hx.2, le_abs_self box.bp, abs_nonneg box.an]
  · filter_upwards [hNeg] with x hx
    rw [abs_of_nonpos (by linarith [hx.2, box.negative])]
    dsimp only [magnitudeBound]
    linarith [hx.1, neg_le_abs box.an, abs_nonneg box.bp]

theorem OriginalSelectorBox.selectedLaw_memLp {L : RealEntryLaw} (box : OriginalSelectorBox L) :
    MemLp (fun x : ℝ => x) 2 box.selectedLaw := by
  apply MemLp.of_bound (by fun_prop) box.magnitudeBound
  simpa only [Real.norm_eq_abs] using box.selectedLaw_bounded

theorem OriginalSelectorBox.selectedLaw_variance_pos {L : RealEntryLaw} (box : OriginalSelectorBox L) :
    0 < ProbabilityTheory.variance (fun x : ℝ => x) box.selectedLaw := by
  letI := box.positive_probability
  letI := box.negative_probability
  by_contra h
  have hZero : ProbabilityTheory.variance (fun x : ℝ => x) box.selectedLaw = 0 :=
    le_antisymm (le_of_not_gt h) (ProbabilityTheory.variance_nonneg _ _)
  have hConst := ae_eq_integral_of_variance_eq_zero box.selectedLaw_memLp hZero
  rw [selectedLaw, fairComponentMixture, ae_add_measure_iff,
    Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ENNReal)⁻¹ ≠ 0),
    Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ENNReal)⁻¹ ≠ 0)] at hConst
  have hPos : ∀ᵐ x ∂L.law[|Icc box.ap box.bp], x ∈ Icc box.ap box.bp := by
    rw [ae_iff]
    exact conditional_component_supported L.law measurableSet_Icc
  have hNeg : ∀ᵐ x ∂L.law[|Icc box.an box.bn], x ∈ Icc box.an box.bn := by
    rw [ae_iff]
    exact conditional_component_supported L.law measurableSet_Icc
  obtain ⟨x, hx, hxm⟩ := (hPos.and hConst.1).exists
  obtain ⟨y, hy, hym⟩ := (hNeg.and hConst.2).exists
  change x = _ at hxm
  change y = _ at hym
  linarith [hx.1, hy.2, box.positive, box.negative]

end PeriodicBands
