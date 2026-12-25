module

public import PeriodicBands.ComplexEntryNearZeroMoment
public import PeriodicBands.ComplexEntryMatchingGaussian

/-! # Conjugate complex laws preserve the exact entry and near-zero hypotheses -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def conjugateComplexEntryLaw (L : CenteredUnitLaw) : CenteredUnitLaw where
  law := Measure.map (starRingEnd ℂ) L.law
  probability := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  memLp := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).mpr
    exact L.memLp.star
  centered := by
    change (∫ z, id z ∂Measure.map (starRingEnd ℂ) L.law) = 0
    rw [integral_map (by fun_prop) aestronglyMeasurable_id]
    change (∫ z, conj z ∂L.law) = 0
    rw [integral_conj, L.centered]
    simp
  variance := by
    rw [integral_map (by fun_prop) (by fun_prop)]
    simpa only [Complex.norm_conj] using L.variance

theorem conjugate_complex_entry_measurePreserving (L : CenteredUnitLaw) :
    MeasurePreserving (starRingEnd ℂ) L.law (conjugateComplexEntryLaw L).law := ⟨by fun_prop, rfl⟩

theorem conjugate_complex_entry_second_moment (L : CenteredUnitLaw) :
    complexEntrySecondMoment (conjugateComplexEntryLaw L) = conj (complexEntrySecondMoment L) := by
  unfold complexEntrySecondMoment
  change (∫ z, z ^ 2 ∂Measure.map (starRingEnd ℂ) L.law) = _
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [← map_pow]
  exact integral_conj

theorem conjugate_complex_entry_near_zero_moment (L : CenteredUnitLaw) (α : ℝ) :
    HasFiniteComplexNearZeroMoment (conjugateComplexEntryLaw L).law α ↔ HasFiniteComplexNearZeroMoment L.law α := by
  change (∫⁻ z, complexNearZeroLoss z ^ α ∂Measure.map (starRingEnd ℂ) L.law) < ⊤ ↔ _
  rw [lintegral_map (complex_near_zero_loss_measurable.pow_const α) (by fun_prop)]
  simp only [complexNearZeroLoss, Complex.norm_conj]
  rfl

def withGaussianConjugateComplexFamily {F : Type*} (laws : F → CenteredUnitLaw) :
    (F ⊕ F) × Bool → CenteredUnitLaw := fun t =>
  let L := Sum.elim laws (fun f => matchingComplexGaussianLaw (laws f)) t.1
  if t.2 then conjugateComplexEntryLaw L else L

end PeriodicBands
