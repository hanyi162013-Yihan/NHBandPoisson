module

public import EllipticLaw.Section4.EntryLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # Extended near-zero logarithmic losses

The value at zero is infinity. Real.log's totalized value at zero is never
used to turn an atom at zero into a finite logarithmic moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def nearZeroLoss (x : ℝ) : ℝ≥0∞ := if x = 0 then ⊤ else ENNReal.ofReal (-Real.log |x|)

theorem nearZeroLoss_zero : nearZeroLoss 0 = ⊤ := by simp [nearZeroLoss]

theorem nearZeroLoss_eq_top_iff (x : ℝ) : nearZeroLoss x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [nearZeroLoss, hx]

theorem nearZeroLoss_measurable : Measurable nearZeroLoss := by
  unfold nearZeroLoss
  exact Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
    ((Real.measurable_log.comp measurable_abs).neg.ennreal_ofReal)

def HasFiniteNearZeroMoment (μ : Measure ℝ) (α : ℝ) : Prop :=
  (∫⁻ x, nearZeroLoss x ^ α ∂μ) < ⊤

def HasSomeNearZeroMoment (μ : Measure ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ HasFiniteNearZeroMoment μ α

def nearZeroTail (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  μ {x | ENNReal.ofReal t ≤ nearZeroLoss x}

theorem nearZeroTail_antitone (μ : Measure ℝ) : Antitone (nearZeroTail μ) := by
  intro s t hst
  apply measure_mono
  intro x hx
  exact (ENNReal.ofReal_le_ofReal hst).trans hx

theorem atom_zero_infinite_nearZero_moment (μ : Measure ℝ) (hAtom : μ {0} ≠ 0)
    {α : ℝ} (hα : 0 < α) : (∫⁻ x, nearZeroLoss x ^ α ∂μ) = ⊤ := by
  apply lintegral_eq_top_of_measure_eq_top_ne_zero
    ((nearZeroLoss_measurable.pow_const α).aemeasurable)
  apply ne_of_gt
  apply lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hAtom)
  apply measure_mono
  intro x hx
  have hx0 : x = 0 := hx
  subst x
  change nearZeroLoss 0 ^ α = ⊤
  rw [nearZeroLoss_zero, ENNReal.top_rpow_of_pos hα]

theorem atom_zero_no_nearZero_moment (μ : Measure ℝ) (hAtom : μ {0} ≠ 0) :
    ¬ HasSomeNearZeroMoment μ := by
  rintro ⟨α, hα, hfin⟩
  unfold HasFiniteNearZeroMoment at hfin
  rw [atom_zero_infinite_nearZero_moment μ hAtom hα] at hfin
  exact (lt_irrefl _) hfin

theorem finite_nearZero_moment_no_atom (μ : Measure ℝ) {α : ℝ} (hα : 0 < α)
    (hfin : HasFiniteNearZeroMoment μ α) : μ {0} = 0 := by
  by_contra hAtom
  unfold HasFiniteNearZeroMoment at hfin
  rw [atom_zero_infinite_nearZero_moment μ hAtom hα] at hfin
  exact (lt_irrefl _) hfin

end PeriodicBands
