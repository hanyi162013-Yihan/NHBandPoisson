module

public import PeriodicBands.ComplexRowOrthonormalLabels
public import PeriodicBands.OriginalRowArrayLaw
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Independent complex label pairs realize every fixed hybrid mask exactly -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Classical.propDecidable

def maskedComplexEntryLaw {κ : Type*} (L R : κ → CenteredUnitLaw) (mask : κ → Prop)
    (i : κ) : CenteredUnitLaw := if mask i then R i else L i

def maskedComplexCoupledReadout {κ : Type*} (mask : κ → Prop) (x : κ → ℂ × ℂ)
    (i : κ) : ℂ := if mask i then (x i).2 else (x i).1

theorem masked_complex_independent_readout_measurePreserving {κ : Type*} [Fintype κ]
    (L R : κ → CenteredUnitLaw) (mask : κ → Prop) :
    MeasurePreserving (maskedComplexCoupledReadout mask)
      (Measure.pi (fun i => (L i).law.prod (R i).law))
      (Measure.pi (fun i => (maskedComplexEntryLaw L R mask i).law)) := by
  have h (i : κ) : MeasurePreserving (fun p : ℂ × ℂ => if mask i then p.2 else p.1)
      ((L i).law.prod (R i).law) (maskedComplexEntryLaw L R mask i).law := by
    by_cases hi : mask i
    · simpa only [hi, ite_true, maskedComplexEntryLaw] using
        (measurePreserving_snd (μ := (L i).law) (ν := (R i).law))
    · simpa only [hi, ite_false, maskedComplexEntryLaw] using
        (measurePreserving_fst (μ := (L i).law) (ν := (R i).law))
  exact measurePreserving_pi _ _ h

theorem masked_complex_coupled_readout_agree {κ : Type*} (m n : κ → Prop)
    (x : κ → ℂ × ℂ) (i : κ) (h : m i ↔ n i) :
    maskedComplexCoupledReadout m x i = maskedComplexCoupledReadout n x i := by
  unfold maskedComplexCoupledReadout
  by_cases hi : m i
  · rw [if_pos hi, if_pos (h.mp hi)]
  · rw [if_neg hi, if_neg (fun hn => hi (h.mpr hn))]

end PeriodicBands
