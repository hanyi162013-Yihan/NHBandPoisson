module

public import PeriodicBands.OriginalRectangularMinorGram

/-! # Exact integrability and factorial second moments of the actual original rectangular maximal minors -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem original_raw_panel_minor_square_integrable {m d : ℕ}
    (laws : Fin m → Fin d → RealEntryLaw) (I : Set.powersetCard (Fin d) m) :
    Integrable (fun x => ‖originalRawPanelMinor x I‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have h := original_raw_panel_minor_gram_integrable laws I I
  simp_rw [← EllipticLaw.norm_sq_as_mul_conj] at h
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using h.re

theorem original_raw_panel_minor_second_moment {m d : ℕ}
    (laws : Fin m → Fin d → RealEntryLaw) (I : Set.powersetCard (Fin d) m) :
    (∫ x, ‖originalRawPanelMinor x I‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = (m.factorial : ℝ) := by
  have h := original_raw_panel_minor_gram laws I I
  simp_rw [ite_true, ← EllipticLaw.norm_sq_as_mul_conj] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

end PeriodicBands
