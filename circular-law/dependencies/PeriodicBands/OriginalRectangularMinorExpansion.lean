module

public import PeriodicBands.OriginalMinorRowChoices
public import EllipticLaw.Section4.PhasePolynomials

/-! # The actual rectangular maximal minors expand in the actual independent row-label tensor basis -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

def originalRawPanelMinor {m d : ℕ} (x : Fin m → Fin d → ℝ) (I : Set.powersetCard (Fin d) m) : ℂ :=
  Matrix.det (fun i j : Fin m => (x i (Set.powersetCard.ofFinEmbEquiv.symm I j) : ℂ))

theorem original_raw_panel_minor_expansion {m d : ℕ} (x : Fin m → Fin d → ℝ) (I : Set.powersetCard (Fin d) m) :
    originalRawPanelMinor x I = ∑ σ : Equiv.Perm (Fin m),
      (EllipticLaw.Section4.determinantPhases (Fin m)).coeff σ * originalRectangularRowTensor (originalMinorRowChoice I σ) x := by
  rw [originalRawPanelMinor, ← EllipticLaw.Section4.determinantPhases_sum]
  rfl

theorem original_raw_panel_minor_gram_integrable {m d : ℕ}
    (laws : Fin m → Fin d → RealEntryLaw) (I J : Set.powersetCard (Fin d) m) :
    Integrable (fun x => originalRawPanelMinor x I * conj (originalRawPanelMinor x J))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  simp_rw [original_raw_panel_minor_expansion]
  exact EllipticLaw.finite_bilinear_integrable _ _ _ _ _
    (fun σ τ => original_rectangular_row_tensor_gram_integrable laws (originalMinorRowChoice I σ) (originalMinorRowChoice J τ))

end PeriodicBands
