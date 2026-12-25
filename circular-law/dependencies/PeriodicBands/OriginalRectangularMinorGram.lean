module

public import PeriodicBands.OriginalRectangularMinorExpansion

/-! # The actual rectangular maximal minors have diagonal covariance m!, under every original centered variance-one law pattern -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem original_raw_panel_minor_gram {m d : ℕ} (laws : Fin m → Fin d → RealEntryLaw)
    (I J : Set.powersetCard (Fin d) m) :
    (∫ x, originalRawPanelMinor x I * conj (originalRawPanelMinor x J)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      if I = J then (m.factorial : ℂ) else 0 := by
  let c := (EllipticLaw.Section4.determinantPhases (Fin m)).coeff
  simp_rw [original_raw_panel_minor_expansion]
  rw [EllipticLaw.finite_bilinear_integral _ _ _ _ _
    (fun σ τ => original_rectangular_row_tensor_gram_integrable laws (originalMinorRowChoice I σ) (originalMinorRowChoice J τ))]
  simp_rw [original_rectangular_row_tensor_gram, original_minor_row_choice_eq_iff]
  by_cases hIJ : I = J
  · subst J
    simp only [true_and, ite_true]
    have hInner (σ : Equiv.Perm (Fin m)) :
        (∑ τ : Equiv.Perm (Fin m), (c σ * conj (c τ)) * if σ = τ then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single σ]
      · rw [if_pos rfl, mul_one, ← EllipticLaw.norm_sq_as_mul_conj]
        have h := (EllipticLaw.Section4.determinantPhases (Fin m)).unit_modulus σ
        change ‖c σ‖ = 1 at h
        simp only [h, one_pow, Complex.ofReal_one]
      · intro τ hτ hne
        simp only [Ne.symm hne, ite_false, mul_zero]
      · simp
    change (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin m), (c σ * conj (c τ)) * if σ = τ then 1 else 0) = _
    simp_rw [hInner]
    simp [Fintype.card_perm]
  · simp only [hIJ, false_and, ite_false, mul_zero, Finset.sum_const_zero]

end PeriodicBands
