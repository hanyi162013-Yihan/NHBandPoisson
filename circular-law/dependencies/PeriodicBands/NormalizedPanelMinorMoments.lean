module

public import PeriodicBands.NormalizedPanelMinor

/-! # Actual physical boundary minors have the exact factorial-over-dimension covariance -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

theorem original_normalized_panel_minor_gram_integrable {m d : ℕ}
    (laws : Fin m → Fin d → RealEntryLaw) (I J : Set.powersetCard (Fin d) m) :
    Integrable (fun x => originalNormalizedPanelMinor x I * conj (originalNormalizedPanelMinor x J))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  let c : ℂ := (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) ^ m
  have h := (original_raw_panel_minor_gram_integrable laws I J).const_mul (c * conj c)
  apply h.congr
  apply ae_of_all
  intro x
  simp only [original_normalized_panel_minor_scale, c, map_mul]
  ring

theorem original_normalized_panel_minor_gram {m d : ℕ}
    (laws : Fin m → Fin d → RealEntryLaw) (I J : Set.powersetCard (Fin d) m) :
    (∫ x, originalNormalizedPanelMinor x I * conj (originalNormalizedPanelMinor x J)
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      if I = J then (((m.factorial : ℝ) / (d : ℝ) ^ m : ℝ) : ℂ) else 0 := by
  let c : ℂ := (((Real.sqrt (d : ℝ))⁻¹ : ℝ) : ℂ) ^ m
  have hPoint (x : Fin m → Fin d → ℝ) :
      originalNormalizedPanelMinor x I * conj (originalNormalizedPanelMinor x J) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (originalRawPanelMinor x I * conj (originalRawPanelMinor x J)) := by
    rw [EllipticLaw.norm_sq_as_mul_conj]
    simp only [original_normalized_panel_minor_scale, c, map_mul]
    ring
  simp_rw [hPoint]
  rw [integral_const_mul, original_raw_panel_minor_gram laws I J]
  have hNorm : ‖c‖ ^ 2 = (d : ℝ)⁻¹ ^ m := normalized_panel_minor_scale_norm_sq
  rw [hNorm]
  by_cases hIJ : I = J
  · simp only [hIJ, ite_true, div_eq_mul_inv, inv_pow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    ring
  · simp only [hIJ, ite_false, mul_zero]

theorem original_normalized_panel_minor_square_integrable {m d : ℕ}
    (laws : Fin m → Fin d → RealEntryLaw) (I : Set.powersetCard (Fin d) m) :
    Integrable (fun x => ‖originalNormalizedPanelMinor x I‖ ^ 2)
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
  have h := original_normalized_panel_minor_gram_integrable laws I I
  simp_rw [← EllipticLaw.norm_sq_as_mul_conj] at h
  simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using h.re

theorem original_normalized_panel_minor_second_moment {m d : ℕ}
    (laws : Fin m → Fin d → RealEntryLaw) (I : Set.powersetCard (Fin d) m) :
    (∫ x, ‖originalNormalizedPanelMinor x I‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) = (m.factorial : ℝ) / (d : ℝ) ^ m := by
  have h := original_normalized_panel_minor_gram laws I I
  simp_rw [ite_true, ← EllipticLaw.norm_sq_as_mul_conj] at h
  rw [integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

end PeriodicBands
