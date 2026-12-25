module

public import PeriodicBands.OriginalRectangularRowTensors

/-! # Exact coefficient energy for an actual finite orthogonal random family with a common variance -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem finite_orthogonal_coefficient_energy {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
    (μ : Measure Ω) (c : α → ℂ) (Φ : α → Ω → ℂ) (q : ℝ)
    (hInt : ∀ a b, Integrable (fun x => Φ a x * conj (Φ b x)) μ)
    (hGram : ∀ a b, (∫ x, Φ a x * conj (Φ b x) ∂μ) = if a = b then (q : ℂ) else 0) :
    Integrable (fun x => ‖∑ a, c a * Φ a x‖ ^ 2) μ ∧
      (∫ x, ‖∑ a, c a * Φ a x‖ ^ 2 ∂μ) = q * (∑ a, ‖c a‖ ^ 2) := by
  classical
  refine ⟨EllipticLaw.finite_sum_norm_sq_integrable μ c Φ hInt, ?_⟩
  apply Complex.ofReal_injective
  have h := EllipticLaw.finite_sum_second_moment μ c Φ hInt
  simp_rw [hGram] at h
  have hInner (a : α) :
      (∑ b, (c a * conj (c b)) * if a = b then (q : ℂ) else 0) = ((q * ‖c a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single a]
    · rw [if_pos rfl, ← EllipticLaw.norm_sq_as_mul_conj]
      push_cast
      ring
    · intro b hb hne
      simp only [Ne.symm hne, ite_false, mul_zero]
    · simp
  simp_rw [hInner] at h
  simpa only [← Complex.ofReal_sum, ← Finset.mul_sum] using h

end PeriodicBands
