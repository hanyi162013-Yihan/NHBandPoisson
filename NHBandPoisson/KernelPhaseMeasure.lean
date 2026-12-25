module

public import NHBandPoisson.KernelPhaseAverage
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Phase cancellation under a law invariant under coordinate signs. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def signChangeDirection (s : I → Bool) (o : I → ℂ) : I → ℂ :=
  fun i ↦ (coordinateSign s i : ℂ) * o i

omit [Fintype I] [DecidableEq I] in
@[simp] theorem norm_signChangeDirection (s : I → Bool) (o : I → ℂ) (i : I) :
    ‖signChangeDirection s o i‖ = ‖o i‖ := by
  unfold signChangeDirection coordinateSign
  split <;> simp

/-- Weighted phase averaging is valid for any measurable nonnegative
weight depending only on the squared coordinate moduli. -/
theorem lintegral_omittedDirection_norm_sq
    (ν : Measure (I → ℂ)) (hν : ∀ s, MeasurePreserving (signChangeDirection s) ν ν)
    (w : (I → ℂ) → ℝ≥0∞) (hw : Measurable w)
    (hinv : ∀ s o, w (signChangeDirection s o) = w o)
    (a : I → ℂ) :
    (∫⁻ o, w o * ENNReal.ofReal (‖∑ i, conj (o i) * a i‖^2) ∂ν) =
      ∫⁻ o, w o * ENNReal.ofReal (∑ i, ‖o i‖^2 * ‖a i‖^2) ∂ν := by
  let F (o : I → ℂ) := w o * ENNReal.ofReal (‖∑ i, conj (o i) * a i‖^2)
  let G (o : I → ℂ) := w o * ENNReal.ofReal (∑ i, ‖o i‖^2 * ‖a i‖^2)
  let c : ℝ≥0∞ := Fintype.card (I → Bool)
  have hF : Measurable F := by
    unfold F
    exact hw.mul (by fun_prop)
  have hG : Measurable G := by
    unfold G
    exact hw.mul (by fun_prop)
  have hpoint (o : I → ℂ) : (∑ s : I → Bool, F (signChangeDirection s o)) = c * G o := by
    have H (s : I → Bool) : F (signChangeDirection s o) =
        w o * ENNReal.ofReal (‖∑ i, (coordinateSign s i : ℂ) * conj (o i) * a i‖^2) := by
      simp only [F, hinv, signChangeDirection, map_mul, Complex.conj_ofReal]
    simp_rw [H, ← Finset.mul_sum,
      ← ENNReal.ofReal_sum_of_nonneg (fun s _ ↦ sq_nonneg
        ‖∑ i, (coordinateSign s i : ℂ) * conj (o i) * a i‖),
      sum_omittedDirectionSign_norm_sq]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    unfold G c
    ring
  have hsum : (∫⁻ o, ∑ s : I → Bool, F (signChangeDirection s o) ∂ν) =
      c * ∫⁻ o, F o ∂ν := by
    have hm (s : I → Bool) : Measurable (fun o ↦ F (signChangeDirection s o)) :=
      hF.comp (hν s).measurable
    have he (s : I → Bool) : (∫⁻ o, F (signChangeDirection s o) ∂ν) = ∫⁻ o, F o ∂ν :=
      (hν s).lintegral_comp hF
    rw [lintegral_finsetSum _ (fun s _ ↦ hm s)]
    simp_rw [he]
    simp [c, nsmul_eq_mul]
  have h : c * (∫⁻ o, F o ∂ν) = c * (∫⁻ o, G o ∂ν) := by
    rw [← hsum]
    simp_rw [hpoint]
    rw [lintegral_const_mul _ hG]
  have hc : c ≠ 0 := by
    unfold c
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩).ne'
  exact (ENNReal.mul_right_inj hc (by simp [c])).mp h

end NHBandPoisson
