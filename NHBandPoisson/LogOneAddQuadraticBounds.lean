module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-! The defect of the linear approximation to log(1+x) is
sandwiched by quadratic functions for x nonnegative. -/

@[expose] public section

open Set

namespace NHBandPoisson

theorem log_one_add_quadratic_defect_bounds {x : ℝ} (hx : 0 ≤ x) :
    x^2/(2*(1+x)) ≤ x - Real.log (1+x) ∧ x - Real.log (1+x) ≤ x^2/2 := by
  have hx₁ : 0 < 1+x := by linarith
  let D (t : ℝ) : ℝ := t - Real.log (1+t) - t^2/(2*(1+x))
  have hD (t : ℝ) (ht : t ∈ Icc 0 x) :
      HasDerivAt D (t/(1+t)-t/(1+x)) t := by
    have ht₁ : 0 < 1+t := by linarith [ht.1]
    have hLog := (Real.hasDerivAt_log ht₁.ne').comp t ((hasDerivAt_id' t).const_add 1)
    have hP := ((hasDerivAt_pow 2 t).div_const (2*(1+x)))
    have h := ((hasDerivAt_id' t).sub hLog).sub hP
    convert h using 1
    · funext u; rfl
    · field_simp [ht₁.ne', hx₁.ne']
      ring
  have hMono : MonotoneOn D (Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 x := interior_subset ht
      rw [(hD t ht').deriv]
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left ht'.1 (by linarith [ht'.1]) (by linarith [ht'.2]))
  constructor
  · have h := hMono (show 0 ∈ Icc 0 x from ⟨le_rfl,hx⟩)
      (show x ∈ Icc 0 x from ⟨hx,le_rfl⟩) hx
    apply sub_nonneg.mp
    simpa [D] using h
  · have h := sub_le_sub_left (Real.le_log_one_add_of_nonneg hx) x
    have hp : 0 < x+2 := by linarith
    calc
      _ ≤ x - 2*x/(x+2) := h
      _ = x^2/(x+2) := by field_simp [hp.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)

end NHBandPoisson
