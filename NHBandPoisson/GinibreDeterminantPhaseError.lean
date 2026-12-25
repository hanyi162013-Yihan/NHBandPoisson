module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-! A real radial fluctuation and a small complex remainder control the
determinant modulus. A nonzero angular winding contributes only a phase. -/

@[expose] public noncomputable section

namespace NHBandPoisson

theorem ginibre_norm_exp_of_radial_phase_error_le (u θ : ℝ) (r : ℂ) {E : ℝ} (hE : ‖r‖≤E) :
    ‖Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+r)‖≤Real.exp (|u|+E) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_re,Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  exact add_le_add (le_abs_self _) ((Complex.re_le_norm _).trans hE)

theorem ginibre_norm_exp_sub_one_of_radial_phase_error_le (u θ : ℝ) (r : ℂ) {E : ℝ} (hE : ‖r‖≤E) :
    ‖Complex.exp ((u:ℂ)+Complex.I*(θ:ℂ)+r)-1‖≤
      (|u|+E)*Real.exp (|u|+E)+(if θ=0 then 0 else 2) := by
  let x : ℂ := (u:ℂ)+r
  let p : ℂ := Complex.exp (Complex.I*(θ:ℂ))
  have hP : ‖p‖=1 := by
    simp [p,Complex.norm_exp,Complex.mul_re]
  have hp : ‖p-1‖≤(if θ=0 then 0 else 2) := by
    by_cases hθ : θ=0
    · simp [p,hθ]
    · rw [ite_eq_right hθ]
      have hOne : ‖(1:ℂ)‖=1 := by simpa using Complex.norm_real (1:ℝ)
      exact (norm_sub_le _ _).trans_eq (by rw [hP,hOne]; norm_num)
  have hx : ‖x‖≤|u|+E := by
    unfold x
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add le_rfl hE
  have hN : ‖Complex.exp x-1‖≤(|u|+E)*Real.exp (|u|+E) := by
    have hExp : ‖Complex.exp x-1‖≤‖x‖*Real.exp ‖x‖ := by
      simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp x 1
    exact hExp.trans (mul_le_mul hx (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _) ((norm_nonneg _).trans hx))
  have he : (u:ℂ)+Complex.I*(θ:ℂ)+r=x+Complex.I*(θ:ℂ) := by unfold x; abel
  rw [he,Complex.exp_add]
  change ‖Complex.exp x*p-1‖≤_
  rw [show Complex.exp x*p-1=(Complex.exp x-1)*p+(p-1) by ring]
  exact (norm_add_le _ _).trans (by rw [Complex.norm_mul,hP,mul_one]; exact add_le_add hN hp)

end NHBandPoisson
