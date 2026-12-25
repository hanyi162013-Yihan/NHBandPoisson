module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.RingTheory.MatrixPolynomialAlgebra

/-! A circle bound controls the sum of all positive grades after
removing the constant term and dividing the polynomial by its variable. -/

@[expose] public noncomputable section

open Matrix Polynomial Metric
open scoped Polynomial

namespace NHBandPoisson

private theorem norm_ginibrePolynomial_eval_le_of_circle (p : ℂ[X])
    {r C : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ = r → ‖p.eval z‖ ≤ C) (z : ℂ) (hz : ‖z‖ ≤ r) :
    ‖p.eval z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0:ℂ)) (r:=r))
    p.differentiable.diffContOnCl
  · intro w hw
    exact h w (by simpa only [mem_sphere,dist_zero_right] using frontier_ball_subset_sphere hw)
  · rw [closure_ball _ hr.ne']
    simpa only [mem_closedBall,dist_zero_right] using hz

theorem norm_ginibrePolynomial_eval_one_sub_eval_zero_le_of_circle (p : ℂ[X])
    {r C : ℝ} (hr : 1 ≤ r) (h : ∀ z : ℂ, ‖z‖ = r → ‖p.eval z‖ ≤ C) :
    ‖p.eval 1-p.eval 0‖ ≤ 2*C/r := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have h₀ : ‖p.eval 0‖ ≤ C := norm_ginibrePolynomial_eval_le_of_circle p hr₀ h 0 (by simp [hr₀.le])
  have he (z : ℂ) : z*(p.divX.eval z) = p.eval z-p.eval 0 := by
    have hz := congrArg (Polynomial.eval z) p.X_mul_divX_add
    simp only [eval_add,eval_mul,eval_X,eval_C,coeff_zero_eq_eval_zero] at hz
    exact eq_sub_of_add_eq hz
  have hdiv (z : ℂ) (hz : ‖z‖=r) : ‖p.divX.eval z‖ ≤ 2*C/r := by
    apply (le_div_iff₀ hr₀).2
    rw [mul_comm,← hz,← norm_mul,he,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h z hz) h₀)
  have h1 := norm_ginibrePolynomial_eval_le_of_circle p.divX hr₀ hdiv 1 (by simpa only [norm_one])
  rwa [← he 1,one_mul]

variable {I : Type*} [Fintype I] [DecidableEq I]

def ginibreAffineDeterminantPolynomial (A E : Matrix I I ℂ) : ℂ[X] :=
  (A.map Polynomial.C+(Polynomial.X:ℂ[X]) • E.map Polynomial.C).det

theorem eval_ginibreAffineDeterminantPolynomial (A E : Matrix I I ℂ) (z : ℂ) :
    (ginibreAffineDeterminantPolynomial A E).eval z = (A+z • E).det := by
  unfold ginibreAffineDeterminantPolynomial
  rw [eval_det,matPolyEquiv_eval_eq_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,Polynomial.eval_add,
    smul_eq_mul,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]

theorem norm_det_ginibre_positive_grades_le_of_circle (A E : Matrix I I ℂ)
    {r C : ℝ} (hr : 1 ≤ r) (h : ∀ z : ℂ, ‖z‖ = r → ‖(A+z • E).det‖ ≤ C) :
    ‖(A+E).det-A.det‖ ≤ 2*C/r := by
  have hBound := norm_ginibrePolynomial_eval_one_sub_eval_zero_le_of_circle
    (ginibreAffineDeterminantPolynomial A E) hr (by simpa only [eval_ginibreAffineDeterminantPolynomial] using h)
  simpa only [eval_ginibreAffineDeterminantPolynomial,one_smul,zero_smul,add_zero] using hBound

end NHBandPoisson
