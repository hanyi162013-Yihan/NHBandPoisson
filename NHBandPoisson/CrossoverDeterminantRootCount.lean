module

public import NHBandPoisson.CrossoverDiskCountJensen
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Logarithmic counts of the roots of the complementary determinant. -/

@[expose] public noncomputable section

open Filter MeromorphicOn Metric Polynomial Real Set
open scoped BigOperators

namespace NHBandPoisson

private theorem analyticOrderAt_polynomial_eval (p : ℂ[X]) (hp : p≠0) (u : ℂ) :
    analyticOrderAt p.eval u=(p.rootMultiplicity u:ℕ) := by
  obtain ⟨q,hq,hNo⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp u
  have hEval : q.eval u≠0 := fun h ↦ hNo (Polynomial.dvd_iff_isRoot.mpr h)
  have hFac : p.eval = ((fun z : ℂ ↦ z-u)^p.rootMultiplicity u)*q.eval := by
    funext z
    conv_lhs => rw [hq]
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,
      Polynomial.eval_C,Pi.mul_apply,Pi.pow_apply]
  have hQ : AnalyticAt ℂ q.eval u :=
    (analyticOnNhd_id.aeval_polynomial q) u (Set.mem_univ u)
  rw [hFac,analyticOrderAt_mul (by fun_prop) hQ,analyticOrderAt_centeredMonomial,
    hQ.analyticOrderAt_eq_zero.mpr hEval,add_zero]

/-- Scalar-normalized polynomial with the exponential factor used at a
one-eigenvalue Palm pin. -/
def crossoverTiltedPolynomial (p : ℂ[X]) (c : ℂ) (z : ℂ) : ℂ :=
  (Complex.exp (c*z)/p.eval 0)*p.eval z

private theorem analyticOnNhd_crossoverTiltedPolynomial (p : ℂ[X]) (c : ℂ)
    (S : Set ℂ) : AnalyticOnNhd ℂ (crossoverTiltedPolynomial p c) S := by
  intro z _
  have hP : AnalyticAt ℂ p.eval z :=
    (analyticOnNhd_id.aeval_polynomial p) z (Set.mem_univ z)
  have hE : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (c*w)/p.eval 0) z :=
    (((analyticAt_const (v:=c)).mul analyticAt_id).cexp').div_const
  exact hE.mul hP

private theorem analyticOrderAt_crossoverTiltedPolynomial (p : ℂ[X]) (c : ℂ)
    (h0 : p.eval 0≠0) (u : ℂ) :
    analyticOrderAt (crossoverTiltedPolynomial p c) u=(p.rootMultiplicity u:ℕ) := by
  have hp : p≠0 := by intro h; simp [h] at h0
  have hP : AnalyticAt ℂ p.eval u :=
    (analyticOnNhd_id.aeval_polynomial p) u (Set.mem_univ u)
  have hE : AnalyticAt ℂ (fun w : ℂ ↦ Complex.exp (c*w)/p.eval 0) u :=
    (((analyticAt_const (v:=c)).mul analyticAt_id).cexp').div_const
  have hNZ : (fun w : ℂ ↦ Complex.exp (c*w)/p.eval 0) u≠0 :=
    div_ne_zero (Complex.exp_ne_zero _) h0
  change analyticOrderAt ((fun w : ℂ ↦ Complex.exp (c*w)/p.eval 0)*p.eval) u=_
  rw [analyticOrderAt_mul hE hP,hE.analyticOrderAt_eq_zero.mpr hNZ,zero_add,
    analyticOrderAt_polynomial_eval p hp]

/-- The logarithmic count includes multiplicity. Boundary roots give zero
weight and the nonvanishing value at the pin excludes a root at zero. -/
theorem crossover_exp_logarithmic_rootCount_le (p : ℂ[X]) (c : ℂ) (h0 : p.eval 0≠0)
    {R : ℝ} (hR : 0<R) :
    Real.exp (2*(∑ u ∈ p.roots.toFinset.filter (fun z ↦ ‖z‖≤R),
        (p.rootMultiplicity u:ℝ)*Real.log (R*‖u‖⁻¹))) ≤
      circleAverage (fun z ↦ ‖crossoverTiltedPolynomial p c z‖^2) 0 R := by
  classical
  let F := crossoverTiltedPolynomial p c
  let S := p.roots.toFinset.filter (fun z ↦ ‖z‖≤R)
  have hp : p≠0 := by intro h; simp [h] at h0
  have hF := analyticOnNhd_crossoverTiltedPolynomial p c (closedBall (0:ℂ) R)
  have hF0 : F 0=1 := by simp [F,crossoverTiltedPolynomial,h0]
  have hDiv (u : ℂ) (hu : ‖u‖≤R) : (divisor F (closedBall 0 R) u:ℝ)=(p.rootMultiplicity u:ℝ) := by
    rw [hF.divisor_apply (by simpa [mem_closedBall,dist_zero_right] using hu),
      analyticOrderAt_crossoverTiltedPolynomial p c h0]
    simp
  have hSup : Function.support (fun u ↦ (divisor F (closedBall 0 R) u:ℝ)*Real.log (R*‖u‖⁻¹)) ⊆ S := by
    intro u hu
    by_contra hNot
    apply hu
    change (divisor F (closedBall 0 R) u:ℝ)*Real.log (R*‖u‖⁻¹)=0
    by_cases hr : ‖u‖≤R
    · have hRoot : ¬p.IsRoot u := fun h ↦ hNot
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Polynomial.mem_roots hp |>.mpr h),hr⟩)
      rw [hDiv u hr,Polynomial.rootMultiplicity_eq_zero hRoot,Nat.cast_zero,zero_mul]
    · have hOut : u∉closedBall (0:ℂ) R := by simpa [mem_closedBall,dist_zero_right] using hr
      simp [hOut]
  have ht := crossover_exp_logCounting_le_circleAverage_sq hR hF hF0
  rw [finsum_eq_sum_of_support_subset _ hSup] at ht
  refine le_trans (le_of_eq ?_) ht
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  rw [hDiv u (Finset.mem_filter.mp hu).2]

theorem crossover_logarithmic_rootCount_le (p : ℂ[X]) (c : ℂ) (h0 : p.eval 0≠0)
    {R : ℝ} (hR : 0<R) :
    2*(∑ u ∈ p.roots.toFinset.filter (fun z ↦ ‖z‖≤R),
        (p.rootMultiplicity u:ℝ)*Real.log (R*‖u‖⁻¹)) ≤
      Real.log (circleAverage (fun z ↦ ‖crossoverTiltedPolynomial p c z‖^2) 0 R) := by
  have h := crossover_exp_logarithmic_rootCount_le p c h0 hR
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

private theorem eval_crossoverComplementCharpoly {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix I I ℂ) (a ε z : ℂ) (hε : ε≠0) :
    (ε⁻¹ • (B-a • 1)).charpoly.eval z =
      (-ε⁻¹)^Fintype.card I*(B-(a+ε*z) • 1).det := by
  rw [Matrix.eval_charpoly,← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i=j
  · simp only [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,
      Matrix.sub_apply,smul_eq_mul,hij,ite_true,mul_one]
    field_simp
    ring
  · simp only [Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply,Matrix.smul_apply,
      Matrix.sub_apply,smul_eq_mul,hij,ite_false,mul_zero,sub_zero,zero_sub,neg_mul]

set_option maxHeartbeats 1200000 in
/-- The root count of the shifted and scaled Schur complement is bounded
by the circle mean square of the normalized determinant ratio. -/
theorem crossover_exp_logarithmic_schurComplementRootCount_le
    {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ) {a ε : ℂ} (c : ℂ)
    (hε : ε≠0) (hB : (B-a • 1).det≠0) {R : ℝ} (hR : 0<R) :
    let p := (ε⁻¹ • (B-a • 1)).charpoly
    Real.exp (2*(∑ u ∈ p.roots.toFinset.filter (fun z ↦ ‖z‖≤R),
        (p.rootMultiplicity u:ℝ)*Real.log (R*‖u‖⁻¹))) ≤
      circleAverage (fun z ↦ ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det/(B-a • 1).det‖^2) 0 R := by
  intro p
  let d := (-ε⁻¹)^Fintype.card I
  have hd : d≠0 := pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hε))
  have hEval (z : ℂ) : p.eval z=d*(B-(a+ε*z) • 1).det :=
    eval_crossoverComplementCharpoly B a ε z hε
  have hEval0 : p.eval 0=d*(B-a • 1).det := by rw [hEval,mul_zero,add_zero]
  have h0 : p.eval 0≠0 := by rw [hEval0]; exact mul_ne_zero hd hB
  have hF (z : ℂ) : crossoverTiltedPolynomial p c z =
      Complex.exp (c*z)*(B-(a+ε*z) • 1).det/(B-a • 1).det := by
    unfold crossoverTiltedPolynomial
    rw [hEval0,hEval]
    field_simp [hd,hB]
  simpa only [hF] using crossover_exp_logarithmic_rootCount_le p c h0 hR

theorem crossover_logarithmic_schurComplementRootCount_le
    {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℂ) {a ε : ℂ} (c : ℂ)
    (hε : ε≠0) (hB : (B-a • 1).det≠0) {R : ℝ} (hR : 0<R) :
    let p := (ε⁻¹ • (B-a • 1)).charpoly
    2*(∑ u ∈ p.roots.toFinset.filter (fun z ↦ ‖z‖≤R),
        (p.rootMultiplicity u:ℝ)*Real.log (R*‖u‖⁻¹)) ≤
      Real.log (circleAverage (fun z ↦ ‖Complex.exp (c*z)*(B-(a+ε*z) • 1).det/(B-a • 1).det‖^2) 0 R) := by
  have h := crossover_exp_logarithmic_schurComplementRootCount_le B c hε hB hR
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

end NHBandPoisson
