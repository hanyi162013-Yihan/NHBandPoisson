module

public import NHBandPoisson.GinibreKernel
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Vandermonde

/-! The rank-two Ginibre correlation and its continuous divided
extension to the diagonal in the normalization of Theorem 1.5. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology ComplexConjugate

namespace NHBandPoisson

theorem ginibreFactorialDensity_one (u : Fin 1 → ℂ) :
    ginibreFactorialDensity u = Real.pi⁻¹ := by
  rw [ginibreFactorialDensity,det_fin_one]
  simp [ginibreKernelMatrix,ginibreKernel_diagonal,← Complex.ofReal_inv]

theorem norm_ginibreKernel_sq (z w : ℂ) :
    ‖ginibreKernel z w‖^2 = Real.exp (-‖z-w‖^2) / Real.pi^2 := by
  rw [ginibreKernel_eq_exp,norm_div,Complex.norm_exp,Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le,div_pow,← Real.exp_nat_mul]
  congr 2
  simp only [Complex.sub_re,Complex.ofReal_re,Nat.cast_ofNat]
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,Complex.sub_im,Complex.sub_re]
  ring

theorem ginibreFactorialDensity_two (u : Fin 2 → ℂ) :
    ginibreFactorialDensity u = (1 - Real.exp (-‖u 0-u 1‖^2)) / Real.pi^2 := by
  rw [ginibreFactorialDensity,det_fin_two]
  change (ginibreKernel (u 0) (u 0) * ginibreKernel (u 1) (u 1) -
    ginibreKernel (u 0) (u 1) * ginibreKernel (u 1) (u 0)).re = _
  rw [ginibreKernel_diagonal,ginibreKernel_diagonal,← ginibreKernel_conj (u 0) (u 1),Complex.mul_conj',
    ← Complex.ofReal_pow,norm_ginibreKernel_sq,← Complex.ofReal_inv,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,Complex.ofReal_re]
  ring

/-- The continuous extension of the rank-two Ginibre correlation
divided by the squared Vandermonde. -/
def ginibreDividedPairDensity (u : Fin 2 → ℂ) : ℝ :=
  dslope (fun r : ℝ ↦ 1-Real.exp (-r)) 0 (‖u 0-u 1‖^2) / Real.pi^2

private theorem hasDerivAt_ginibrePairNumerator :
    HasDerivAt (fun r : ℝ ↦ 1-Real.exp (-r)) 1 0 := by
  have h := (Real.hasDerivAt_exp (-(0:ℝ))).comp 0 ((hasDerivAt_id (0:ℝ)).neg)
  simpa [Function.comp_def] using h.const_sub 1

theorem continuous_ginibreDividedPairDensity : Continuous ginibreDividedPairDensity := by
  have hSlope : Continuous (dslope (fun r : ℝ ↦ 1-Real.exp (-r)) 0) := by
    rw [← continuousOn_univ,continuousOn_dslope univ_mem]
    exact ⟨(continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn,
      hasDerivAt_ginibrePairNumerator.differentiableAt⟩
  exact (hSlope.comp (((continuous_apply 0).sub (continuous_apply 1)).norm.pow 2)).div_const _

theorem ginibreDividedPairDensity_at_collision (u : Fin 2 → ℂ) (hu : u 0 = u 1) :
    ginibreDividedPairDensity u = (Real.pi^2)⁻¹ := by
  simp [ginibreDividedPairDensity,hu,hasDerivAt_ginibrePairNumerator.deriv,one_div]

theorem ginibreFactorialDensity_two_eq_vandermonde (u : Fin 2 → ℂ) :
    ginibreFactorialDensity u = ‖(Matrix.vandermonde u).det‖^2 * ginibreDividedPairDensity u := by
  have hV : (Matrix.vandermonde u).det = u 1-u 0 := by
    simp [Matrix.det_fin_two,Matrix.vandermonde_apply]
  rw [hV,norm_sub_rev,ginibreFactorialDensity_two]
  by_cases h : u 0 = u 1
  · simp [h]
  · have hSq : ‖u 0-u 1‖^2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    rw [ginibreDividedPairDensity,dslope_of_ne _ hSq,slope_def_field,sub_zero,neg_zero,Real.exp_zero,sub_self,
      sub_zero]
    field_simp [hSq, norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)]

end NHBandPoisson
