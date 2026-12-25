module

public import NHBandPoisson.EntryDensity
public import Mathlib.MeasureTheory.Integral.Pi

/-! Circular complex Gaussian sums and the variances entering the eigenpair equations. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal RealInnerProductSpace

namespace NHBandPoisson

theorem charFun_circularGaussian (v : ℝ≥0) (z : ℂ) :
    charFun (circularGaussian v) z =
      Complex.exp ((-(v : ℝ) * ‖z‖ ^ 2 / 2 : ℝ) : ℂ) := by
  rw [charFun_apply, circularGaussian]
  have hmeas : Measurable (fun x : ℂ ↦ Complex.exp (((inner ℝ x z : ℝ) : ℂ) * Complex.I)) :=
    (by fun_prop : Continuous (fun x : ℂ ↦ Complex.exp (((inner ℝ x z : ℝ) : ℂ) * Complex.I))).measurable
  rw [integral_map Complex.equivRealProdCLM.symm.continuous.measurable.aemeasurable
    hmeas.aestronglyMeasurable]
  have heq (x : ℝ × ℝ) :
      Complex.exp (((inner ℝ (Complex.equivRealProdCLM.symm x) z : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((z.re : ℂ) * x.1 * Complex.I) *
        Complex.exp ((z.im : ℂ) * x.2 * Complex.I) := by
    rw [← Complex.exp_add, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    change Complex.exp (((z.re * x.1 - z.im * -x.2 : ℝ) : ℂ) * Complex.I) = _
    congr 1
    push_cast
    ring
  simp_rw [heq]
  rw [integral_prod_mul (f := fun x : ℝ ↦ Complex.exp ((z.re : ℂ) * x * Complex.I))
    (g := fun x : ℝ ↦ Complex.exp ((z.im : ℂ) * x * Complex.I)),
    ← charFun_apply_real z.re, ← charFun_apply_real z.im,
    charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  rw [Complex.sq_norm, Complex.normSq_apply]
  push_cast
  ring

/-- The component variance of a complex linear combination of independent
circular Gaussians is the sum of component variances times squared moduli. -/
theorem circularGaussian_weighted_sum {I : Type*} [Fintype I] (v : I → ℝ≥0) (a : I → ℂ) :
    (Measure.pi (fun i ↦ circularGaussian (v i))).map
      (fun x : I → ℂ ↦ ∑ i, a i * x i) =
        circularGaussian (∑ i, v i * ‖a i‖₊ ^ 2) := by
  apply Measure.ext_of_charFun
  funext z
  let S (x : I → ℂ) := ∑ i, a i * x i
  have hS : Measurable S := by unfold S; fun_prop
  rw [charFun_apply, integral_map hS.aemeasurable (by fun_prop : AEStronglyMeasurable _ _)]
  have hsum (x : I → ℂ) : inner ℝ (S x) z = ∑ i, inner ℝ (x i) (((starRingEnd ℂ) (a i)) * z) := by
    unfold S
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Complex.inner, map_mul]
    congr 1
    ring
  simp_rw [hsum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℂ) ↦
    Complex.exp (((inner ℝ x ((starRingEnd ℂ) (a i) * z) : ℝ) : ℂ) * Complex.I))]
  simp_rw [← charFun_apply, charFun_circularGaussian, ← Complex.exp_sum]
  apply congrArg Complex.exp
  rw [← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, norm_mul, mul_pow]
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [show ‖(starRingEnd ℂ) (a i)‖ = ‖a i‖ from norm_star (a i)]
  ring

end NHBandPoisson
