module

public import NHBandPoisson.CrossoverWickBlockLinear
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Fixed Gaussian Wick blocks have every finite integer moment. -/

@[expose] public noncomputable section

open MeasureTheory Polynomial ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

private theorem integrable_eval_polynomial_standardGaussian (p : Polynomial ℝ) :
    Integrable p.eval (gaussianReal 0 1) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun i _ ↦ (integrable_pow_crossoverStdGaussian i).const_mul _

private theorem integrable_norm_crossoverWickHermite_pow (d : Fin 4) (m : ℕ) :
    Integrable (fun x ↦ ‖crossoverWickHermite d x‖^m) (gaussianReal 0 1) := by
  let P : Polynomial ℝ :=
    if d=0 then 1 else if d=1 then Polynomial.X else
      if d=2 then Polynomial.X^2-1 else Polynomial.X^3-Polynomial.C 3*Polynomial.X
  have hP (x : ℝ) : P.eval x=crossoverWickHermite d x := by
    unfold P crossoverWickHermite
    split_ifs <;> simp
  have h := (integrable_eval_polynomial_standardGaussian (P^m)).norm
  simpa only [Polynomial.eval_pow,hP,norm_pow] using h

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

theorem memLp_crossoverWickTriple_nat (u : Fin 3→I) (m : ℕ) :
    MemLp (crossoverWickTriple u) (m:ℝ≥0∞) (μ : Measure (I→ℝ)) := by
  have hm : AEStronglyMeasurable (crossoverWickTriple u) μ :=
    (measurable_crossoverWickTriple u).aestronglyMeasurable
  by_cases h : m=0
  · simpa only [h,Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable] using hm
  apply (integrable_norm_rpow_iff hm (by exact_mod_cast h) (by simp)).mp
  simp only [ENNReal.toReal_natCast,Real.rpow_natCast,crossoverWickTriple,norm_prod,← Finset.prod_pow]
  exact Integrable.fintype_prod fun i ↦
    integrable_norm_crossoverWickHermite_pow (crossoverTripleMultiplicity u i) m

theorem memLp_crossoverWickBlockPolynomial_nat {K : Type*}
    (B : Finset K) (u : K→Fin 3→I) (c : K→ℝ) (m : ℕ) :
    MemLp (crossoverWickBlockPolynomial B u c) (m:ℝ≥0∞) (μ : Measure (I→ℝ)) :=
  memLp_finsetSum _ fun j _ ↦ (memLp_crossoverWickTriple_nat (u j) m).const_smul (c j)

omit [DecidableEq I] in
theorem memLp_sum_abs_standardGaussianCoordinates (m : ℕ) :
    MemLp (fun x : I→ℝ ↦ ∑ i,|x i|) (m:ℝ≥0∞) (μ : Measure (I→ℝ)) := by
  have h : MemLp (id : ℝ→ℝ) (m:ℝ≥0∞) (gaussianReal 0 1) := by
    have H : MemLp (id : ℝ→ℝ) (m:NNReal) (gaussianReal 0 1) :=
      memLp_id_gaussianReal (m:NNReal)
    exact_mod_cast H
  refine memLp_finsetSum _ fun i _ ↦ ?_
  simpa only [Real.norm_eq_abs,Function.comp_def,id_eq] using h.norm.comp_measurePreserving
    (measurePreserving_eval (fun _ : I ↦ gaussianReal 0 1) i)

theorem integral_crossoverWickBlockPolynomial_smul_continuousLinear
    {K E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : Finset K) (u : K→Fin 3→I) (c : K→ℝ) (D : (I→ℝ)→L[ℝ] E) :
    (∫ x : I→ℝ,crossoverWickBlockPolynomial B u c x • D x ∂μ)=0 := by
  let w := crossoverWickBlockPolynomial B u c
  let V (i : I) := D (Pi.single i 1)
  have hD (x : I→ℝ) : D x=∑ i,x i • V i := by
    have h := congrArg D (pi_eq_sum_univ' x)
    simpa only [map_sum,map_smul,V] using h
  have hI (i : I) : Integrable (fun x : I→ℝ ↦ w x*x i) μ := by
    unfold w crossoverWickBlockPolynomial
    simp_rw [Finset.sum_mul,mul_assoc]
    exact integrable_finsetSum _ fun j _ ↦
      (integrable_and_integral_crossoverWickTriple_mul_coord (u j) i).1.const_mul _
  have hZero (i : I) : (∫ x : I→ℝ,w x*x i ∂μ)=0 := by
    have h := integral_crossoverWickBlockPolynomial_mul_linear B u c (Pi.single i 1)
    have hEq (x : I→ℝ) : crossoverGaussianLinearScore (Pi.single i 1) x=x i := by
      rw [crossoverGaussianLinearScore,Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    simpa only [hEq] using h
  change (∫ x : I→ℝ,w x • D x ∂μ)=0
  simp_rw [hD,Finset.smul_sum,smul_smul]
  rw [integral_finsetSum _ (fun i _ ↦ (hI i).smul_const (V i))]
  simp only [integral_smul_const,hZero,zero_smul,Finset.sum_const_zero]

end NHBandPoisson
