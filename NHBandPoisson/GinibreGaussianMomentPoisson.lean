module

public import NHBandPoisson.GinibreScaledGaussianFourier
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Poisson summation turns each heat moment on the integer lattice into
a sum of shifted Gaussian Hermite moments over the angle lifts. -/

@[expose] public noncomputable section

open Polynomial Asymptotics Filter Real
open scoped FourierTransform

namespace NHBandPoisson

private theorem isBigO_polynomial_mul_gaussian
    (p : ℝ[X]) (A B C : ℂ) (hA : A.re<0) :
    (fun x : ℝ ↦ ((p.eval x:ℝ):ℂ)*Complex.exp (A*(x:ℂ)^2+B*(x:ℂ)+C))
      =O[cocompact ℝ] (fun x : ℝ ↦ |x|^(-2:ℝ)) := by
  have hP := Polynomial.isBigO_cobounded_of_degree_le
    (P:=p) (Q:=X^p.natDegree) (by
      rw [degree_X_pow]
      exact degree_le_natDegree)
  rw [Metric.cobounded_eq_cocompact] at hP
  have hPoly : (fun x : ℝ ↦ ((p.eval x:ℝ):ℂ)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x|^(p.natDegree:ℝ)) := by
    apply IsBigO.of_norm_left
    simpa only [Complex.norm_real,eval_pow,eval_X,norm_pow,norm_eq_abs,rpow_natCast] using
      hP.norm_left.norm_right
  have hGauss : (fun x : ℝ ↦ Complex.exp (A*(x:ℂ)^2+B*(x:ℂ)+C))
      =O[cocompact ℝ] (fun x : ℝ ↦ |x|^(-(p.natDegree:ℝ)-2)) := by
    simpa only [Complex.exp_add,mul_comm (Complex.exp C)] using
      (cexp_neg_quadratic_isLittleO_abs_rpow_cocompact hA B (-(p.natDegree:ℝ)-2)).isBigO.const_mul_left
        (Complex.exp C)
  have h (x : ℝ) : |x|^(p.natDegree:ℝ) * |x|^(-(p.natDegree:ℝ)-2) = |x|^(-2:ℝ) := by
    rw [← Real.rpow_add' (abs_nonneg x) (by linarith)]
    congr 1
    ring
  exact (hPoly.mul hGauss).congr_right h

theorem isBigO_ginibreShiftedGaussianFourierInput (m : ℕ) (t a b : ℝ) (ht : 0<t) :
    ginibreShiftedGaussianFourierInput m t a b =O[cocompact ℝ]
      (fun x : ℝ ↦ |x|^(-2:ℝ)) := by
  let p : ℝ[X] := (X-C a)^m
  let A : ℂ := (-t/2:ℝ)
  let B : ℂ := (t*a:ℝ)+Complex.I*(b:ℂ)
  let D : ℂ := (-t*a^2/2:ℝ)
  have hA : A.re<0 := by change -t/2<0; linarith
  refine (isBigO_polynomial_mul_gaussian p A B D hA).congr_left (fun x ↦ ?_)
  simp only [p,eval_pow,eval_sub,eval_X,eval_C,Complex.ofReal_pow,ginibreShiftedGaussianFourierInput,
    ginibreGaussianPhase,Complex.ofReal_exp,mul_assoc,← Complex.exp_add]
  congr 2
  dsimp only [A,B,D]
  push_cast
  ring

theorem isBigO_fourier_ginibreShiftedGaussianFourierInput (m : ℕ) (t a b : ℝ) (ht : 0<t) :
    (𝓕 (ginibreShiftedGaussianFourierInput m t a b)) =O[cocompact ℝ]
      (fun x : ℝ ↦ |x|^(-2:ℝ)) := by
  let r := Real.sqrt t
  let q := 2*Real.pi/r
  let d := b/r
  let p : ℝ[X] := ((hermite m).map (algebraMap ℤ ℝ)).comp (C d - C q*X)
  let A : ℂ := (-q^2/2:ℝ)
  let B : ℂ := (d*q:ℝ)-Complex.I*(2*Real.pi*a:ℝ)
  let D : ℂ := (-d^2/2:ℝ)+Complex.I*(b*a:ℝ)
  let K : ℂ := (Real.sqrt (2*Real.pi)/r:ℝ) * ((r⁻¹:ℝ):ℂ)^m * Complex.I^m
  have hr : 0<r := Real.sqrt_pos.mpr ht
  have hq : 0<q := div_pos (by positivity) hr
  have hA : A.re<0 := by
    change -(q^2)/2<0
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hq _)) (by norm_num)
  have hEq (x : ℝ) : (b-2*Real.pi*x)/r = d-q*x := by
    dsimp [d,q]
    ring
  have hp (x : ℝ) : p.eval x = (aeval ((b-2*Real.pi*x)/r) (hermite m):ℝ) := by
    simp only [p,eval_comp,eval_sub,eval_C,eval_mul,eval_X,hEq,
      Polynomial.aeval_def,eval₂_eq_eval_map]
  refine ((isBigO_polynomial_mul_gaussian p A B D hA).const_mul_left K).congr_left
    (fun x ↦ ?_)
  rw [hp,fourier_ginibreShiftedGaussianFourierInput _ _ _ _ _ ht,
    ginibreGaussianFourierMoment_eq_hermite]
  have hExp : Complex.exp (A*(x:ℂ)^2+B*(x:ℂ)+D) =
      ginibreGaussianPhase (b-2*Real.pi*x) a *
        (Real.exp (-((b-2*Real.pi*x)/r)^2/2):ℂ) := by
    simp only [ginibreGaussianPhase,Complex.ofReal_exp,← Complex.exp_add,hEq]
    congr 1
    dsimp only [A,B,D]
    push_cast
    ring
  rw [hExp]
  dsimp only [K,r]
  ac_rfl

theorem summable_norm_fourier_ginibreShiftedGaussianFourierInput (m : ℕ) (t a b : ℝ)
    (ht : 0<t) :
    Summable fun z : ℤ ↦ ‖(𝓕 (ginibreShiftedGaussianFourierInput m t a b)) (z:ℝ)‖ := by
  exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
    ((isBigO_fourier_ginibreShiftedGaussianFourierInput m t a b ht).norm_left.comp_tendsto
      Int.tendsto_coe_cofinite)

theorem tsum_ginibreGaussianMoment_poisson (m : ℕ) (t a b : ℝ) (ht : 0<t) :
    (∑' z : ℤ, ginibreShiftedGaussianFourierInput m t a b (z:ℝ)) =
      ∑' z : ℤ, ((Real.sqrt (2*Real.pi)/Real.sqrt t:ℝ):ℂ) *
        (((Real.sqrt t)⁻¹:ℝ):ℂ)^m * ginibreGaussianPhase (b-2*Real.pi*z) a *
          ginibreGaussianFourierMoment m ((b-2*Real.pi*z)/Real.sqrt t) := by
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay
    (continuous_ginibreShiftedGaussianFourierInput m t a b) (by norm_num : (1:ℝ)<2)
    (isBigO_ginibreShiftedGaussianFourierInput m t a b ht)
    (isBigO_fourier_ginibreShiftedGaussianFourierInput m t a b ht) 0
  simp only [zero_add,AddCircle.coe_zero,fourier_apply,zsmul_zero,AddCircle.toCircle_zero,
    Circle.coe_one,mul_one] at h
  rw [h]
  apply tsum_congr
  intro z
  exact fourier_ginibreShiftedGaussianFourierInput m t a b (z:ℝ) ht

end NHBandPoisson
