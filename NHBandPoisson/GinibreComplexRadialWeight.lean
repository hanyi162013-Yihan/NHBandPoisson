module

public import NHBandPoisson.GinibreComplexHermitianCoordinates
public import NHBandPoisson.GinibreRadialComplexDetBound
public import NHBandPoisson.GinibreComplexBoxTranslation
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Holomorphy and positive-cone domination of the complex radial integrand. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

/-- The unnormalized radial density, with an arbitrary entire insertion. -/
def ginibreComplexRadialWeight (W : ℝ) (n : ℕ) (P : M → ℂ) (A : M) : ℂ :=
  Complex.exp (-(W : ℂ)*A.trace) * A.det^n * P A

theorem differentiable_ginibreComplexRadialWeight (W : ℝ) (n : ℕ)
    (P : M → ℂ) (hP : Differentiable ℂ P) :
    Differentiable ℂ (ginibreComplexRadialWeight W n P) := by
  have hEntry (i j : F) : Differentiable ℂ (fun A : M ↦ A i j) :=
    (differentiable_apply (𝕜 := ℂ) (F' := fun _ : F ↦ ℂ) j).comp
      (show Differentiable ℂ (fun A : M ↦ A i) from differentiable_apply i)
  have hTrace : Differentiable ℂ (fun A : M ↦ A.trace) := by
    simp only [Matrix.trace,Matrix.diag]
    exact Differentiable.fun_sum (fun i _ ↦ hEntry i i)
  have hDet : Differentiable ℂ (fun A : M ↦ A.det) := by
    simp only [Matrix.det_apply']
    apply Differentiable.fun_sum
    intro σ _
    have hp (s : Finset F) : Differentiable ℂ (fun A : M ↦ ∏ i ∈ s, A (σ i) i) := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using differentiable_const (c := (1:ℂ))
      | insert i s hi ih =>
        simp only [Finset.prod_insert hi]
        exact (hEntry (σ i) i).fun_mul ih
    exact (hp Finset.univ).const_mul _
  unfold ginibreComplexRadialWeight
  exact ((hTrace.const_mul (-(W : ℂ))).cexp.fun_mul (hDet.pow n)).fun_mul hP

theorem norm_ginibreComplexRadialWeight_add_le (W : ℝ) (hW : 0 ≤ W) (n : ℕ)
    (P : M → ℂ) (S E : M) (hS : S.PosSemidef) {b : ℝ} (hb : 0 ≤ b) (hE : ‖E‖ ≤ b) :
    ‖ginibreComplexRadialWeight W n P (S+E)‖ ≤
      Real.exp (W*(k:ℝ)*(b+(k:ℝ)^3*b)) *
        (Real.exp (-W*(S+((k:ℝ)^3*b) • (1:M)).trace.re) *
          (S+((k:ℝ)^3*b) • (1:M)).det.re^n) * ‖P (S+E)‖ := by
  let η := (k:ℝ)^3*b
  let T := S+η • (1:M)
  have hTrace : -(k:ℝ)*b ≤ E.trace.re := by
    rw [Matrix.trace,Complex.re_sum]
    calc
      _ = ∑ _i : F, -b := by simp
      _ ≤ ∑ i : F, (E i i).re := by
        apply Finset.sum_le_sum
        intro i _
        have h := (abs_le.mp (Complex.abs_re_le_norm (E i i))).1
        have hx := (Matrix.norm_entry_le_entrywise_sup_norm E (i := i) (j := i)).trans hE
        linarith
  have hTran : T.trace.re = S.trace.re + (k:ℝ)*η := by
    simp [T,Matrix.trace_add,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]
    ring
  have hExp : Real.exp (-W*(S+E).trace.re) ≤
      Real.exp (W*(k:ℝ)*(b+η))*Real.exp (-W*T.trace.re) := by
    rw [← Real.exp_add,Matrix.trace_add,Complex.add_re,hTran]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hTrace hW]
  have hDet := norm_det_ginibreRadial_complex_add_le S E hS hb hE
  change ‖(S+E).det‖ ≤ T.det.re at hDet
  calc
    _ = Real.exp (-W*(S+E).trace.re)*‖(S+E).det‖^n*‖P (S+E)‖ := by
      simp [ginibreComplexRadialWeight,norm_pow,Complex.norm_exp,Complex.mul_re]
    _ ≤ _ := by
      change _ ≤ Real.exp (W*(k:ℝ)*(b+η))*(Real.exp (-W*T.trace.re)*T.det.re^n)*‖P (S+E)‖
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hExp (pow_le_pow_left₀ (norm_nonneg _) hDet n)
          (pow_nonneg (norm_nonneg _) _) (by positivity)) (norm_nonneg _)

end NHBandPoisson
