module

public import NHBandPoisson.GinibreSpecialDeterminantBounds
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! A Hilbert–Schmidt bound for weighted combinations of the positive complementary covariances. -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate BigOperators

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
local notation "M" => Matrix I I ℂ

omit [Fintype J] in
theorem trace_mul_nonneg_of_posSemidef_ginibre (A B : M)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  let C := CFC.sqrt A
  have hC : Cᴴ = C := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hSq : C*C = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hP := hB.conjTranspose_mul_mul_same C
  rw [hC] at hP
  have h : (C*B*C).trace = (A*B).trace := by
    rw [Matrix.trace_mul_comm (C*B) C,← Matrix.mul_assoc,hSq]
  exact h ▸ hP.trace_nonneg

omit [Fintype J] in
theorem trace_sq_re_le_card_of_posSemidef_contraction (A : M)
    (hA : A.PosSemidef) (hC : ((1:M)-A).PosSemidef) :
    (A*A).trace.re ≤ (Fintype.card I : ℝ) := by
  have h₁ := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef_ginibre A (1-A) hA hC)).1
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,Complex.sub_re] at h₁
  have h₂ := (Complex.nonneg_iff.mp hC.trace_nonneg).1
  rw [Matrix.trace_sub,Matrix.trace_one,Complex.sub_re,Complex.natCast_re] at h₂
  linarith

set_option maxHeartbeats 3000000 in
/-- A positive covariance sum bounded by the identity gives a dimension-linear
bound on the squared Hilbert–Schmidt norm of any scalar-weighted combination. -/
theorem trace_re_weightedCovariance_adjoint_mul_le (E : J → M)
    (hE : ∀ i, (E i).PosSemidef)
    (hSum : ((1:M)-∑ i, E i).PosSemidef)
    (c : J → ℂ) (b : ℝ) (hb : 0 ≤ b) (hc : ∀ i, ‖c i‖ ≤ b) :
    let D := ∑ i, c i • E i
    (Dᴴ*D).trace.re ≤ (Fintype.card I : ℝ)*b^2 := by
  let S : M := ∑ i, E i
  let D : M := ∑ i, c i • E i
  have hS : S.PosSemidef := Matrix.posSemidef_sum _ fun i _ ↦ hE i
  have hEntry (i j : J) : 0 ≤ (E i*E j).trace :=
    trace_mul_nonneg_of_posSemidef_ginibre _ _ (hE i) (hE j)
  have hExpansion : (Dᴴ*D).trace.re =
      ∑ i, ∑ j, (conj (c i)*c j).re * (E i*E j).trace.re := by
    unfold D
    simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
      (fun i ↦ (hE i).isHermitian.eq),Matrix.sum_mul,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
      Complex.star_def,smul_eq_mul,Finset.mul_sum,Complex.re_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,mul_comm (c j)]
    simp only [Complex.mul_re,((Complex.nonneg_iff.mp (hEntry i j)).2).symm,mul_zero,sub_zero]
  have hScalar (i j : J) : (conj (c i)*c j).re ≤ b^2 := by
    calc
      _ ≤ ‖conj (c i)*c j‖ := Complex.re_le_norm _
      _ = ‖c i‖*‖c j‖ := by rw [norm_mul,Complex.norm_conj]
      _ ≤ b*b := mul_le_mul (hc i) (hc j) (norm_nonneg _) hb
      _ = b^2 := by ring
  have hTotal : (S*S).trace.re = ∑ i, ∑ j, (E i*E j).trace.re := by
    simp only [S,Matrix.sum_mul,Matrix.mul_sum,Matrix.trace_sum,Complex.re_sum]
    exact Finset.sum_comm
  change (Dᴴ*D).trace.re ≤ _
  calc
    _ = _ := hExpansion
    _ ≤ ∑ i, ∑ j, b^2*(E i*E j).trace.re := by
      exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hScalar i j) ((Complex.nonneg_iff.mp (hEntry i j)).1)
    _ = b^2 * (S*S).trace.re := by rw [hTotal]; simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm (Fintype.card I:ℝ)]
      exact mul_le_mul_of_nonneg_left (trace_sq_re_le_card_of_posSemidef_contraction S hS hSum)
        (sq_nonneg _)

end NHBandPoisson
