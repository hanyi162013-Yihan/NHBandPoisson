module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The Schur norm test for the finite real Jacobian matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

private theorem sq_sum_mul_le_ginibreSchurRow (a b : J → ℝ) :
    (∑ j, a j*b j)^2 ≤ (∑ j, |a j|)*(∑ j, |a j| *(b j)^2) := by
  let f (j : J) := Real.sqrt |a j|
  let g (j : J) := Real.sqrt |a j| *|b j|
  have hF (j : J) : (f j)^2=|a j| := Real.sq_sqrt (abs_nonneg _)
  have hG (j : J) : (g j)^2=|a j| *(b j)^2 := by
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (abs_nonneg _),sq_abs]
  have hFG (j : J) : f j*g j=|a j*b j| := by
    change f j*(f j*|b j|)=_
    rw [← mul_assoc,← pow_two,hF,abs_mul]
  have h0 : |∑ j, a j*b j|≤∑ j, |a j*b j| := Finset.abs_sum_le_sum_abs _ _
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp only [hF,hG,hFG] at h
  rw [← sq_abs (∑ j, a j*b j)]
  exact (pow_le_pow_left₀ (abs_nonneg _) h0 _).trans h

theorem l2_norm_le_ginibreSchurTest [DecidableEq J] (A : Matrix J J ℝ) {C : ℝ} (hC : 0≤C)
    (hRows : ∀ i, (∑ j, |A i j|)≤C) (hCols : ∀ j, (∑ i, |A i j|)≤C) :
    ‖A‖≤C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply (Matrix.toEuclideanCLM (n:=J) (𝕜:=ℝ) A).opNorm_le_bound hC
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Matrix.ofLp_toEuclideanCLM]
  change (∑ i, (∑ j, A i j*(WithLp.ofLp v) j)^2) ≤ C^2*∑ j, ((WithLp.ofLp v) j)^2
  let b : J → ℝ := WithLp.ofLp v
  have hV (i : J) : (∑ j, A i j*b j)^2 ≤ C*∑ j, |A i j| *(b j)^2 :=
    (sq_sum_mul_le_ginibreSchurRow (fun j ↦ A i j) b).trans
      (mul_le_mul_of_nonneg_right (hRows i)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc
    _ ≤ ∑ i, C*∑ j, |A i j| *(b j)^2 := Finset.sum_le_sum fun i _ ↦ hV i
    _ = C*∑ j, (∑ i, |A i j|)*(b j)^2 := by
      rw [← Finset.mul_sum]
      apply congrArg (fun t : ℝ ↦ C*t)
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ C*∑ j, C*(b j)^2 := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hCols j) (sq_nonneg _)) hC
    _ = _ := by rw [← Finset.mul_sum,← mul_assoc,← pow_two]

theorem abs_entry_le_l2_norm_ginibreJacobian [DecidableEq J] (A : Matrix J J ℝ) (i j : J) :
    |A i j|≤‖A‖ := by
  let v := EuclideanSpace.single j (1:ℝ)
  let T : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ J :=
    Matrix.toEuclideanCLM (n:=J) (𝕜:=ℝ) A
  have hv : ‖v‖=1 := (EuclideanSpace.orthonormal_single (𝕜:=ℝ) (ι:=J)).norm_eq_one j
  have h := T.le_opNorm v
  rw [hv,mul_one,show ‖T‖=‖A‖ from Matrix.l2_opNorm_toEuclideanCLM A] at h
  refine (show |A i j|≤‖T v‖ from ?_).trans h
  apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs,EuclideanSpace.real_norm_sq_eq]
  have hEntry : (WithLp.ofLp (T v)) i = A i j := by
    dsimp only [T,v]
    rw [Matrix.ofLp_toEuclideanCLM]
    change (A *ᵥ (Pi.single j (1:ℝ) : J → ℝ)) i = A i j
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← hEntry]
  exact Finset.single_le_sum (fun t _ ↦ sq_nonneg ((WithLp.ofLp (T v)) t)) (Finset.mem_univ i)

end NHBandPoisson
