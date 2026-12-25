module

public import NHBandPoisson.CrossoverRankOneNormalMinor
public import NHBandPoisson.GinibreFrameJacobianPointwiseMoments

/-! The flat operator acts on the normalized rank-one normal
columns as its zero-frequency matrix, up to their cyclic variation. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem sq_norm_crossoverRectangularMatrix_le_sum {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] (A : Matrix I K ℂ) :
    ‖A‖^2 ≤ ∑ i, ∑ j, ‖A i j‖^2 := by
  let H := ∑ i, ∑ j, ‖A i j‖^2
  have hH : 0≤H := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA : ‖A‖ ≤ Real.sqrt H := by
    rw [Matrix.l2_opNorm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow,Real.sq_sqrt hH,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    change (∑ i, ‖(A *ᵥ (fun j ↦ x j)) i‖^2) ≤ H*(∑ j, ‖x j‖^2)
    simp only [Matrix.mulVec,dotProduct,H]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := norm_sum_le Finset.univ (fun j : K ↦ A i j*x j)
    simp only [norm_mul] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x j‖))
  exact (pow_le_pow_left₀ (norm_nonneg _) hA 2).trans_eq (Real.sq_sqrt hH)

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "N" => Matrix (J ⊕ J) (Unit ⊕ Unit) ℂ

theorem norm_crossoverFlatNormal_residual_le (a : ℂ) (ha : ‖a‖≤1)
    (v z : J → ℂ) (hv : (∑ i, ‖v i‖^2)≤1) (hz : (∑ i, ‖z i‖^2)≤1)
    {η : ℝ} (hη : 0≤η)
    (hv' : ∀ i, ‖v (finRotate (l+1) i)-v i‖≤η*‖v i‖)
    (hz₁ : ∀ i, ‖z (finRotate (l+1) i)-z i‖≤η*‖z i‖)
    (hz₂ : ∀ i, ‖z ((finRotate (l+1)).symm i)-z i‖≤η*‖z i‖) :
    let R := crossoverPairedNormalColumns v z
    ‖ginibreFlatAugmentedSiteEdge (l+1) a*R-R*crossoverRankOneNormalEigenvalues a‖≤η := by
  intro R
  rw [crossoverRankOneFlatNormal_residual a v z]
  let P := ginibreForwardShiftComplex (l+1)
  let D (w : J → ℂ) : Matrix J Unit ℂ := Matrix.of fun i _ ↦ w i
  let A := (a/3) • (P.transpose*D z-D z)
  let B := (-star a/3) • (P*D v-D v)
  let C := (1/9:ℂ) • ((P*D z-D z)+(P.transpose*D z-D z))
  change ‖(Matrix.fromBlocks 0 A B C : N)‖≤η
  have hP (w : J → ℂ) (i : J) : (P*D w) i ()=w (finRotate (l+1) i) := by
    change (P *ᵥ w) i=_
    rw [show P=(finRotate (l+1)).permMatrix ℂ from rfl,Matrix.permMatrix_mulVec]
    rfl
  have hPT (w : J → ℂ) (i : J) : (P.transpose*D w) i ()=w ((finRotate (l+1)).symm i) := by
    change (P.transpose *ᵥ w) i=_
    rw [show P=(finRotate (l+1)).permMatrix ℂ from rfl,Matrix.transpose_permMatrix,Matrix.permMatrix_mulVec]
    rfl
  have hA (i : J) : ‖A i ()‖≤(η/3)*‖z i‖ := by
    simp only [A,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,hPT,norm_mul,norm_div,
      Complex.norm_ofNat,D,Matrix.of_apply]
    have h := mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num)) (hz₂ i)
      (norm_nonneg _) (by norm_num : 0≤(1:ℝ)/3)
    exact h.trans_eq (by ring)
  have hB (i : J) : ‖B i ()‖≤(η/3)*‖v i‖ := by
    simp only [B,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,hP,norm_mul,norm_div,norm_neg,norm_star,
      Complex.norm_ofNat,D,Matrix.of_apply]
    have h := mul_le_mul (div_le_div_of_nonneg_right ha (by norm_num)) (hv' i)
      (norm_nonneg _) (by norm_num : 0≤(1:ℝ)/3)
    exact h.trans_eq (by ring)
  have hC (i : J) : ‖C i ()‖≤(2*η/9)*‖z i‖ := by
    simp only [C,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,hP,hPT,
      norm_mul,norm_div,norm_one,Complex.norm_ofNat,D,Matrix.of_apply]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hz₁ i) (hz₂ i)))
      (by positivity)).trans_eq ?_
    ring
  apply (sq_le_sq₀ (norm_nonneg _) hη).mp
  refine (sq_norm_crossoverRectangularMatrix_le_sum _).trans ?_
  simp only [Fintype.sum_sum_type,Fintype.sum_unique,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,zero_add,Finset.sum_add_distrib]
  change (∑ i, ‖B i ()‖^2)+((∑ i, ‖A i ()‖^2)+(∑ i, ‖C i ()‖^2)) ≤ η^2
  have hSq {f w : J → ℂ} {k : ℝ} (h : ∀ i, ‖f i‖≤k*‖w i‖) (hw : (∑ i, ‖w i‖^2)≤1) :
      (∑ i, ‖f i‖^2)≤k^2 := by
    calc
      _ ≤ ∑ i, (k*‖w i‖)^2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ = k^2*(∑ i, ‖w i‖^2) := by simp only [mul_pow,Finset.mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq (mul_one _)
  have h₁ := hSq hA hz
  have h₂ := hSq hB hv
  have h₃ := hSq hC hz
  nlinarith only [h₁,h₂,h₃,sq_nonneg η]

end NHBandPoisson
