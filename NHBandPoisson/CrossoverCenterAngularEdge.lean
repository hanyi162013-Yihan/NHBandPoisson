module

public import NHBandPoisson.CrossoverIndependentEdgeGauge
public import NHBandPoisson.GinibreMatrixExponentialTaylor
import Mathlib.Tactic.Ring

/-! At the center and flat positive frame, the angular increment
affects only the diagonal and forward blocks in the edge rows. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker Fin.CommRing Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F × F) (F × F) ℂ

def crossoverCenterAngularEdgePerturbation (Z : J → M) :
    Matrix ((J ⊕ J) × (F × F)) ((J ⊕ J) × (F × F)) ℂ :=
  ginibreShiftedBlockPerturbation false false 0 (fun i ↦ (2/9:ℂ) • ((1:M) ⊗ₖ Z i)) +
  ginibreShiftedBlockPerturbation false false 1 (fun i ↦ (1/9:ℂ) • ((1:M) ⊗ₖ Z i))

private theorem crossoverLocalGaugedAugmented_one_center :
    (crossoverLocalGaugedAugmented (k:=k) (l:=l) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 1) 0).submatrix (ginibreRingAugmentedTensorEquiv l k)
        (ginibreRingAugmentedTensorEquiv l k) =
      ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P) := by
  have hV : (fun i : J ↦ ginibreRingRelativeUnitary
      (fun _ : J ↦ (1:ComplexUnitary F)) i (finRotate (l+1) i)) = (fun _ ↦ 1) := by
    funext i
    change (1:M) * (1:M)ᴴ = 1
    simp
  let e := ginibreRingAugmentedTensorEquiv l k
  let A (V : J → M) := (crossoverLocalGaugedAugmented
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) V 0).submatrix e e
  refine (congrArg A hV.symm).trans ?_
  unfold A
  rw [crossoverLocalGaugedAugmented_eq]
  simpa using ginibreRingGaugedAugmented_flat (l:=l) (k:=k) 0 (1:ComplexUnitary F)

theorem crossoverLocalGaugedAugmented_center_flat_positive_sub (V : J → M) :
    let e := ginibreRingAugmentedTensorEquiv l k
    (crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) V 0).submatrix e e -
      ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:P) =
      crossoverCenterAngularEdgePerturbation (fun i ↦ V i-1) := by
  intro e
  rw [← crossoverLocalGaugedAugmented_one_center (k:=k) (l:=l)]
  have hLabel (s : Bool) (i : J) (c d : F) :
      e (ginibreSiteEdgeLabel s i,(c,d)) = (if s then Sum.inl (i,(c,d)) else Sum.inr (i,(c,d))) := by
    cases s <;> rfl
  have hEntry (s t : Bool) (i j : J) (c d f g : F) :
      ((crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) V 0).submatrix e e -
        (crossoverLocalGaugedAugmented (k:=k) (l:=l) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ ↦ 1) 0).submatrix e e)
          (ginibreSiteEdgeLabel s i,(c,d)) (ginibreSiteEdgeLabel t j,(f,g)) =
        crossoverCenterAngularEdgePerturbation (fun i ↦ V i-1)
          (ginibreSiteEdgeLabel s i,(c,d)) (ginibreSiteEdgeLabel t j,(f,g)) := by
    simp only [Matrix.sub_apply, Matrix.submatrix_apply, hLabel,
      crossoverCenterAngularEdgePerturbation, Matrix.add_apply,
      ginibreShiftedBlockPerturbation_apply_labels]
    cases s <;> cases t <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, false_and,
        ite_true, ite_false, crossoverLocalGaugedAugmented, star_zero, neg_zero,
        zero_mul, sub_self, add_zero]
    unfold crossoverLocalGaugedEdgeMatrix
    simp only [ginibreLocalSpecialEdgeCovariance_flat, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      ← finRotate_apply, Matrix.kronecker_apply, Matrix.smul_apply,
      Matrix.sub_apply, smul_eq_mul, show i=j ↔ j=i from eq_comm]
    split_ifs <;> ring
  ext ⟨i,c,d⟩ ⟨j,f,g⟩
  rcases i with i|i <;> rcases j with j|j
  · exact hEntry true true i j c d f g
  · exact hEntry true false i j c d f g
  · exact hEntry false true i j c d f g
  · exact hEntry false false i j c d f g

/-- Matrix Taylor bound for the adjoint phase on each forward edge. -/
theorem ginibreCenterAngularPhase_sub_quadratic_le (hk : 0 < k) (Y : M)
    (hY : ginibreMatrixOperatorNorm Y ≤ 1) :
    ginibreMatrixOperatorNorm (ginibreMatrixExponential ((-Complex.I) • Y) -
      (1 + (-Complex.I) • Y - (1/2:ℝ) • Y^2)) ≤
      (Real.exp 1 + 1/6) * ginibreMatrixOperatorNorm Y^3 := by
  let : Nonempty F := ⟨⟨0,hk⟩⟩
  let X : M := (-Complex.I) • Y
  have hX : ginibreMatrixOperatorNorm X = ginibreMatrixOperatorNorm Y := by
    simp only [X, ginibreMatrixOperatorNorm, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hs : X^2 = -(Y^2) := by
    unfold X
    rw [smul_pow, neg_sq, Complex.I_sq, neg_one_smul]
  have hJet : 1+X+(1/2:ℝ) • X^2 = 1 + (-Complex.I) • Y - (1/2:ℝ) • Y^2 := by
    rw [hs, smul_neg, sub_eq_add_neg]
  have h₁ := ginibreMatrixExponential_cubic_bound hk X (hX.trans_le hY)
  have h₂ : ginibreMatrixOperatorNorm ((1/6:ℝ) • X^3) ≤
      (1/6:ℝ)*ginibreMatrixOperatorNorm X^3 := by
    unfold ginibreMatrixOperatorNorm
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1/6:ℝ))]
    exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by norm_num)
  rw [← hJet]
  change ginibreMatrixOperatorNorm (ginibreMatrixExponential X -
    (1+X+(1/2:ℝ) • X^2)) ≤ _
  let P₀ := 1+X+(1/2:ℝ) • X^2
  let C := (1/6:ℝ) • X^3
  rw [show ginibreMatrixExponential X-P₀=(ginibreMatrixExponential X-(P₀+C))+C by abel]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [hX, pow_succ, add_mul]
  have hNorm : 0 ≤ ginibreMatrixOperatorNorm Y := norm_nonneg Y
  have hPow : ginibreMatrixOperatorNorm Y^3 * ginibreMatrixOperatorNorm Y ≤
      ginibreMatrixOperatorNorm Y^3 := mul_le_of_le_one_right (pow_nonneg hNorm _) hY
  exact add_le_add (mul_le_mul_of_nonneg_left hPow (Real.exp_nonneg 1)) le_rfl

end NHBandPoisson
