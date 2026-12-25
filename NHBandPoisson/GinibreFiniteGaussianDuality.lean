module

public import NHBandPoisson.GinibreDualityFlavorMatrices

/-! The finite Gaussian determinant identity in Equation (10.2). -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped NNReal ComplexConjugate BigOperators

namespace NHBandPoisson

variable {S I J : Type*} [Fintype S] [Fintype I] [Fintype J] {m k : ℕ}
local notation "M" => Matrix (Fin m) (Fin m) ℂ
local notation "Z" => Fin k → ℂ
local notation "V" => Fin m → ℂ
local notation "P" => S × (I × J)
local notation "Q" => S × (Fin k × Fin k)

private theorem sum_two_flavor_indicators (a b : Fin k) (x y : ℂ) :
    (∑ j : Fin k, (if a = j then x else 0) * (if b = j then y else 0)) =
      if a = b then x*y else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · simp [h]
    · have h' : b ≠ a := Ne.symm h
      simp only [ite_eq_right h,ite_eq_right h',mul_zero]
  · intro j _ hj
    simp [hj.symm]
  · simp

set_option maxHeartbeats 1800000 in
theorem ginibreDualityPrimalChannels_eq (D : M) (z : Z)
    (u : S → I → V) (v : S → J → V) (g : P → ℂ) :
    let e := ginibreDualityFlavorEquiv m k
    gaussianAffineMatrix ((ginibreDualityFlavorDiagonal D z).submatrix e e)
      (gaussianPrimalFirstChannel (ginibreDualityFirstRow u) (ginibreDualitySecondCol v))
      (gaussianPrimalSecondChannel (ginibreDualitySecondRow v) (ginibreDualityFirstCol u)) g =
    (ginibreDualityFlavorDiagonal (D+ginibreDualitySpatialNoise u v g) z).submatrix e e := by
  intro e
  simp only [e]
  ext i j
  rcases hi : ginibreDualityFlavorEquiv m k i with p|p <;>
    rcases hj : ginibreDualityFlavorEquiv m k j with q|q
  all_goals
    simp only [gaussianAffineMatrix,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      gaussianPrimalFirstChannel,gaussianPrimalSecondChannel,ginibreDualityFirstRow,ginibreDualityFirstCol,
      ginibreDualitySecondRow,ginibreDualitySecondCol,Matrix.vecMulVec_apply,Matrix.submatrix_apply,
      Function.comp_apply, ginibreDualityFlavorDiagonal,hi,hj,ginibreDualityFlavorLeft,ginibreDualityFlavorRight,
      Sum.elim_inl,Sum.elim_inr,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,mul_zero,
      Finset.sum_const_zero,add_zero,ginibreDualityFlavorVector,sum_two_flavor_indicators,
      Matrix.blockDiagonal_apply,ginibreDualitySpatialNoise,Matrix.sub_apply,Matrix.conjTranspose_apply,
      Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  · by_cases h : p.2 = q.2
    · simp only [h,ite_true,mul_neg,Finset.sum_neg_distrib]
      ring
    · simp [h]
  · by_cases h : p.2 = q.2
    · simp only [h,ite_true,mul_neg,zero_add,Complex.star_def,map_sub,map_add,map_sum,map_mul,
        Complex.conj_conj,Finset.sum_neg_distrib]
      have hSum : (∑ x : P, conj (g x) * (v x.1 x.2.2 p.1*conj (u x.1 x.2.1 q.1))) =
          ∑ x : P, conj (g x) * (conj (u x.1 x.2.1 q.1)*v x.1 x.2.2 p.1) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hSum]
      ring
    · simp [h]

private theorem sum_two_flavor_coefficient (a b : Fin k) (x y : ℂ) (q : Fin k → Fin k → ℂ) :
    (∑ i : Fin k, ∑ j : Fin k, q i j *
      ((if a = i then x else 0) * (if b = j then y else 0))) = q a b*(x*y) := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj.symm]
    · simp
  · intro i _ hi; simp [hi.symm]
  · simp

private theorem sum_three_rotate {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → ℂ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

set_option maxHeartbeats 1800000 in
theorem ginibreDualityDualChannels_eq (D : M) (z : Z)
    (u : S → I → V) (v : S → J → V) (q : Q → ℂ) :
    let e := ginibreDualityFlavorEquiv m k
    gaussianAffineMatrix ((ginibreDualityFlavorDiagonal D z).submatrix e e)
      (gaussianDualFirstChannel (ginibreDualityFirstRow u) (ginibreDualityFirstCol u))
      (gaussianDualSecondChannel (ginibreDualitySecondRow v) (ginibreDualitySecondCol v)) q =
    (ginibreDualityFlavorMatrix D z u v q).submatrix e e := by
  intro e
  simp only [e]
  ext i j
  rcases hi : ginibreDualityFlavorEquiv m k i with p|p <;>
    rcases hj : ginibreDualityFlavorEquiv m k j with r|r
  all_goals
    simp only [gaussianAffineMatrix,Matrix.add_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      gaussianDualFirstChannel,gaussianDualSecondChannel,ginibreDualityFirstRow,ginibreDualityFirstCol,
      ginibreDualitySecondRow,ginibreDualitySecondCol,Matrix.vecMulVec_apply,Matrix.submatrix_apply,
      Function.comp_apply,ginibreDualityFlavorDiagonal,ginibreDualityFlavorMatrix,
      ginibreDualityFlavorCovarianceMatrix,hi,hj,
      ginibreDualityFlavorLeft,ginibreDualityFlavorRight,Sum.elim_inl,Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply,Matrix.neg_apply,zero_mul,mul_zero,Finset.sum_const_zero,neg_zero,add_zero,zero_add,
      ginibreDualityFlavorVector,Matrix.of_apply,ginibreDualityGram,Matrix.sum_apply,Matrix.vecMulVec_apply]
  · simp only [Fintype.sum_prod_type,Finset.mul_sum]
    let F (s : S) (a b : Fin k) (i : I) :=
      q (s,(a,b))*((if p.2 = a then u s i p.1 else 0)*(if r.2 = b then -conj (u s i r.1) else 0))
    change (∑ s, ∑ a, ∑ b, ∑ i, F s a b i) =
      -(∑ s : S, (∑ i : I, u s i p.1*conj (u s i r.1))*q (s,(p.2,r.2)))
    simp_rw [sum_three_rotate (F _)]
    unfold F
    simp_rw [sum_two_flavor_coefficient,mul_neg,Finset.sum_neg_distrib,← Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_comm]
  · simp only [Fintype.sum_prod_type,mul_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    let F (s : S) (a b : Fin k) (j : J) :=
      conj (q (s,(a,b)))*((if p.2 = b then v s j p.1 else 0)*(if r.2 = a then -conj (v s j r.1) else 0))
    have hRotate (s : S) : (∑ a, ∑ b, ∑ j, F s a b j) = ∑ j, ∑ b, ∑ a, F s a b j := by
      rw [sum_three_rotate]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    change (∑ s, ∑ a, ∑ b, ∑ j, -F s a b j) =
      ∑ s : S, (∑ j : J, v s j p.1*conj (v s j r.1))*conj (q (s,(r.2,p.2)))
    simp_rw [Finset.sum_neg_distrib,hRotate]
    unfold F
    simp_rw [sum_two_flavor_coefficient,mul_neg,Finset.sum_neg_distrib,neg_neg,← Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_comm]

/-- Equation (10.2) for a finite family of spatial rank-one Gaussian channels. -/
theorem integral_ginibreFiniteGaussianDuality (D : M) (z : Z)
    (σ : S → ℝ≥0) (u : S → I → V) (v : S → J → V) :
    (∫ g : P → ℂ, (((∏ a : Fin k,
      ‖(D+ginibreDualitySpatialNoise u v g - z a • (1:M)).det‖^2):ℝ):ℂ)
      ∂Measure.pi (fun p : P ↦ circularGaussian (σ p.1))) =
    ∫ q : Q → ℂ, (ginibreDualityFlavorMatrix D z u v q).det
      ∂Measure.pi (fun p : Q ↦ circularGaussian (σ p.1)) := by
  let e := ginibreDualityFlavorEquiv m k
  have h := integral_gaussianRankOneDeterminantDuality
    ((ginibreDualityFlavorDiagonal D z).submatrix e e) σ
    (ginibreDualityFirstRow u) (ginibreDualitySecondCol v)
    (ginibreDualitySecondRow v) (ginibreDualityFirstCol u)
  have hP (g : P → ℂ) :
      (gaussianAffineMatrix ((ginibreDualityFlavorDiagonal D z).submatrix e e)
        (gaussianPrimalFirstChannel (ginibreDualityFirstRow u) (ginibreDualitySecondCol v))
        (gaussianPrimalSecondChannel (ginibreDualitySecondRow v) (ginibreDualityFirstCol u)) g).det =
        ((∏ a : Fin k, ‖(D+ginibreDualitySpatialNoise u v g - z a • (1:M)).det‖^2 : ℝ):ℂ) := by
    rw [ginibreDualityPrimalChannels_eq D z u v g,Matrix.det_submatrix_equiv_self,
      det_ginibreDualityFlavorDiagonal]
  have hQ (q : Q → ℂ) :
      (gaussianAffineMatrix ((ginibreDualityFlavorDiagonal D z).submatrix e e)
        (gaussianDualFirstChannel (ginibreDualityFirstRow u) (ginibreDualityFirstCol u))
        (gaussianDualSecondChannel (ginibreDualitySecondRow v) (ginibreDualitySecondCol v)) q).det =
        (ginibreDualityFlavorMatrix D z u v q).det := by
    rw [ginibreDualityDualChannels_eq D z u v q,Matrix.det_submatrix_equiv_self]
  simp_rw [hP,hQ] at h
  exact h

end NHBandPoisson
