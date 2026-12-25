module

public import NHBandPoisson.CrossoverArcAmplitudeMean
public import NHBandPoisson.GinibreCompressionReindex

/-! Compressing the microscopic mean residual by the two amplitude
complements preserves its width-dependent Hilbert–Schmidt bound. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem arcSumSq_mul_le {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] (A : Matrix X Y ℂ) (B : Matrix Y Z ℂ) :
    (∑ j : Z,∑ i : X,‖(A*B) i j‖^2)≤‖A‖^2*(∑ j : Z,∑ i : Y,‖B i j‖^2) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x : EuclideanSpace ℂ Y := (EuclideanSpace.equiv Y ℂ).symm (B.col j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A x) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

private theorem arcSumSq_adj {X Y : Type*} [Fintype X] [Fintype Y] (A : Matrix X Y ℂ) :
    (∑ i : X,∑ j : Y,‖Aᴴ j i‖^2)=(∑ j : Y,∑ i : X,‖A i j‖^2) := by
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj]
  exact Finset.sum_comm

private theorem ginibreComplexFrobeniusSq_compress_le {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Nonempty Y]
    (L H : Matrix X Y ℂ) (R : Matrix X X ℂ) (hL : Lᴴ*L=1) (hH : Hᴴ*H=1) :
    ginibreComplexFrobeniusSq (Lᴴ*R*H)≤ginibreComplexFrobeniusSq R := by
  have hOne (V : Matrix X Y ℂ) (hV : Vᴴ*V=1) : ‖Vᴴ‖^2=1 := by
    rw [Matrix.l2_opNorm_conjTranspose,pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self,hV,norm_one]
  have h₁ := arcSumSq_mul_le Hᴴ (Lᴴ*R)ᴴ
  rw [hOne H hH,one_mul,← Matrix.conjTranspose_mul,arcSumSq_adj,arcSumSq_adj] at h₁
  have h₂ := arcSumSq_mul_le Lᴴ R
  rw [hOne L hL,one_mul] at h₂
  exact h₁.trans h₂

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "K" => Fin 1
local notation "I" => J × K
local notation "P" => Fin l

private theorem arcAmplitudeComplementGram (Q : Matrix I K ℂ) (L : Matrix I P ℂ)
    (h : (Matrix.fromCols Q L)ᴴ*Matrix.fromCols Q L=1) : Lᴴ*L=1 := by
  ext i j
  have hh := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  simpa only [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols,
    Matrix.fromBlocks_apply₂₂,Matrix.one_apply,Sum.inr.injEq] using hh

theorem ginibreComplexFrobeniusSq_crossoverArcProjectedBaseResidual_le_width
    (Q Q₀ : Matrix I K ℂ) (L H : Matrix I P ℂ)
    (hL : (Matrix.fromCols Q₀ L)ᴴ*Matrix.fromCols Q₀ L=1)
    (hH : (Matrix.fromCols Q H)ᴴ*Matrix.fromCols Q H=1)
    (hq : ∀ j,Q (j,0) 0≠0) (a z : J→ℂ) (ε : ℂ) {W B : ℝ} (hW : 0<W)
    (hε : W*(l+1:ℝ)*‖ε‖^2=1) (hB : ∀ i,‖a i‖≤B) :
    let D := ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
      Q L H (fun i ↦ crossoverRankOneScalarMatrix (ε*a i)) (Matrix.diagonal (fun i : I ↦ z i.1))
    let S := Lᴴ*Matrix.diagonal (fun i : I ↦ z i.1-ε*a i.1)*H
    ginibreComplexFrobeniusSq (D+S)≤4*B^2/W := by
  intro D S
  let q (j : J) := Q (j,0) 0
  let A := crossoverArcAmplitudeMeanKernel q
  let e : I≃J := Equiv.prodUnique J K
  let R := Matrix.diagonal (fun i : J ↦ ε*a i)*(A-1)
  have hR : R.submatrix e e=
      Matrix.diagonal (fun i : I ↦ ε*a i.1)*((A.submatrix e e)-1) := by
    unfold R
    rw [← Matrix.submatrix_mul_equiv _ _ e e e,Matrix.submatrix_diagonal_equiv]
    change _*((A.submatrix e e)-(1:Matrix J J ℂ).submatrix e e)=_
    rw [Matrix.submatrix_one_equiv]
    rfl
  have hNorm : ginibreComplexFrobeniusSq (R.submatrix e e)≤4*B^2/W := by
    rw [ginibreComplexFrobeniusSq_submatrix_equiv]
    exact ginibreComplexFrobeniusSq_crossoverArcMeanBaseResidual_le_width q a hq ε hW hε hB
  have hDS : D+S=Lᴴ*(R.submatrix e e)*H := by
    have h := ginibreSpatialProjectedRankOneMean_eq_base_sub_source Q hq L H (fun i ↦ ε*a i) z
    change D=_-S at h
    rw [h,sub_add_cancel,hR]
    rfl
  rw [hDS]
  by_cases hl : l=0
  · subst l
    simpa [ginibreComplexFrobeniusSq] using (show 0≤4*B^2/W by positivity)
  · let _ : Nonempty P := ⟨⟨0,Nat.pos_of_ne_zero hl⟩⟩
    exact (ginibreComplexFrobeniusSq_compress_le L H _
      (arcAmplitudeComplementGram Q₀ L hL) (arcAmplitudeComplementGram Q H hH)).trans hNorm

end NHBandPoisson
