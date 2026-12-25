module

public import NHBandPoisson.CrossoverRankOneBorderedSpatialCancellation

/-! Compressing against the localized output normal leaves the input
gradient and its Jacobian unchanged. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {K N : Type*} [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
local notation "I" => K⊕N
local notation "M" => Matrix I I ℂ

def crossoverSpecialSiteOutputCompressed (B Θ Λ D Z : M) (a : ℂ)
    (Q L : Matrix I K ℂ) : Matrix (K⊕K) (K⊕K) ℂ :=
  let T := a • (Lᴴ*(Θ*D)*Q)+Lᴴ*Z*Q
  Matrix.fromBlocks (Lᴴ*B*L) T (-Tᴴ) (Qᴴ*(Dᴴ*Λ*D)*Q)

set_option maxHeartbeats 1800000 in
theorem det_crossoverSpecialSiteOutputCompressed_eq_matchedBordered
    (B Θ Λ D C Z : M) (a : ℂ) (Q L Y : Matrix I K ℂ) (P H W : Matrix I N ℂ)
    (hQ : Matrix.fromCols Q P∈Matrix.unitaryGroup I ℂ)
    (hL : Matrix.fromCols L H∈Matrix.unitaryGroup I ℂ)
    (hY : Matrix.fromCols Y W∈Matrix.unitaryGroup I ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hInv : (Yᴴ*D*Q)⁻¹=Qᴴ*C*Y)
    (hS : IsUnit (Yᴴ*D*Q).det) (hMatch : Lᴴ*Z*P=0) :
    let S := Yᴴ*D*Q
    let G := Matrix.fromBlocks H 0 0 W
    let A := Matrix.fromBlocks B (a • Θ) ((-star a) • Θᴴ) Λ+
      ginibreResidualOffDiagonal (Z*C)
    (crossoverSpecialSiteOutputCompressed B Θ Λ D Z a Q L).det =
      (‖S.det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (N⊕N)*
        (Matrix.fromBlocks A G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det) := by
  intro S G A
  let F := Matrix.fromBlocks L 0 0 Y
  let T := a • (Lᴴ*Θ*Y)+Lᴴ*(Z*C)*Y
  have hProj : Q*Qᴴ+P*Pᴴ=1 := by
    have h := Unitary.mul_star_self_of_mem hQ
    change Matrix.fromCols Q P*(Matrix.fromCols Q P)ᴴ=1 at h
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows] at h
  have hQProj : (Lᴴ*Z*Q)*Qᴴ=Lᴴ*Z := by
    rw [Matrix.mul_assoc (Lᴴ*Z) Q Qᴴ, eq_sub_of_add_eq hProj,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hMatch, Matrix.zero_mul, sub_zero]
  have hCS : Lᴴ*(Z*C)*Y*S=Lᴴ*Z*Q := by
    have h : Lᴴ*(Z*C)*Y=(Lᴴ*Z*Q)*(Qᴴ*C*Y) := by
      calc
        _ = (Lᴴ*Z)*(C*Y) := by simp only [Matrix.mul_assoc]
        _ = ((Lᴴ*Z*Q)*Qᴴ)*(C*Y) := congrArg (fun E : Matrix K I ℂ ↦ E*(C*Y)) hQProj.symm
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [h, ← hInv, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
  have hTop : T*S=a • (Lᴴ*(Θ*D)*Q)+Lᴴ*Z*Q := by
    unfold T
    rw [Matrix.add_mul, Matrix.smul_mul, hCS]
    congr 2
    calc
      _ = Lᴴ*Θ*(Y*S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hRan]; simp only [Matrix.mul_assoc]
  have hAdj : Qᴴ*Dᴴ=Sᴴ*Yᴴ := by
    rw [← Matrix.conjTranspose_mul D Q, ← Matrix.conjTranspose_mul Y S]
    exact congrArg Matrix.conjTranspose hRan
  have hDiag : Sᴴ*(Yᴴ*Λ*Y)*S=Qᴴ*(Dᴴ*Λ*D)*Q := by
    calc
      _ = (Sᴴ*Yᴴ)*Λ*(Y*S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hAdj,← hRan]; simp only [Matrix.mul_assoc]
  have hB := (det_crossoverPairedNormalBorder_compression A L Y H W hL hY).2
  have hBlocks : Fᴴ*A*F=Matrix.fromBlocks (Lᴴ*B*L) T (-Tᴴ) (Yᴴ*Λ*Y) := by
    unfold F A T
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, ginibreResidualOffDiagonal,
      Matrix.fromBlocks_add, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, neg_add_rev,
      neg_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, smul_zero, neg_zero, add_comm]
  change (Fᴴ*A*F).det=_ at hB
  rw [hBlocks] at hB
  have h := det_ginibreEdgeCongruence (Lᴴ*B*L) T (-Tᴴ) (Yᴴ*Λ*Y) S
  have hBot : Sᴴ*(-Tᴴ)=-(T*S)ᴴ := by rw [Matrix.mul_neg, Matrix.conjTranspose_mul T S]
  rw [hBot, hDiag, hTop] at h
  exact h.trans (congrArg ((‖S.det‖^2:ℝ) • ·) hB)

theorem det_crossoverBordered_firstNormal_smul
    (A : Matrix (I⊕I) (I⊕I) ℂ) (H W : Matrix I N ℂ) (c : ℂ) :
    let G := Matrix.fromBlocks H 0 0 W
    let G' := Matrix.fromBlocks (c • H) 0 0 W
    (Matrix.fromBlocks A G' G'ᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det =
      (‖c‖^(2*Fintype.card N):ℝ) •
        (Matrix.fromBlocks A G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det := by
  intro G G'
  let S := Matrix.fromBlocks (c • (1:Matrix N N ℂ)) 0 0 (1:Matrix N N ℂ)
  have hG : G*S=G' := by
    simp [G, G', S, Matrix.fromBlocks_multiply, Matrix.mul_smul]
  have hC : Sᴴ*Gᴴ=G'ᴴ := by
    rw [← Matrix.conjTranspose_mul G S, hG]
  have hDet : S.det=c^(Fintype.card N) := by
    simp [S]
  have h := det_ginibreEdgeCongruence A G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ) S
  rw [hG, hC, Matrix.mul_zero, Matrix.zero_mul, hDet, norm_pow, ← pow_mul] at h
  rw [Nat.mul_comm]
  exact h

set_option maxHeartbeats 1400000 in
theorem det_crossoverSpecialSiteOutputCompressed_scaledMatchedBorder
    (B Θ Λ D C : M) (a z c : ℂ) (h : I→ℂ)
    (Q L Y : Matrix I K ℂ) (P H W : Matrix I N ℂ)
    (hQ : Matrix.fromCols Q P∈Matrix.unitaryGroup I ℂ)
    (hL : Matrix.fromCols L H∈Matrix.unitaryGroup I ℂ)
    (hY : Matrix.fromCols Y W∈Matrix.unitaryGroup I ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hInv : (Yᴴ*D*Q)⁻¹=Qᴴ*C*Y)
    (hS : IsUnit (Yᴴ*D*Q).det) (hH : Matrix.diagonal h*P=c • H) :
    let Z := z • Matrix.diagonal h
    let A := Matrix.fromBlocks B (a • Θ) ((-star a) • Θᴴ) Λ+
      ginibreResidualOffDiagonal (Z*C)
    let G := Matrix.fromBlocks (Matrix.diagonal h*P) 0 0 W
    (‖c‖^(2*Fintype.card N):ℝ) • (crossoverSpecialSiteOutputCompressed B Θ Λ D Z a Q L).det =
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (N⊕N)*
        (Matrix.fromBlocks A G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det) := by
  intro Z A G
  have hOrth : Lᴴ*H=0 := by
    have hG := Unitary.star_mul_self_of_mem hL
    change (Matrix.fromCols L H)ᴴ*Matrix.fromCols L H=1 at hG
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromRows_mul_fromCols] at hG
    simpa only [Matrix.toBlocks_fromBlocks₁₂, ← Matrix.fromBlocks_one] using
      congrArg Matrix.toBlocks₁₂ hG
  have hMatch : Lᴴ*Z*P=0 := by
    dsimp only [Z]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hH, Matrix.mul_smul, hOrth,
      smul_zero, smul_zero]
  have hComp := det_crossoverSpecialSiteOutputCompressed_eq_matchedBordered B Θ Λ D C Z a
    Q L Y P H W hQ hL hY hRan hInv hS hMatch
  dsimp only at hComp
  have hG : G=Matrix.fromBlocks (c • H) 0 0 W := by dsimp [G]; rw [hH]
  have hScale : (Matrix.fromBlocks A G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det =
    (‖c‖^(2*Fintype.card N):ℝ) •
      (Matrix.fromBlocks A (Matrix.fromBlocks H 0 0 W)
        (Matrix.fromBlocks H 0 0 W)ᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det := by
    rw [hG]
    exact det_crossoverBordered_firstNormal_smul A H W c
  rw [hComp, hScale]
  simp only [Complex.real_smul]
  ring

end NHBandPoisson
