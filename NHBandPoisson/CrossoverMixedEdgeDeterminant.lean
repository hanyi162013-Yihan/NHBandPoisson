module

public import NHBandPoisson.CrossoverRankOneSchurSpecial
public import NHBandPoisson.GinibreResidualBlockNorms
public import NHBandPoisson.CrossoverPhysicalNormalBorder

/-! A scalar change in the tested energy becomes the causal inverse
in the two complementary edge frames. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

theorem det_ginibreSpecialSiteCompressed_add_matrixSourceShift {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (B Θ Λ D : Matrix I I ℂ) (a : ℂ) (Z : Matrix K K ℂ) (Q Y : Matrix I K ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hS : IsUnit (Yᴴ*D*Q).det) :
    let S := Yᴴ*D*Q
    (ginibreSpecialSiteCompressed B Θ Λ D a Q+ginibreResidualOffDiagonal Z).det =
      (‖S.det‖^2:ℝ) •
        (ginibreSpecialSiteEdgeCompressed B Θ Λ a Q Y+ginibreResidualOffDiagonal (Z*S⁻¹)).det := by
  intro S
  have hDQ : D*Q=Y*S := hRan
  have hAdj : Qᴴ*Dᴴ=Sᴴ*Yᴴ := by
    have h := congrArg Matrix.conjTranspose hDQ
    simpa only [Matrix.conjTranspose_mul] using h
  let A := Qᴴ*B*Q
  let T := a • (Qᴴ*Θ*Y)
  let C := (-star a) • (Yᴴ*Θᴴ*Q)
  let F := Yᴴ*Λ*Y
  let E := Z*S⁻¹
  have hES : E*S=Z := by
    unfold E
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hS, Matrix.mul_one]
  have hTop : (T+E)*S=a • (Qᴴ*(Θ*D)*Q)+Z := by
    rw [Matrix.add_mul,hES]
    congr 1
    unfold T
    rw [Matrix.smul_mul]
    congr 1
    calc
      _ = Qᴴ*Θ*(Y*S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hDQ]; simp only [Matrix.mul_assoc]
  have hBot : Sᴴ*(C-Eᴴ)=(-star a) • (Qᴴ*(Θ*D)ᴴ*Q)-Zᴴ := by
    have hT : (Θ*D)ᴴ=Dᴴ*Θᴴ := Matrix.conjTranspose_mul _ _
    rw [Matrix.mul_sub,← Matrix.conjTranspose_mul,hES,hT]
    congr 1
    unfold C
    rw [Matrix.mul_smul]
    congr 1
    calc
      _ = (Sᴴ*Yᴴ)*Θᴴ*Q := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hAdj]; simp only [Matrix.mul_assoc]
  have hDiag : Sᴴ*F*S=Qᴴ*(Dᴴ*Λ*D)*Q := by
    calc
      _ = (Sᴴ*Yᴴ)*Λ*(Y*S) := by simp only [F,Matrix.mul_assoc]
      _ = _ := by rw [← hAdj,← hDQ]; simp only [Matrix.mul_assoc]
  have h := det_ginibreEdgeCongruence A (T+E) (C-Eᴴ) F S
  rw [hTop,hBot,hDiag] at h
  simpa only [ginibreSpecialSiteCompressed,ginibreSpecialSiteEdgeCompressed,
    ginibreResidualOffDiagonal,Matrix.fromBlocks_add,add_zero,sub_eq_add_neg,A,T,C,F,E] using h

theorem det_ginibreSpecialSiteCompressed_add_sourceShift {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    (B Θ Λ D : Matrix I I ℂ) (a t : ℂ) (Q Y : Matrix I K ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hS : IsUnit (Yᴴ*D*Q).det) :
    let S := Yᴴ*D*Q
    (ginibreSpecialSiteCompressed B Θ Λ D a Q+crossoverScalarSourceShift t).det =
      (‖S.det‖^2:ℝ) •
        (ginibreSpecialSiteEdgeCompressed B Θ Λ a Q Y+ginibreResidualOffDiagonal (t • S⁻¹)).det := by
  simpa only [crossoverScalarSourceShift, ginibreResidualOffDiagonal, Matrix.smul_mul, Matrix.one_mul] using
    det_ginibreSpecialSiteCompressed_add_matrixSourceShift B Θ Λ D a
      (t • (1:Matrix K K ℂ)) Q Y hRan hS

set_option maxHeartbeats 1500000 in
/-- A representative of the causal inverse can be inserted before
compression. Only the normal borders are required in the determinant. -/
theorem det_ginibreSpecialSiteCompressed_add_matrixSourceShift_eq_bordered {K N : Type*}
    [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
    (B Θ Λ D H : Matrix (K⊕N) (K⊕N) ℂ) (a : ℂ) (Z : Matrix K K ℂ)
    (Q Y : Matrix (K⊕N) K ℂ) (P W : Matrix (K⊕N) N ℂ)
    (hQ : Matrix.fromCols Q P∈Matrix.unitaryGroup (K⊕N) ℂ)
    (hY : Matrix.fromCols Y W∈Matrix.unitaryGroup (K⊕N) ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hS : IsUnit (Yᴴ*D*Q).det)
    (hUpper : Qᴴ*H*Y=Z*(Yᴴ*D*Q)⁻¹) :
    let S := Yᴴ*D*Q
    let G := Matrix.fromBlocks P 0 0 W
    let T := Matrix.fromBlocks B (a • Θ) ((-star a) • Θᴴ) Λ+ginibreResidualOffDiagonal H
    (ginibreSpecialSiteCompressed B Θ Λ D a Q+ginibreResidualOffDiagonal Z).det =
      (‖S.det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (N⊕N)*
        (Matrix.fromBlocks T G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det) := by
  intro S G T
  let F := Matrix.fromBlocks Q 0 0 Y
  change Qᴴ*H*Y=Z*S⁻¹ at hUpper
  have hLower : Yᴴ*(-Hᴴ)*Q=-(Z*S⁻¹)ᴴ := by
    have h := congrArg Matrix.conjTranspose hUpper
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] at h
    rw [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc,h,Matrix.conjTranspose_mul]
  have hComp : Fᴴ*T*F =
      ginibreSpecialSiteEdgeCompressed B Θ Λ a Q Y+ginibreResidualOffDiagonal (Z*S⁻¹) := by
    unfold F T
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add,smul_zero,Matrix.mul_smul,Matrix.smul_mul,ginibreResidualOffDiagonal,
      ginibreSpecialSiteEdgeCompressed,hLower, hUpper]
  have hB := (det_crossoverPairedNormalBorder_compression T Q Y P W hQ hY).2
  change (Fᴴ*T*F).det=_ at hB
  rw [hComp] at hB
  exact (det_ginibreSpecialSiteCompressed_add_matrixSourceShift B Θ Λ D a Z Q Y hRan hS).trans
    (congrArg ((‖S.det‖^2:ℝ) • ·) hB)

theorem det_ginibreSpecialSiteCompressed_add_sourceShift_eq_bordered {K N : Type*}
    [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
    (B Θ Λ D C : Matrix (K⊕N) (K⊕N) ℂ) (a t : ℂ)
    (Q Y : Matrix (K⊕N) K ℂ) (P W : Matrix (K⊕N) N ℂ)
    (hQ : Matrix.fromCols Q P∈Matrix.unitaryGroup (K⊕N) ℂ)
    (hY : Matrix.fromCols Y W∈Matrix.unitaryGroup (K⊕N) ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hS : IsUnit (Yᴴ*D*Q).det)
    (hInv : (Yᴴ*D*Q)⁻¹=Qᴴ*C*Y) :
    let S := Yᴴ*D*Q
    let G := Matrix.fromBlocks P 0 0 W
    let T := Matrix.fromBlocks B (a • Θ) ((-star a) • Θᴴ) Λ+ginibreResidualOffDiagonal (t • C)
    (ginibreSpecialSiteCompressed B Θ Λ D a Q+crossoverScalarSourceShift t).det =
      (‖S.det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (N⊕N)*
        (Matrix.fromBlocks T G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det) := by
  have hUpper : Qᴴ*(t • C)*Y=(t • (1:Matrix K K ℂ))*(Yᴴ*D*Q)⁻¹ := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hInv]
  exact det_ginibreSpecialSiteCompressed_add_matrixSourceShift_eq_bordered B Θ Λ D (t • C) a
    (t • (1:Matrix K K ℂ)) Q Y P W hQ hY hRan hS hUpper

/-- A site operator compressed to the complement contributes a
normal-projection correction to the causal source. -/
theorem det_ginibreSpecialSiteCompressed_add_siteSourceShift_eq_bordered {K N : Type*}
    [Fintype K] [DecidableEq K] [Fintype N] [DecidableEq N]
    (B Θ Λ D C Z : Matrix (K⊕N) (K⊕N) ℂ) (a : ℂ)
    (Q Y : Matrix (K⊕N) K ℂ) (P W : Matrix (K⊕N) N ℂ)
    (hQ : Matrix.fromCols Q P∈Matrix.unitaryGroup (K⊕N) ℂ)
    (hY : Matrix.fromCols Y W∈Matrix.unitaryGroup (K⊕N) ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hS : IsUnit (Yᴴ*D*Q).det)
    (hInv : (Yᴴ*D*Q)⁻¹=Qᴴ*C*Y) :
    let S := Yᴴ*D*Q
    let G := Matrix.fromBlocks P 0 0 W
    let T := Matrix.fromBlocks B (a • Θ) ((-star a) • Θᴴ) Λ+
      ginibreResidualOffDiagonal (Z*C-Z*P*Pᴴ*C)
    (ginibreSpecialSiteCompressed B Θ Λ D a Q+ginibreResidualOffDiagonal (Qᴴ*Z*Q)).det =
      (‖S.det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (N⊕N)*
        (Matrix.fromBlocks T G Gᴴ (0:Matrix (N⊕N) (N⊕N) ℂ)).det) := by
  have hProj : Q*Qᴴ+P*Pᴴ=1 := by
    have h := Unitary.mul_star_self_of_mem hQ
    change Matrix.fromCols Q P*(Matrix.fromCols Q P)ᴴ=1 at h
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows] at h
  have hCorr : Z*C-Z*P*Pᴴ*C=Z*(Q*Qᴴ)*C := by
    rw [eq_sub_of_add_eq hProj, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.mul_assoc Z P Pᴴ]
  refine det_ginibreSpecialSiteCompressed_add_matrixSourceShift_eq_bordered B Θ Λ D
    (Z*C-Z*P*Pᴴ*C) a (Qᴴ*Z*Q) Q Y P W hQ hY hRan hS ?_
  rw [hCorr, hInv]
  simp only [Matrix.mul_assoc]

end NHBandPoisson
