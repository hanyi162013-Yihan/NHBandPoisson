module

public import NHBandPoisson.CrossoverRankOneModeStaircase
public import NHBandPoisson.CrossoverMixedEdgeDeterminant

/-! In the two-source rank-one determinant the energy displacement
becomes the weighted staircase before inserting the normal borders. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1 × Fin 1
local notation "K" => X × Fin l
local notation "A" => K⊕X
local notation "M" => Matrix A A ℂ

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 1400000 in
theorem exists_crossoverRankOnePhysicalCompressionData (b : J→ℝ) (Q : Matrix A K ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let H := crossoverRankOnePhysicalFrame b
    let S := ginibreCycleFrameAdjoint l H
    let V := crossoverRankOneExplicitCycleNormalScale b
    let D : M := S*ginibreFlavoredCycleDifference l*S⁻¹
    let W := S⁻¹ᴴ*ginibreCycleNormalColumns l*V
    ∃ Y : Matrix A K ℂ, Matrix.fromCols Y W∈Matrix.unitaryGroup A ℂ ∧
      D*Q=Y*(Yᴴ*D*Q) ∧ IsUnit (Yᴴ*D*Q).det ∧
      (Yᴴ*D*Q)⁻¹=Qᴴ*crossoverRankOneModeStaircase b*Y ∧
      (‖(Yᴴ*D*Q).det‖^2:ℂ)=
        ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ) := by
  intro H S V D W
  obtain ⟨_,Y,_,hY⟩ := exists_crossoverRankOnePhysicalCycleNormalComplements b
  have hJ : 0<crossoverRankOnePhysicalReciprocalJacobian b := by
    unfold crossoverRankOnePhysicalReciprocalJacobian
    refine div_pos (Finset.sum_pos (fun j _ ↦ inv_pos.mpr (crossoverRankOnePhysicalMass_pos b j))
      Finset.univ_nonempty) (by positivity)
  have hV : IsUnit V.det := by
    have h : V=((Real.sqrt (crossoverRankOnePhysicalReciprocalJacobian b))⁻¹:ℝ) • (1:Matrix X X ℂ) := rfl
    rw [h,show ∀ c : ℝ,c • (1:Matrix X X ℂ)=(c:ℂ) • (1:Matrix X X ℂ) by
      intro c
      ext i j
      simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]]
    rw [Matrix.det_smul,Matrix.det_one,mul_one]
    exact (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (Real.sqrt_pos.mpr hJ).ne'))).pow _
  have hVol := ginibreCycleEdgeCompressionJacobian l H (crossoverRankOnePhysicalFrame_unit b)
    Q Y V hQ hY
  change (‖(Yᴴ*D*Q).det‖^2:ℂ)=
    ((l+1:ℕ):ℂ)^(2*Fintype.card X)*(ginibreCycleInverseMassMean l H).det at hVol
  rw [det_ginibreCycleInverseMassMean_crossoverRankOnePhysicalFrame] at hVol
  have hVol' : (‖(Yᴴ*D*Q).det‖^2:ℂ)=
      ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ) := by
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_one,crossoverRankOnePhysicalReciprocalJacobian] using hVol
  have hUnit : IsUnit (Yᴴ*D*Q).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hZero
    rw [hZero,norm_zero,Complex.ofReal_zero,zero_pow (by decide : 2≠0)] at hVol'
    have hSize : ((l+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero l
    exact (mul_ne_zero (pow_ne_zero _ hSize) (Complex.ofReal_ne_zero.mpr hJ.ne')) hVol'.symm
  have hRan := ginibreCycleFrameDifference_range_compression l H
    (crossoverRankOnePhysicalFrame_unit b) Q Y V hY
  have hInv := inv_crossoverRankOnePhysicalGradient_compression b Q Y V hV hQ hY
  exact ⟨Y,hY,hRan,hUnit,hInv,hVol'⟩

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 1400000 in
theorem crossoverRankOneMixedSiteDeterminant_eq_staircase_border
    (b y : J→ℝ) (Q : Matrix A K ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let e := ginibreCycleModeToRingIndex l X
    let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
    let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
    let U := crossoverRankOneAngularFrame y
    let H := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let P := H*v
    let W := H⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b
    ∀ (R : J→ℂ) (a z : ℂ),
      let C := Matrix.fromBlocks P 0 0 W
      let B := (ginibreRingFlavorDiagonal (fun i ↦ crossoverRankOneScalarMatrix (R i)*(U i).val)).submatrix e e
      let Θ := (ginibreRingThetaMatrix g h).submatrix e e
      let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
      let T := ginibreScalarAugmentedOperator B Θ Λ a+
        ginibreResidualOffDiagonal ((z-a) • crossoverRankOneModeStaircase b)
      crossoverRankOneMixedSiteDeterminant b y a z Q R=
        ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
          (crossoverNormalBorderSign (K⊕K) (X⊕X)*
            (Matrix.fromBlocks T C Cᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) := by
  intro e g h U H₀ v P W
  let H := crossoverRankOnePhysicalFrame b
  let S := ginibreCycleFrameAdjoint l H
  let D : M := S*ginibreFlavoredCycleDifference l*S⁻¹
  obtain ⟨Y,hY,hRan,hUnit,hInv,hVol'⟩ :=
    exists_crossoverRankOnePhysicalCompressionData b Q hQ
  intro R a z C B Θ Λ T
  have hEq := det_ginibreSpecialSiteCompressed_add_sourceShift_eq_bordered B Θ Λ D
    (crossoverRankOneModeStaircase b) a (z-a) Q Y P W hQ hY hRan hUnit hInv
  change crossoverRankOneMixedSiteDeterminant b y a z Q R=
    (‖(Yᴴ*D*Q).det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (X⊕X)*(Matrix.fromBlocks T C Cᴴ 0).det) at hEq
  rw [Complex.real_smul,Complex.ofReal_pow,hVol'] at hEq
  exact hEq

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 1600000 in
theorem crossoverRankOneSiteMatrix_add_siteSourceShift_eq_staircase_border
    (b y : J→ℝ) (Q : Matrix A K ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ)
    (R : J→ℂ) (a : ℂ) (Z : M) :
    let e := ginibreCycleModeToRingIndex l X
    let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
    let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
    let U := crossoverRankOneAngularFrame y
    let H := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let P := H*v
    let W := H⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b
    let C := Matrix.fromBlocks P 0 0 W
    let B := (ginibreRingFlavorDiagonal (fun i ↦ crossoverRankOneScalarMatrix (R i)*(U i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
    let S := crossoverRankOneModeStaircase b
    let T := ginibreScalarAugmentedOperator B Θ Λ a+
      ginibreResidualOffDiagonal (Z*S-Z*P*Pᴴ*S)
    (crossoverRankOneSiteMatrix b y a Q R+ginibreResidualOffDiagonal (Qᴴ*Z*Q)).det=
      ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverNormalBorderSign (K⊕K) (X⊕X)*
          (Matrix.fromBlocks T C Cᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) := by
  intro e g h U H v P W C B Θ Λ S T
  let D : M := H*ginibreFlavoredCycleDifference l*H⁻¹
  obtain ⟨Y,hY,hRan,hUnit,hInv,hVol⟩ := exists_crossoverRankOnePhysicalCompressionData b Q hQ
  have hEq := det_ginibreSpecialSiteCompressed_add_siteSourceShift_eq_bordered B Θ Λ D S Z a
    Q Y P W hQ hY hRan hUnit hInv
  change (crossoverRankOneSiteMatrix b y a Q R+ginibreResidualOffDiagonal (Qᴴ*Z*Q)).det=
    (‖(Yᴴ*D*Q).det‖^2:ℝ) •
      (crossoverNormalBorderSign (K⊕K) (X⊕X)*(Matrix.fromBlocks T C Cᴴ 0).det) at hEq
  rw [Complex.real_smul,Complex.ofReal_pow] at hEq
  exact hEq.trans (congrArg (fun t : ℂ ↦ t * _) hVol)

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 1400000 in
theorem exists_crossoverRankOneMixedSiteDeterminant_eq_staircase_border
    (b y : J→ℝ) (Q : Matrix A K ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let e := ginibreCycleModeToRingIndex l X
    let g (i : J) := crossoverRankOneScalarMatrix (Real.exp (-b ((finRotate (l+1)).symm i)/2):ℂ)
    let h (i : J) := crossoverRankOneScalarMatrix (Real.exp (b i/2):ℂ)
    let U := crossoverRankOneAngularFrame y
    ∃ (P W : Matrix A X ℂ), ∀ (R : J→ℂ) (a z : ℂ),
      let C := Matrix.fromBlocks P 0 0 W
      let B := (ginibreRingFlavorDiagonal (fun i ↦ crossoverRankOneScalarMatrix (R i)*(U i).val)).submatrix e e
      let Θ := (ginibreRingThetaMatrix g h).submatrix e e
      let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
      let T := ginibreScalarAugmentedOperator B Θ Λ a+
        ginibreResidualOffDiagonal ((z-a) • crossoverRankOneModeStaircase b)
      crossoverRankOneMixedSiteDeterminant b y a z Q R=
        ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
          (crossoverNormalBorderSign (K⊕K) (X⊕X)*
            (Matrix.fromBlocks T C Cᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) := by
  intro e g h U
  exact ⟨_,_,crossoverRankOneMixedSiteDeterminant_eq_staircase_border b y Q hQ⟩

end NHBandPoisson
