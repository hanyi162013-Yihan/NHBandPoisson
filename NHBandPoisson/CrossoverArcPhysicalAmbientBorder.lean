module

public import NHBandPoisson.CrossoverRankOnePhysicalSpatialBorder

/-! The mixed physical gradient acts on an ambient source whose image of
the input normal lies along the weighted output normal. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "X" => Fin 1×Fin 1
local notation "K" => X×Fin l
local notation "A" => K⊕X
local notation "M" => Matrix A A ℂ

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 2800000 in
theorem det_crossoverRankOnePhysicalAmbientSource_eq_spatialBorder
    (b : J→ℝ) (Q L : Matrix A K ℂ) (N : Matrix A X ℂ) (B C Z : M)
    (g : J→ℂ) (r : ℂ) :
    let H := ginibreCycleFrameAdjoint l (crossoverRankOnePhysicalFrame b)
    let v : Matrix A X ℂ := ginibreCycleNormalColumns l
    let P := H*v
    let W := H⁻¹ᴴ*v*crossoverRankOneExplicitCycleNormalScale b
    let D : M := H*ginibreFlavoredCycleDifference l*H⁻¹
    let G := Matrix.fromBlocks (Matrix.diagonal (g ∘ crossoverRankOneModeSiteEquiv l)*P) 0 0 W
    let T := Matrix.fromBlocks B 0 0 C+ginibreResidualOffDiagonal (Z*crossoverRankOneModeStaircase b)
    Matrix.fromCols Q P∈Matrix.unitaryGroup A ℂ →
    Matrix.fromCols L N∈Matrix.unitaryGroup A ℂ →
    Matrix.diagonal (g ∘ crossoverRankOneModeSiteEquiv l)*P=r • N →
    Lᴴ*Z*P=0 →
    (‖r‖^2:ℝ) • (Matrix.fromBlocks (Lᴴ*B*L) (Lᴴ*Z*Q) (-(Lᴴ*Z*Q)ᴴ)
      (Qᴴ*(Dᴴ*C*D)*Q)).det=
      ((l+1:ℕ):ℂ)^2*(crossoverRankOnePhysicalReciprocalJacobian b:ℂ)*
        (crossoverNormalBorderSign (K⊕K) (X⊕X)*
          (Matrix.fromBlocks T G Gᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) := by
  intro H v P W D G T hQ hL hP hMatch
  obtain ⟨Y,hY,hRan,hUnit,hInv,hVol⟩ := exists_crossoverRankOnePhysicalCompressionData b Q hQ
  have h := det_crossoverSpecialSiteOutputCompressed_eq_matchedBordered B
    (0:M) C D (crossoverRankOneModeStaircase b) Z 0 Q L Y P N W hQ hL hY hRan hInv hUnit hMatch
  dsimp only at h
  let G₀ := Matrix.fromBlocks N 0 0 W
  have hDet : (Matrix.fromBlocks (Lᴴ*B*L) (Lᴴ*Z*Q) (-(Lᴴ*Z*Q)ᴴ) (Qᴴ*(Dᴴ*C*D)*Q)).det=
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (crossoverNormalBorderSign (K⊕K) (X⊕X)*
        (Matrix.fromBlocks T G₀ G₀ᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det) := by
    simpa only [crossoverSpecialSiteOutputCompressed,zero_smul,zero_add,star_zero,neg_zero] using h
  have hScale : (Matrix.fromBlocks T G Gᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det=
      (‖r‖^2:ℝ) • (Matrix.fromBlocks T G₀ G₀ᴴ (0:Matrix (X⊕X) (X⊕X) ℂ)).det := by
    have hG : G=Matrix.fromBlocks (r • N) 0 0 W := by unfold G; rw [hP]
    rw [hG]
    simpa only [Fintype.card_prod,Fintype.card_fin,mul_one] using
      det_crossoverBordered_firstNormal_smul T N W r
  rw [hDet,hScale]
  simp only [Complex.real_smul,Complex.ofReal_pow]
  change (‖(Yᴴ*D*Q).det‖^2:ℂ)=_ at hVol
  rw [hVol]
  ring

end NHBandPoisson
