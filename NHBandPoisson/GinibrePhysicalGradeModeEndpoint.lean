module

public import NHBandPoisson.GinibreRingResidualInModes
public import NHBandPoisson.GinibreRingClosedFrameEnergy
public import NHBandPoisson.GinibreSpecialGradeRealEndpoint

/-! The real endpoints of the physical mode polynomial equal the
corresponding determinant in the original amplitude complement. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "I" => J×F
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 2600000 in
theorem det_ginibrePhysicalGradeMode_of_source_real_eq_amplitude
    (x : X) (R : J → M) (Y : J → ComplexUnitary F) (a : ℂ)
    (M₀ : Matrix (J×P) (J×P) ℂ) (ω : ℝ)
    (U : Matrix I (Fin ((k+1)*l)) ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l •
        ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      U*Uᴴ+V*Vᴴ=1)
    (Q : Matrix A (P×Fin l) ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let H := ginibreFramePhysicalPrefix x
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B := ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)
    let Θ := ginibreRingThetaMatrix g h
    let Λ := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
    let D := ginibreRingFlavoredFrameDifference H
    let e := ginibreCycleModeToRingIndex l P
    let U₀ := (U ⊗ₖ (1:M)).submatrix layout id
    (ginibreSpecialGradeSite (B.submatrix e e) (Θ.submatrix e e) (Λ.submatrix e e) (D.submatrix e e)
      (M₀.submatrix e e) a (ω:ℂ) Q).det=
      (ginibreSpecialGradeSite B Θ Λ D M₀ a (ω:ℂ) U₀).det := by
  intro H g h B Θ Λ D e U₀
  let f := ginibreRingModeComplementEquiv l (k+1)
  let U₁ := U₀.submatrix e id
  let U₂ := U₁.submatrix id f
  let C : Matrix A P ℂ := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)*
    ginibreCycleNormalColumns l
  have hU₁ : U₁ᴴ*U₁=1 ∧ U₁*U₁ᴴ+C*Cᴴ=1 := ginibreRingAmplitudeComplement_mode_grams H U hU hP
  have hQ₁ : Qᴴ*Q=1 := by
    have h := Unitary.star_mul_self_of_mem hQ
    change (Matrix.fromCols Q C)ᴴ*Matrix.fromCols Q C=1 at h
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at h
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ h
  have hQ₂ : Q*Qᴴ+C*Cᴴ=1 := by
    have h := Unitary.mul_star_self_of_mem hQ
    change Matrix.fromCols Q C*(Matrix.fromCols Q C)ᴴ=1 at h
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows] at h
  have hProj : U₂*U₂ᴴ=Q*Qᴴ := by
    have he : U₂*U₂ᴴ=U₁*U₁ᴴ := by
      simp only [U₂,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    rw [he]
    exact add_right_cancel (hU₁.2.trans hQ₂.symm)
  let B₀ := a • (Θ*D)+(ω:ℂ) • M₀
  let K₀ := Dᴴ*Λ*D
  have hb : a • (Θ.submatrix e e*D.submatrix e e)+(ω:ℂ) • M₀.submatrix e e=B₀.submatrix e e := by
    rw [Matrix.submatrix_mul_equiv]
    rfl
  have hk : (D.submatrix e e)ᴴ*Λ.submatrix e e*D.submatrix e e=K₀.submatrix e e := by
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rw [ginibreSpecialGradeSite_real_eq_siteCompressed,ginibreSpecialGradeSite_real_eq_siteCompressed,hb,hk]
  have hD : (1 : Matrix (J×P) (J×P) ℂ).submatrix e e=1 := Matrix.submatrix_one_equiv e
  rw [← ginibreSpecialSiteCompressed_submatrix_rows B B₀ K₀ 1 1 U₀ e,hD,
    ← det_ginibreSpecialSiteCompressed_submatrix _ _ _ _ _ U₁ f]
  exact (det_ginibreSpecialSiteCompressed_eq_of_projector _ _ _ _ _ U₂ Q hQ₁ hProj).symm

theorem det_ginibrePhysicalGradeMode_real_eq_amplitude
    (x : X) (R : J → M) (Y : J → ComplexUnitary F) (a : ℂ) (T Z : M) (ε ω : ℝ)
    (U : Matrix I (Fin ((k+1)*l)) ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l •
        ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      U*Uᴴ+V*Vᴴ=1)
    (Q : Matrix A (P×Fin l) ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let H := ginibreFramePhysicalPrefix x
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B := ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)
    let Θ := ginibreRingThetaMatrix g h
    let Λ := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
    let D := ginibreRingFlavoredFrameDifference H
    let M₀ := ginibreRingResidualBySite V T Z ε
    let e := ginibreCycleModeToRingIndex l P
    let U₀ := (U ⊗ₖ (1:M)).submatrix layout id
    (ginibreSpecialGradeSite (B.submatrix e e) (Θ.submatrix e e) (Λ.submatrix e e) (D.submatrix e e)
      (M₀.submatrix e e) a (ω:ℂ) Q).det=
      (ginibreSpecialGradeSite B Θ Λ D M₀ a (ω:ℂ) U₀).det :=
  det_ginibrePhysicalGradeMode_of_source_real_eq_amplitude x R Y a
    (ginibreRingResidualBySite
      (ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x))
      T Z ε) ω U hU hP Q hQ

end NHBandPoisson
