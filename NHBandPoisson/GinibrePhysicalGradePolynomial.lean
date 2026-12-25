module

public import NHBandPoisson.GinibrePhysicalScalarIdentity
public import NHBandPoisson.GinibrePhysicalGradeModeEndpoint

/-! The residual polynomial has the original conditional determinant
at one and the normalized scalar factor at zero. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Polynomial

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "I" => J×F
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)
local notation "X₀" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 2800000 in
theorem det_ginibrePhysicalGradeSite_one_eq_specialRadialFactor (hL : 3≤l+1)
    (a : ℂ) (z : F→ℂ) (x : X₀) (R : J→M) (Y : J→ComplexUnitary F) (T Z : M) (ε : ℝ)
    (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • Z)
    (U : Matrix I (Fin ((k+1)*l)) ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      U*Uᴴ+V*Vᴴ=1)
    (Q : Matrix A (P×Fin l) ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)*
      ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let H := ginibreFramePhysicalPrefix x
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let e := ginibreCycleModeToRingIndex l P
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let D := (ginibreRingFlavoredFrameDifference H).submatrix e e
    let M₀ := (ginibreRingResidualBySite V T Z ε).submatrix e e
    (ginibreSpecialGradeSite B Θ K D M₀ a 1 Q).det=
      ginibreRingSpecialRadialFactor z (a • (1:M)+T) V U R Y := by
  intro H V g h e B Θ K D M₀
  have hOne := det_ginibrePhysicalGradeMode_real_eq_amplitude x R Y a T Z ε 1 U hU hP Q hQ
  simp only [Complex.ofReal_one] at hOne
  rw [hOne,ginibreSpecialGradeSite_eq_affine,one_smul]
  have hH := ginibreFramePhysicalPrefix_isUnit_det x
  have hPos := isUnit_det_ginibreFrameSmoothedMass H hH
  have H₀ := det_ginibreRingSpecialRadialFactor_eq_edgeCompression hL H hH hPos
    (ginibreRingFrameNormalScale_ne_zero l) z a T Z ε U hU R Y hz
  have hg : g=(fun i ↦ (H i)⁻¹*H ((finRotate (l+1)).symm i)) := rfl
  have hh : h=(fun i ↦ (H i)⁻¹*H (finRotate (l+1) i)) := rfl
  dsimp only at H₀
  change
    (ginibreSpecialSiteCompressed (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val))
      (ginibreRingThetaMatrix g h) (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y))
      (ginibreRingFlavoredFrameDifference H) a ((U ⊗ₖ (1:M)).submatrix layout id) + _).det=_
  rw [hg,hh]
  simpa only [ginibreRingResidualBySite,V,H,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using H₀.symm

set_option maxHeartbeats 3100000 in
theorem exists_ginibrePhysicalGradePolynomial_endpoints (hL : 3≤l+1)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (z : F → ℂ) (x : X₀) (S : J → M) (Y : J → ComplexUnitary F) (T Z : M) (ε : ℝ)
    (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • Z)
    (U : Matrix I (Fin ((k+1)*l)) ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
      U*Uᴴ+V*Vᴴ=1)
    (Q : Matrix A (P×Fin l) ℂ)
    (hQ : Matrix.fromCols Q (ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)*
        ginibreCycleNormalColumns l)∈Matrix.unitaryGroup A ℂ) :
    let H := ginibreFramePhysicalPrefix x
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let R (i : J) := S i-ginibreRingRadialShift z Y i
    let e := ginibreCycleModeToRingIndex l P
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)).submatrix e e
    let D := (ginibreRingFlavoredFrameDifference H).submatrix e e
    let M₀ := (ginibreRingResidualBySite V T Z ε).submatrix e e
    IsUnit (ginibreRingGaugedAugmented g h R Y a).det →
    ∃ p : ℂ[X],
      (∀ ω : ℂ, p.eval ω=(ginibreSpecialGradeSite B Θ K D M₀ a ω Q).det) ∧
      p.eval 1=ginibreRingSpecialRadialFactor z (a • (1:M)+T) V U R Y ∧
      p.eval 0=(ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P)*
        ginibreRingClosedScalarNormalized a z x S Y := by
  intro H V g h R e B Θ K D M₀ hInv
  let p := ginibreAffineDeterminantPolynomial (ginibreSpecialSiteCompressed B Θ K D a Q)
    (Matrix.fromBlocks 0 (Qᴴ*M₀*Q) (-(Qᴴ*M₀ᴴ*Q)) 0)
  have heval (ω : ℂ) : p.eval ω=(ginibreSpecialGradeSite B Θ K D M₀ a ω Q).det :=
    eval_ginibreSpecialGradePolynomial B Θ K D M₀ a ω Q
  have hZero := det_ginibrePhysicalGradeMode_real_eq_amplitude x R Y a T Z ε 0 U hU hP Q hQ
  simp only [Complex.ofReal_zero] at hZero
  refine ⟨p,heval,?_,?_⟩
  · rw [heval]
    exact det_ginibrePhysicalGradeSite_one_eq_specialRadialFactor hL a z x R Y T Z ε hz U hU hP Q hQ
  · rw [heval,hZero,ginibreSpecialGradeSite_eq_affine,zero_smul,add_zero]
    rw [← ginibreRingScalarGrade_eq_edgeCompression hL x R Y a U hU]
    exact det_ginibreRingScalarGrade_eq_closedScalarNormalized hL hδ hδ' a ha z x S Y U hU hP hInv

end NHBandPoisson
