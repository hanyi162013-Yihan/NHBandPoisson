module

public import NHBandPoisson.GinibrePhysicalFrameVolterra
public import NHBandPoisson.GinibreRingAmplitudeComplement
public import NHBandPoisson.GinibreRingClosedScalarMoment
public import NHBandPoisson.GinibreFrameTangentNormalization

/-! The scalar grade of the original conditional determinant is the
normalized scalar factor used in the retained-chart moment theorem. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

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

private theorem ginibreRingResidualBlock_zero (V : Matrix I F ℂ) :
    ginibreRingResidualBlock V 0 0 0=0 := by
  simp [ginibreRingResidualBlock,ginibreAmbientFlagMean]

set_option maxHeartbeats 2300000 in
theorem ginibreRingScalarGrade_eq_edgeCompression (hL : 3≤l+1)
    (x : X) (R : J → M) (Y : J → ComplexUnitary F) (a : ℂ)
    (U : Matrix I (Fin ((k+1)*l)) ℂ) (hU : Uᴴ*U=1) :
    let H := ginibreFramePhysicalPrefix x
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B := ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)
    let Θ := ginibreRingThetaMatrix g h
    let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
    let D := ginibreRingFlavoredFrameDifference H
    let U₀ := (U ⊗ₖ (1:M)).submatrix layout id
    ginibreRingSpecialRadialFactor (fun _ ↦ a) (a • (1:M)) V U R Y=
      (ginibreSpecialSiteCompressed B Θ K D a U₀).det := by
  intro H V g h B Θ K D U₀
  have hH (i : J) := ginibreFramePhysicalPrefix_isUnit_det x i
  have hMass (i : J) := isUnit_det_ginibreFrameSmoothedMass H hH i
  have hz : Matrix.diagonal (fun _ : F ↦ a)=a • (1:M)+((0:ℝ):ℂ) • (0:M) := by
    ext i j
    by_cases hij : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hij]
  have H₀ := det_ginibreRingSpecialRadialFactor_eq_edgeCompression hL H hH hMass
    (ginibreRingFrameNormalScale_ne_zero l) (fun _ ↦ a) a 0 0 0 U hU R Y hz
  dsimp only at H₀
  have hg : g=(fun i ↦ (H i)⁻¹*H ((finRotate (l+1)).symm i)) := rfl
  have hh : h=(fun i ↦ (H i)⁻¹*H (finRotate (l+1) i)) := rfl
  dsimp only [V,B,Θ,K,D,U₀]
  rw [hg,hh]
  simpa only [ginibreRingResidualBlock_zero,Matrix.submatrix_zero,Pi.zero_apply,Matrix.mul_zero,Matrix.zero_mul,
    Matrix.conjTranspose_zero,neg_zero,Matrix.fromBlocks_zero,add_zero] using H₀

set_option maxHeartbeats 3200000 in
theorem det_ginibreRingScalarGrade_eq_closedScalarNormalized (hL : 3≤l+1)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1) (a : ℂ) (ha : δ≤1-‖a‖^2)
    (z : F → ℂ) (x : X) (S : J → M) (Y : J → ComplexUnitary F)
    (U : Matrix I (Fin ((k+1)*l)) ℂ) (hU : Uᴴ*U=1)
    (hP : let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
          U*Uᴴ+V*Vᴴ=1) :
    let H := ginibreFramePhysicalPrefix x
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let R (i : J) := S i-ginibreRingRadialShift z Y i
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    IsUnit (ginibreRingGaugedAugmented g h R Y a).det →
    ginibreRingSpecialRadialFactor (fun _ ↦ a) (a • (1:M)) V U R Y =
      (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P) *
        ginibreRingClosedScalarNormalized a z x S Y := by
  intro H g h R V hA
  let B := ginibreRingFlavorDiagonal (fun i ↦ R i*(Y i).val)
  let Θ := ginibreRingThetaMatrix g h
  let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
  let D := ginibreRingFlavoredFrameDifference H
  let U₀ := (U ⊗ₖ (1:M)).submatrix layout id
  let e := ginibreCycleModeToRingIndex l P
  let f := ginibreRingModeComplementEquiv l (k+1)
  let U₁ := U₀.submatrix e id
  let U₂ := U₁.submatrix id f
  let C := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)*ginibreCycleNormalColumns l
  have hDet : ginibreRingSpecialRadialFactor (fun _ ↦ a) (a • (1:M)) V U R Y=
      (ginibreSpecialSiteCompressed B Θ K D a U₀).det :=
    ginibreRingScalarGrade_eq_edgeCompression hL x R Y a U hU
  have hU₁ : U₁ᴴ*U₁=1 ∧ U₁*U₁ᴴ+C*Cᴴ=1 := ginibreRingAmplitudeComplement_mode_grams H U hU hP
  have hProjector : U₂*U₂ᴴ=U₁*U₁ᴴ := by
    simp only [U₂,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  obtain ⟨Q,hQ,hNorm⟩ := exists_ginibreRingPhysicalScalar_factorization_with_complement g h R Y a hδ ha x hA
  have hQ₁ : Qᴴ*Q=1 := by
    have h := Unitary.star_mul_self_of_mem hQ
    change (Matrix.fromCols Q C)ᴴ*Matrix.fromCols Q C=1 at h
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at h
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ h
  have hQ₂ : Q*Qᴴ+C*Cᴴ=1 := by
    have h := Unitary.mul_star_self_of_mem hQ
    change Matrix.fromCols Q C*(Matrix.fromCols Q C)ᴴ=1 at h
    rwa [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows] at h
  have hProj : U₂*U₂ᴴ=Q*Qᴴ := by rw [hProjector]; exact add_right_cancel (hU₁.2.trans hQ₂.symm)
  have hIdent :
      (ginibreSpecialSiteCompressed B Θ K D a U₀).det=
        (ginibreSpecialSiteCompressed (B.submatrix e e) (Θ.submatrix e e) (K.submatrix e e)
            (D.submatrix e e) a Q).det := by
    rw [← ginibreSpecialSiteCompressed_submatrix_rows B Θ K D a U₀ e,
      ← det_ginibreSpecialSiteCompressed_submatrix _ _ _ _ _ U₁ f]
    exact det_ginibreSpecialSiteCompressed_eq_of_projector _ _ _ _ _ U₂ Q hQ₁ hProj
  have hd := ginibreRingFlavoredFrameDifference_in_modes H
  dsimp only at hd
  rw [hDet,hIdent,hd]
  have hΔ : 0<ginibreTangentFourierDeterminant l (‖a‖^2) :=
    ginibreTangentFourierDeterminant_pos (sq_nonneg _) hδ hδ' (by linarith only [ha]) l
  have hDen : (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^(Fintype.card P)≠0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hΔ.ne')
  change _ / _ = ginibreRingClosedScalarNormalized a z x S Y at hNorm
  exact ((div_eq_iff hDen).mp hNorm).trans (mul_comm _ _)

end NHBandPoisson
