module

public import NHBandPoisson.CrossoverPhysicalSpatialSpecialFactor
public import NHBandPoisson.CrossoverPhysicalRawBorderDeterminant

/-! The spatial special radial factor has the same bordered determinant
and scalar normalization as the conditional factor without a potential. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "A" => (P × Fin l) ⊕ P
local notation "I" => J × P
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

set_option maxHeartbeats 4200000 in
theorem det_ginibreRingSpatialSpecialRadialFactor_eq_rawBorder
    (hL : 3 ≤ l + 1) (s : ℂ) (z : F → ℂ) (x : X) (R : J → M) (y : J → U)
    (B D : M) (a : J → ℂ) (ε : ℝ) (hz : Matrix.diagonal z = s • (1 : M) + (ε : ℂ) • D)
    (V : Matrix (J × F) (Fin ((k + 1) * l)) ℂ) (hV : Vᴴ * V = 1) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    V * Vᴴ + Q * Qᴴ = 1 →
    let G := ginibreRingUngaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y s
    let Z := ginibreRingSpatialResidualBySite Q B D a ε * ginibreRingCutAmplitudeTransfer Q
    ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M) + (ε : ℂ) • (B - a i • 1)) a ε Q V R y =
      ((l + 1 : ℕ) : ℂ) ^ (2 * Fintype.card P) * (crossoverPhysicalRawBorder x (G + ginibreResidualOffDiagonal Z)).det := by
  intro Q hProj G Z
  let H := ginibreFrameTensorPhysicalPrefix x
  let S := ginibreCycleFrameAdjoint l H
  let v : Matrix A P ℂ := ginibreCycleNormalColumns l
  let e := ginibreCycleModeToRingIndex l P
  let ee := Equiv.sumCongr e e
  let C : Matrix (A ⊕ A) (P ⊕ P) ℂ := Matrix.fromBlocks (S * v) 0 0 (S⁻¹ᴴ * v)
  let V₀ := crossoverPhysicalRawNormals x
  have hC : C = V₀.submatrix ee id := by
    simp only [V₀, crossoverPhysicalRawNormals, e, ee, Matrix.submatrix_submatrix,
      Equiv.symm_comp_self, Matrix.submatrix_id_id, Function.comp_id]
    rfl
  let M₁ := ginibreRingSpatialResidualBySite Q B D a ε
  let T₀ := (1 : M) ⊗ₖ ((ε : ℂ) • D) - ((ε : ℂ) • B) ⊗ₖ (1 : M)
  have hM := (ginibrePhysicalFrame_spatialResidual_and_volterra_in_modes hL x B D a ε).1
  obtain ⟨Q₀, Y₀, W₀, hQ₀, hY₀⟩ := exists_ginibreCyclePairedNormalFrames l H
    (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x)
  have hSite := det_ginibrePhysicalSpatialGradeSite_one_eq_specialRadialFactor hL s z x R y B D a ε hz V hV hProj Q₀ hQ₀
  have hCompression := det_ginibrePhysicalSource_eq_pairedCompression hL x R y s M₁ T₀ Q₀ Y₀ W₀ hQ₀ hY₀ hM 1
  dsimp only at hSite hCompression
  rw [ginibreRingFlavoredFrameDifference_in_modes (ginibreFramePhysicalPrefix x)] at hSite
  erw [hSite] at hCompression
  simp only [one_smul] at hCompression
  let G₁ := G + ginibreResidualOffDiagonal Z
  have hZ : Z = M₁ * ginibreCutVolterraMatrix
      (ginibreTensorTransferPrefix (fun i => ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i))) := by
    unfold Z
    rw [ginibreRingCutAmplitudeTransfer_eq_physical x]
  let L := S * ginibreFlavoredCycleDifference l * S⁻¹
  let V₁ := Matrix.fromBlocks Q₀ 0 0 Y₀
  have hEq : ginibreRingSpatialSpecialRadialFactor z
        (fun i => s • (1 : M) + (ε : ℂ) • (B - a i • 1)) a ε Q V R y =
      (‖(Y₀ᴴ * L * Q₀).det‖ ^ 2 : ℝ) • (V₁ᴴ * G₁.submatrix ee ee * V₁).det := by
    unfold G₁
    rw [hZ]
    exact hCompression
  have hDet := det_crossoverTwoSidedBorder_submatrix_equiv ee G₁ V₀ V₀ᴴ
  rw [← Matrix.conjTranspose_submatrix, ← hC] at hDet
  rw [hEq, Complex.real_smul, Complex.ofReal_pow]
  have hRaw := det_ginibreCyclePairedBorder_raw l H (ginibreFrameTensorPhysicalPrefix_isUnit x)
    (G₁.submatrix ee ee) Q₀ Y₀ W₀ hQ₀ hY₀
  exact hRaw.trans (congrArg (((l + 1 : ℕ) : ℂ) ^ (2 * Fintype.card P) * ·) hDet)

theorem ginibreRingSpatialSpecialRadialFactor_normalized_eq_rawBorder
    (hL : 3 ≤ l + 1) (s : ℂ) (hs : ‖s‖ ^ 2 < 1) (z : F → ℂ) (x : X) (R : J → M) (y : J → U)
    (B D : M) (a : J → ℂ) (ε : ℝ) (hz : Matrix.diagonal z = s • (1 : M) + (ε : ℂ) • D)
    (V : Matrix (J × F) (Fin ((k + 1) * l)) ℂ) (hV : Vᴴ * V = 1) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    V * Vᴴ + Q * Qᴴ = 1 →
    let G := ginibreRingUngaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y s
    let Z := ginibreRingSpatialResidualBySite Q B D a ε * ginibreRingCutAmplitudeTransfer Q
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) s
    let r := ((1 - ‖s‖ ^ 2 : ℝ) : ℂ)
    ginibreRingSpatialSpecialRadialFactor z (fun i => s • (1 : M) + (ε : ℂ) • (B - a i • 1)) a ε Q V R y /
        (ginibreTangentFourierDeterminant l (‖s‖ ^ 2) : ℂ) ^ Fintype.card P =
      ((2 / 3 : ℂ) * r) ^ Fintype.card P *
        ((crossoverPhysicalRawBorder x (G + ginibreResidualOffDiagonal Z)).det / G₀.det) := by
  intro Q hProj G Z G₀ r
  have h := det_ginibreRingSpatialSpecialRadialFactor_eq_rawBorder hL s z x R y B D a ε hz V hV hProj
  let b := ((l + 1 : ℕ) : ℂ) ^ (2 * Fintype.card P)
  let C := ((3 / 2 : ℂ) * r⁻¹) ^ Fintype.card P
  have hCal : b * G₀.det * C = (ginibreTangentFourierDeterminant l (‖s‖ ^ 2) : ℂ) ^ Fintype.card P :=
    ginibreFlatScalarJacobi_calibration l (k + 1) s hs
  have hb : b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l))
  have hRec : C⁻¹ = ((2 / 3 : ℂ) * r) ^ Fintype.card P := by
    unfold C
    rw [← inv_pow, mul_inv, inv_inv]
    norm_num
  rw [h, ← hCal, ← hRec]
  let D₁ := (crossoverPhysicalRawBorder x (G + ginibreResidualOffDiagonal Z)).det
  change b * D₁ / (b * G₀.det * C) = C⁻¹ * (D₁ / G₀.det)
  simp only [div_eq_mul_inv, mul_inv]
  calc
    _ = (b * b⁻¹) * (C⁻¹ * (D₁ * G₀.det⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hb, one_mul]

end NHBandPoisson
