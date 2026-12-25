module

public import NHBandPoisson.CrossoverPhysicalRawBorder
public import NHBandPoisson.CrossoverCycleRawBorder
public import NHBandPoisson.GinibrePhysicalResidualCompression
public import NHBandPoisson.GinibrePhysicalGradePolynomial
public import NHBandPoisson.GinibreFlatScalarCalibration
public import NHBandPoisson.CrossoverPhysicalCausalResidual
public import NHBandPoisson.CrossoverTwoSidedBorder

/-! The physical grade-one determinant has exact raw border and Fourier normalizations. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "P" => F×F
local notation "A" => (P×Fin l)⊕P
local notation "I" => J×P
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "X" => (GinibreHermitianComponent (k+1)→RingIncrements (l+1))

set_option maxHeartbeats 4200000 in
theorem det_ginibreRingSpecialRadialFactor_eq_rawBorder
    (hL : 3≤l+1) (a : ℂ) (z : F→ℂ) (x : X) (R : J→M) (y : J→U)
    (T Z : M) (ε : ℝ) (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • Z)
    (V : Matrix (J×F) (Fin ((k+1)*l)) ℂ) (hV : Vᴴ*V=1) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    V*Vᴴ+Q*Qᴴ=1 →
    let G := ginibreRingUngaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y a
    let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*ginibreRingCutAmplitudeTransfer Q)
    ginibreRingSpecialRadialFactor z (a • (1:M)+T) Q V R y =
      ((l+1:ℕ):ℂ)^(2*Fintype.card P)*(crossoverPhysicalRawBorder x (G+E)).det := by
  intro Q hProj G E
  let H := ginibreFrameTensorPhysicalPrefix x
  let S := ginibreCycleFrameAdjoint l H
  let v : Matrix A P ℂ := ginibreCycleNormalColumns l
  let e := ginibreCycleModeToRingIndex l P
  let ee := Equiv.sumCongr e e
  let C : Matrix (A⊕A) (P⊕P) ℂ := Matrix.fromBlocks (S*v) 0 0 (S⁻¹ᴴ*v)
  let V₀ := crossoverPhysicalRawNormals x
  have hC : C=V₀.submatrix ee id := by
    simp only [V₀,crossoverPhysicalRawNormals,e,ee,
      Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id,Function.comp_id]
    rfl
  have hDet := det_crossoverTwoSidedBorder_submatrix_equiv ee (G+E) V₀ V₀ᴴ
  rw [← Matrix.conjTranspose_submatrix,← hC] at hDet
  obtain ⟨Q₀,Y₀,R₀,hQ₀,hY₀⟩ := exists_ginibreCyclePairedNormalFrames l H
    (ginibreFrameTensorPhysicalPrefix_isUnit x) (ginibreFrameTensorPhysicalPrefix_mass x)
  have hGrade := det_ginibrePhysicalGradeSite_one_eq_specialRadialFactor hL a z x R y T Z ε hz V hV hProj Q₀ hQ₀
  let D := S*ginibreFlavoredCycleDifference l*S⁻¹
  have hEq := det_ginibrePhysicalResidual_eq_pairedCompression hL x R y a T Z ε Q₀ Y₀ R₀ hQ₀ hY₀ 1
  have hTransfer := ginibreRingCutAmplitudeTransfer_eq_physical x
  have hD : (ginibreRingFlavoredFrameDifference (ginibreFramePhysicalPrefix x)).submatrix e e=D :=
    ginibreRingFlavoredFrameDifference_in_modes _
  let B₀ := (ginibreRingFlavorDiagonal (fun i ↦ R i*(y i).val)).submatrix e e
  let Θ := (ginibreRingThetaMatrix (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x)).submatrix e e
  let K := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks (ginibrePhysicalFrameBackward x)
    (ginibrePhysicalFrameForward x) y)).submatrix e e
  let M₀ := (ginibreRingResidualBySite Q T Z ε).submatrix e e
  let Grade (D₀ : Matrix A A ℂ) := (ginibreSpecialGradeSite B₀ Θ K D₀ M₀ a 1 Q₀).det
  have hE₀ : E=ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*
      ginibreCutVolterraMatrix (ginibreTensorTransferPrefix
        (fun i ↦ ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)))) := by
    dsimp only [E]
    rw [hTransfer]
  have hGrade' : Grade ((ginibreRingFlavoredFrameDifference (ginibreFramePhysicalPrefix x)).submatrix e e)=
      ginibreRingSpecialRadialFactor z (a • (1:M)+T) Q V R y := hGrade
  rw [← hGrade',hD]
  let V₁ := Matrix.fromBlocks Q₀ 0 0 Y₀
  have hEq' : Grade D = (‖(Y₀ᴴ*D*Q₀).det‖^2:ℝ) •
      (V₁ᴴ*((G+E).submatrix ee ee)*V₁).det := by
    rw [hE₀,← one_smul ℂ (ginibreResidualOffDiagonal _)]
    exact hEq
  rw [hEq',Complex.real_smul,Complex.ofReal_pow]
  have hRaw := det_ginibreCyclePairedBorder_raw l H (ginibreFrameTensorPhysicalPrefix_isUnit x)
    ((G+E).submatrix ee ee) Q₀ Y₀ R₀ hQ₀ hY₀
  exact hRaw.trans (congrArg (((l+1:ℕ):ℂ)^(2*Fintype.card P) * ·) hDet)

private theorem crossover_rawBorder_scale_cancel (B L G C : ℂ) (hL : L≠0) :
    L*B/(L*G*C)=C⁻¹*(B/G) := by
  simp only [div_eq_mul_inv,mul_inv]
  calc
    _ = (L*L⁻¹)*(C⁻¹*(B*G⁻¹)) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ hL,one_mul]

set_option maxHeartbeats 3000000 in
theorem ginibreRingSpecialRadialFactor_normalized_eq_rawBorder
    (hL : 3≤l+1) (a : ℂ) (ha : ‖a‖^2<1) (z : F→ℂ) (x : X) (R : J→M) (y : J→U)
    (T Z : M) (ε : ℝ) (hz : Matrix.diagonal z=a • (1:M)+(ε:ℂ) • Z)
    (V : Matrix (J×F) (Fin ((k+1)*l)) ℂ) (hV : Vᴴ*V=1) :
    let Q := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    V*Vᴴ+Q*Qᴴ=1 →
    let G := ginibreRingUngaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R y a
    let E := ginibreResidualOffDiagonal (ginibreRingResidualBySite Q T Z ε*ginibreRingCutAmplitudeTransfer Q)
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
    let r := ((1-‖a‖^2:ℝ):ℂ)
    ginibreRingSpecialRadialFactor z (a • (1:M)+T) Q V R y/
        (ginibreTangentFourierDeterminant l (‖a‖^2):ℂ)^Fintype.card P =
      (((2/3:ℂ)*r)^Fintype.card P)*((crossoverPhysicalRawBorder x (G+E)).det/G₀.det) := by
  intro Q hProj G E G₀ r
  have h := det_ginibreRingSpecialRadialFactor_eq_rawBorder hL a z x R y T Z ε hz V hV hProj
  have hCal := ginibreFlatScalarJacobi_calibration l (k+1) a ha
  change ((l+1:ℕ):ℂ)^(2*Fintype.card P)*G₀.det*((3/2:ℂ)*r⁻¹)^Fintype.card P=_
    at hCal
  have hr : r≠0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr ha).ne'
  have hLab : (((l+1:ℕ):ℂ)^(2*Fintype.card P))≠0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l))
  have hRec : (((3/2:ℂ)*r⁻¹)^Fintype.card P)⁻¹=(((2/3:ℂ)*r)^Fintype.card P) := by
    rw [← inv_pow,mul_inv,inv_inv]
    norm_num
  rw [h,← hCal,crossover_rawBorder_scale_cancel _ _ _ _ hLab,hRec]

end NHBandPoisson
