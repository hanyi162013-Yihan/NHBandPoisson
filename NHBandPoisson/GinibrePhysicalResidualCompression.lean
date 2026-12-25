module

public import NHBandPoisson.GinibreRingResidualInModes
public import NHBandPoisson.GinibreRingClosedFrameEnergy
public import NHBandPoisson.GinibreCycleEdgeCompressionRange
public import NHBandPoisson.GinibrePairedComplementCompression

/-! The physical special interpolation is a trailing minor of the exact
augmented residual operator on the ring. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => F×F
local notation "K" => P×Fin l
local notation "A" => K⊕P
local notation "I" => J×P
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))

set_option maxHeartbeats 3400000 in
theorem det_ginibrePhysicalSource_eq_pairedCompression
    (hL : 3≤l+1) (x : X) (R : J → M) (U : J → ComplexUnitary F) (a : ℂ)
    (M₁ : Matrix I I ℂ) (T₀ : Matrix P P ℂ) (Q Y : Matrix A K ℂ) (W : Matrix P P ℂ) :
    let H := ginibreFrameTensorPhysicalPrefix x
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A P ℂ := ginibreCycleNormalColumns l
    let N := S*v
    let N₁ := S⁻¹ᴴ*v*W
    Matrix.fromCols Q N∈Matrix.unitaryGroup A ℂ →
    Matrix.fromCols Y N₁∈Matrix.unitaryGroup A ℂ →
    let e := ginibreCycleModeToRingIndex l P
    let ee := Equiv.sumCongr e e
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(U i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let M₀ := M₁.submatrix e e
    M₀ * N = N * T₀ →
    let E := ginibreResidualOffDiagonal (M₁*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f))
    let G := ginibreRingUngaugedAugmented g h R U a
    let C := Matrix.fromBlocks Q 0 0 Y
    ∀ ω : ℂ, (ginibreSpecialGradeSite B Θ Λ D M₀ a ω Q).det =
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (Cᴴ*((G+ω • E).submatrix ee ee)*C).det := by
  intro H S v N N₁ hQ hY e ee g h B Θ Λ D f M₀ hM E G C ω
  let D₀ := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)
  let D₁ := D₀.submatrix e e
  have hQ₀ : Qᴴ*N=0 := by
    have h := Unitary.star_mul_self_of_mem hQ
    change (Matrix.fromCols Q N)ᴴ*Matrix.fromCols Q N=1 at h
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols] at h
    simpa only [← Matrix.fromBlocks_one,Matrix.toBlocks_fromBlocks₁₂] using congrArg Matrix.toBlocks₁₂ h
  have hRan : D*Q=Y*(Yᴴ*D*Q) :=
    ginibreCycleFrameDifference_range_compression l H (ginibreFrameTensorPhysicalPrefix_isUnit x) Q Y W hY
  obtain ⟨Crecover, hRecover⟩ := (ginibrePhysicalFrame_residual_and_volterra_in_modes hL x (0 : M) 0 0).2
  have hG : G.submatrix ee ee=ginibreScalarAugmentedOperator B Θ Λ a :=
    ginibreScalarAugmentedOperator_submatrix _ _ _ a e
  have hOff : E.submatrix ee ee=ginibreResidualOffDiagonal (M₀*D₁) := by
    have hMul : M₀*D₁=(M₁*D₀).submatrix e e := Matrix.submatrix_mul_equiv _ _ _ e _
    rw [hMul]
    ext (i|i) (j|j) <;> rfl
  have hSub : (G+ω • E).submatrix ee ee=G.submatrix ee ee+ω • (E.submatrix ee ee) := rfl
  rw [hSub,hG,hOff]
  exact det_ginibreSpecialGradeSite_eq_augmented B Θ Λ D M₀ D₁ a ω Q Y N Crecover T₀ hRan hQ₀ hRecover hM

theorem det_ginibrePhysicalResidual_eq_pairedCompression
    (hL : 3≤l+1) (x : X) (R : J → M) (U : J → ComplexUnitary F) (a : ℂ)
    (T Z : M) (ε : ℝ) (Q Y : Matrix A K ℂ) (W : Matrix P P ℂ) :
    let H := ginibreFrameTensorPhysicalPrefix x
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A P ℂ := ginibreCycleNormalColumns l
    let N := S*v
    let N₁ := S⁻¹ᴴ*v*W
    Matrix.fromCols Q N∈Matrix.unitaryGroup A ℂ →
    Matrix.fromCols Y N₁∈Matrix.unitaryGroup A ℂ →
    let e := ginibreCycleModeToRingIndex l P
    let ee := Equiv.sumCongr e e
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(U i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let M₁ := ginibreRingResidualBySite V T Z ε
    let M₀ := M₁.submatrix e e
    let E := ginibreResidualOffDiagonal (M₁*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f))
    let G := ginibreRingUngaugedAugmented g h R U a
    let C := Matrix.fromBlocks Q 0 0 Y
    ∀ ω : ℂ, (ginibreSpecialGradeSite B Θ Λ D M₀ a ω Q).det =
      (‖(Yᴴ*D*Q).det‖^2:ℝ) • (Cᴴ*((G+ω • E).submatrix ee ee)*C).det := by
  intro H S v N N₁ hQ hY e ee g h B Θ Λ D f V M₁ M₀ E G C ω
  exact det_ginibrePhysicalSource_eq_pairedCompression hL x R U a M₁
    ((1 : M) ⊗ₖ ((ε : ℂ) • Z) - T ⊗ₖ (1 : M)) Q Y W hQ hY
    (ginibrePhysicalFrame_residual_and_volterra_in_modes hL x T Z ε).1 ω

set_option maxHeartbeats 3400000 in
theorem exists_ginibrePhysicalSource_edge_minor
    (hL : 3≤l+1) (x : X) (R : J → M) (U : J → ComplexUnitary F) (a : ℂ)
    (M₁ : Matrix I I ℂ) (T₀ : Matrix P P ℂ) (Q Y : Matrix A K ℂ) (W : Matrix P P ℂ) :
    let H := ginibreFrameTensorPhysicalPrefix x
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A P ℂ := ginibreCycleNormalColumns l
    let N := S*v
    let N₁ := S⁻¹ᴴ*v*W
    Matrix.fromCols Q N∈Matrix.unitaryGroup A ℂ →
    Matrix.fromCols Y N₁∈Matrix.unitaryGroup A ℂ →
    let e := ginibreCycleModeToRingIndex l P
    let ee := Equiv.sumCongr e e
    let ep := (ginibrePairedComplementOrder K P).trans ee
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(U i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let M₀ := M₁.submatrix e e
    M₀ * N = N * T₀ →
    let E := ginibreResidualOffDiagonal (M₁*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f))
    let G := ginibreRingUngaugedAugmented g h R U a
    ∃ C : ComplexUnitary (I⊕I), ∀ ω : ℂ,
      (ginibreSpecialGradeSite B Θ Λ D M₀ a ω Q).det =
        (‖(Yᴴ*D*Q).det‖^2:ℝ) •
          ((C.valᴴ*(G+ω • E)*C.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det := by
  intro H S v N N₁ hQ hY e ee ep g h B Θ Λ D f M₀ hM E G
  obtain ⟨C,hC⟩ := exists_ginibrePairedComplement_unitary_minor e Q Y N N₁ hQ hY
  refine ⟨C,fun ω ↦ ?_⟩
  rw [hC]
  exact det_ginibrePhysicalSource_eq_pairedCompression hL x R U a M₁ T₀ Q Y W hQ hY hM ω

theorem exists_ginibrePhysicalResidual_edge_minor
    (hL : 3≤l+1) (x : X) (R : J → M) (U : J → ComplexUnitary F) (a : ℂ)
    (T Z : M) (ε : ℝ) (Q Y : Matrix A K ℂ) (W : Matrix P P ℂ) :
    let H := ginibreFrameTensorPhysicalPrefix x
    let S := ginibreCycleFrameAdjoint l H
    let v : Matrix A P ℂ := ginibreCycleNormalColumns l
    let N := S*v
    let N₁ := S⁻¹ᴴ*v*W
    Matrix.fromCols Q N∈Matrix.unitaryGroup A ℂ →
    Matrix.fromCols Y N₁∈Matrix.unitaryGroup A ℂ →
    let e := ginibreCycleModeToRingIndex l P
    let ee := Equiv.sumCongr e e
    let ep := (ginibrePairedComplementOrder K P).trans ee
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    let B := (ginibreRingFlavorDiagonal (fun i ↦ R i*(U i).val)).submatrix e e
    let Θ := (ginibreRingThetaMatrix g h).submatrix e e
    let Λ := (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h U)).submatrix e e
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    let M₁ := ginibreRingResidualBySite V T Z ε
    let M₀ := M₁.submatrix e e
    let E := ginibreResidualOffDiagonal (M₁*ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f))
    let G := ginibreRingUngaugedAugmented g h R U a
    ∃ C : ComplexUnitary (I⊕I), ∀ ω : ℂ,
      (ginibreSpecialGradeSite B Θ Λ D M₀ a ω Q).det =
        (‖(Yᴴ*D*Q).det‖^2:ℝ) •
          ((C.valᴴ*(G+ω • E)*C.val).submatrix (ep ∘ Sum.inr) (ep ∘ Sum.inr)).det := by
  intro H S v N N₁ hQ hY e ee ep g h B Θ Λ D f V M₁ M₀ E G
  exact exists_ginibrePhysicalSource_edge_minor hL x R U a M₁
    ((1 : M) ⊗ₖ ((ε : ℂ) • Z) - T ⊗ₖ (1 : M)) Q Y W hQ hY
    (ginibrePhysicalFrame_residual_and_volterra_in_modes hL x T Z ε).1

end NHBandPoisson
