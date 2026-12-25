module

public import NHBandPoisson.GinibreRingAmplitudeComplement
public import NHBandPoisson.GinibrePhysicalFrameVolterra
public import NHBandPoisson.GinibreRingResidualTransfers

/-! The physical residual preserves the site normal, and the same
cut-cycle operator gives the exact correction on its complement. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker ComplexOrder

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

theorem ginibrePhysicalFrame_residual_and_volterra_in_modes (hL : 3≤l+1)
    (x : X) (T Z : M) (ε : ℝ) :
    let H := ginibreFramePhysicalPrefix x
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights H
    let e := ginibreCycleModeToRingIndex l P
    let S := ginibreCycleFrameAdjoint l (ginibreFrameTensorPhysicalPrefix x)
    let N : Matrix A P ℂ := S*ginibreCycleNormalColumns l
    let D := S*ginibreFlavoredCycleDifference l*S⁻¹
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let R := (ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)).submatrix e e
    let M₀ := (ginibreRingResidualBySite V T Z ε).submatrix e e
    (M₀*N=N*((1:M) ⊗ₖ ((ε:ℂ) • Z)-T ⊗ₖ (1:M))) ∧
      (∃ C : Matrix P A ℂ, R*D=1+N*C) := by
  intro H V e S N D f R M₀
  let V₀ := (V ⊗ₖ (1:M)).submatrix layout id
  have hN : V₀.submatrix e id=N := ginibreRingAmplitudeFrame_in_modes H
  have hD : (ginibreRingFlavoredFrameDifference H).submatrix e e=D :=
    ginibreRingFlavoredFrameDifference_in_modes H
  let K := (1:M) ⊗ₖ ((ε:ℂ) • Z)-T ⊗ₖ (1:M)
  have hC (i : J) : (flagConstraintCovariance (ginibreRingAmplitudeActive i) V).PosDef :=
    ginibreRingAmplitudeFrame_constraintGram_scaled_posDef hL H (ginibreFramePhysicalPrefix_isUnit_det x)
      (ginibreRingFrameNormalScale_ne_zero l) i
  have hM : ginibreRingResidualBlock V T Z ε*(V ⊗ₖ (1:M))=(V ⊗ₖ (1:M))*K :=
    ginibreRingResidualBlock_mul_frame V T Z ε hC
  constructor
  · calc
      M₀*N = (ginibreRingResidualBlock V T Z ε*(V ⊗ₖ (1:M))).submatrix (layout ∘ e) id := by
        rw [← hN]
        change ((ginibreRingResidualBlock V T Z ε).submatrix layout layout).submatrix e e*
          (((V ⊗ₖ (1:M)).submatrix layout id).submatrix e id)=_
        rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_submatrix,Function.comp_id]
      _ = N*K := by
        rw [hM,Matrix.submatrix_mul _ _ _ id id Function.bijective_id,Matrix.submatrix_id_id]
        rw [← hN]
        rfl
  · obtain ⟨C,hR⟩ := ginibrePhysicalCutVolterra_mul_frameDifference x
    refine ⟨C.submatrix id e,?_⟩
    calc
      R*D = (ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)*ginibreRingFlavoredFrameDifference H).submatrix e e := by
        rw [← hD]
        change (_ : Matrix A A ℂ)=_
        exact Matrix.submatrix_mul_equiv _ _ e e e
      _ = 1+N*C.submatrix id e := by
        rw [hR]
        change ((1:Matrix (J×P) (J×P) ℂ).submatrix e e)+(V₀*C).submatrix e e=_
        rw [Matrix.submatrix_one_equiv,Matrix.submatrix_mul _ _ e id e Function.bijective_id,hN]

end NHBandPoisson
