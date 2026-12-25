module

public import NHBandPoisson.GinibreRingFrameModeReadout
public import NHBandPoisson.GinibreRingFrameVolterra
public import NHBandPoisson.GinibreFrameTensorNormalization
public import NHBandPoisson.GinibreTensorVolterra

/-! The actual Volterra matrix in the residual circle estimate is the
cut-cycle inverse of the same normalized frame used in the coarea operator. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "A" => J×(F×F)
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)

theorem ginibreFramePhysicalPrefix_isUnit_det (x : X) (i : J) :
    IsUnit (ginibreFramePhysicalPrefix x i).det := by
  let H := ginibreFrameAnchoredPrefix x
  have hH (j : J) : IsUnit (H j) := (ginibreFrameActualTangentPrefix x j).isUnit
  have hS := ginibreFrameMassRoot_posDef l H hH
  change IsUnit (((ginibreFrameMassRoot l H)⁻¹)*H i).det
  exact (Matrix.isUnit_iff_isUnit_det _).mp (hS.inv.isUnit.mul (hH i))

theorem ginibreCutVolterra_physicalPrefix_eq_transfer (x : X) :
    let H := ginibreFramePhysicalPrefix x
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    (ginibreCutVolterraMatrix H ⊗ₖ (1:M)).submatrix layout layout =
      ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f) := by
  intro H f
  ext ⟨i,a,b⟩ ⟨j,c,d⟩
  rw [ginibreTensorCutVolterra_apply]
  change ginibreCutVolterraMatrix H (i,a) (j,c)*(1:M) b d =
    ginibreCutVolterraMatrix (ginibreTransferPrefix f) (i,a) (j,c)*(1:M) b d
  unfold ginibreCutVolterraMatrix
  by_cases hij : j < i
  · simp only [hij,ite_true,← Matrix.conjTranspose_mul]
    rw [ginibreFramePhysicalPrefix_relative,
      ginibreTransferPrefix_eq_actualTangentPrefix,ginibreTransferPrefix_eq_actualTangentPrefix]
    rfl
  · simp only [hij,ite_false]

theorem ginibrePhysicalCutVolterra_mul_frameDifference (x : X) :
    let H := ginibreFramePhysicalPrefix x
    let f (i : J) := ginibreFrameTriangularUnit (ginibreFrameClosedTangentField x i)
    let R := ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)
    let D := ginibreRingFlavoredFrameDifference H
    let c := ginibreRingFrameNormalScale l
    let V := ((c • ginibreRingAmplitudeFrameFromHeights H) ⊗ₖ (1:M)).submatrix layout id
    ∃ C : Matrix (F×F) A ℂ, R*D=1+V*C := by
  intro H f R D c V
  let C₀ := (H 0)⁻¹ᴴ*ginibreRingBlockRows (1:Matrix I I ℂ) 0
  let C := ((-(c⁻¹) • C₀) ⊗ₖ (1:M)).submatrix id layout
  have hc : c≠0 := ginibreRingFrameNormalScale_ne_zero _
  refine ⟨C,?_⟩
  change ginibreCutVolterraMatrix (ginibreTensorTransferPrefix f)*
    (ginibreRingFrameDifference H ⊗ₖ (1:M)).submatrix layout layout=
      1+((c • ginibreRingAmplitudeFrameFromHeights H) ⊗ₖ (1:M)).submatrix layout id*
        ((-(c⁻¹) • C₀) ⊗ₖ (1:M)).submatrix id layout
  rw [← ginibreCutVolterra_physicalPrefix_eq_transfer x,Matrix.submatrix_mul_equiv,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,
    ginibreRingCutVolterra_mul_frameDifference H (ginibreFramePhysicalPrefix_isUnit_det x)]
  let V₀ := ginibreRingAmplitudeFrameFromHeights H
  have hL : (((1:Matrix I I ℂ)-V₀*C₀) ⊗ₖ (1:M)).submatrix layout layout=
      1-((V₀*C₀) ⊗ₖ (1:M)).submatrix layout layout := by
    rw [ginibreSub_kronecker,Matrix.one_kronecker_one]
    change ((1:Matrix (I×F) (I×F) ℂ).submatrix layout layout)-
      ((V₀*C₀) ⊗ₖ (1:M)).submatrix layout layout=_
    rw [Matrix.submatrix_one_equiv]
  rw [hL,← Matrix.submatrix_mul _ _ layout id layout Function.bijective_id]
  have hC : (c • V₀)*(-(c⁻¹) • C₀)=-(V₀*C₀) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_neg,mul_inv_cancel₀ hc,neg_one_smul]
  rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,hC,← neg_one_smul ℂ (V₀*C₀),Matrix.smul_kronecker]
  change 1-((V₀*C₀) ⊗ₖ (1:M)).submatrix layout layout=
    1+(-1:ℂ) • ((V₀*C₀) ⊗ₖ (1:M)).submatrix layout layout
  rw [neg_one_smul,sub_eq_add_neg]

end NHBandPoisson
