module

public import NHBandPoisson.CrossoverArcPhysicalSpecial
public import NHBandPoisson.CrossoverArcAmplitudeMeanNormal
public import NHBandPoisson.GinibreRingSpecialEdgeCompression

/-! Positive scalar heights factor the input covariance in the actual
spatial companion determinant through the physical ring difference. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin 1
local notation "I" => J×F
local notation "A" => J×(F×F)
local notation "P" => Fin l
local notation "M" => Matrix F F ℂ
local notation "layout" => Equiv.symm (Equiv.prodAssoc J F F)

def crossoverArcRankOneFlavorLayout (l : ℕ) : (Fin (l+1)×(Fin 1×Fin 1))≃(Fin (l+1)×Fin 1) :=
  (Equiv.prodAssoc (Fin (l+1)) (Fin 1) (Fin 1)).symm.trans
    (Equiv.prodUnique (Fin (l+1)×Fin 1) (Fin 1))

private theorem submatrix_sum_crossoverArcRankOneScalar (E : J→Matrix I I ℂ) (X : J→M) :
    let e := crossoverArcRankOneFlavorLayout l
    (∑ i : J,X i 0 0 • E i).submatrix e e=(∑ i : J,E i ⊗ₖ X i).submatrix layout layout := by
  intro e
  ext ⟨i,a,r⟩ ⟨j,b,s⟩
  have hr : r=0 := Subsingleton.elim _ _
  have hs : s=0 := Subsingleton.elim _ _
  subst r s
  change (∑ c : J,X c 0 0 • E c) (i,a) (j,b)=(∑ c : J,E c ⊗ₖ X c) ((i,a),0) ((j,b),0)
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

set_option maxHeartbeats 3200000 in
theorem det_ginibreFormalSpatialRankOneSpecial_eq_heightEdgeCompression (hL : 3≤l+1)
    (H : J→M) (hH : ∀ i,IsUnit (H i).det)
    (hS : ∀ i,IsUnit (ginibreFrameSmoothedMass (finRotate (l+1)) H i).det)
    {c : ℂ} (hc : c≠0) (L U : Matrix I P ℂ)
    (a z : J→ℂ) (R : J→M) (Y : J→ComplexUnitary F) :
    let e := crossoverArcRankOneFlavorLayout l
    let Q := c • ginibreRingAmplitudeFrameFromHeights H
    let V := L.submatrix e id
    let W := U.submatrix e id
    let X (i : J) := R i*(Y i).val
    let g (i : J) := (H i)⁻¹*H ((finRotate (l+1)).symm i)
    let h (i : J) := (H i)⁻¹*H (finRotate (l+1) i)
    let B := ginibreRingFlavorDiagonal X
    let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y)
    let D := ginibreRingFlavoredFrameDifference H
    let Z := (crossoverArcAmbientRankOneSource Q a z).submatrix e e
    let T := Vᴴ*Z*W
    (ginibreFormalSpecialMatrix (RingHom.id ℂ)
      (ginibreSpatialProjectedFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive Q L U
        (fun i ↦ crossoverRankOneScalarMatrix (a i)) (Matrix.diagonal (fun i : I ↦ z i.1)))
      (fun _ : F ↦ 0) (fun i ↦ Lᴴ*ginibreRingAmplitudeBlock i*L)
      (fun i ↦ flagComplementCovariance (ginibreRingAmplitudeActive i) Q U)
      X (fun i ↦ (Y i).valᴴ)).det=
      (Matrix.fromBlocks (Vᴴ*B*V) T (-Tᴴ) (Wᴴ*(Dᴴ*K*D)*W)).det := by
  intro e Q V W X g h B K D Z T
  let B₀ := ∑ i : J,X i 0 0 • ginibreRingAmplitudeBlock (k:=1) i
  let C₀ := ∑ i : J,(Y i).valᴴ 0 0 • flagRowResidualCovariance (ginibreRingAmplitudeActive i) Q
  let S₀ := crossoverArcAmbientRankOneSource Q a z
  have hB : B₀.submatrix e e=B := by
    rw [submatrix_sum_crossoverArcRankOneScalar]
    exact ginibreRingAmplitudeFlavorDiagonal X
  have hC : C₀.submatrix e e=Dᴴ*K*D := by
    rw [submatrix_sum_crossoverArcRankOneScalar]
    exact ginibreRingFlavorConditionalCovariance_eq_edge hL H hH hS hc Y
  rw [det_ginibreFormalSpatialRankOneSpecial_eq_ambientCompression]
  change (Matrix.fromBlocks (Lᴴ*B₀*L) (Lᴴ*S₀*U) (-(Lᴴ*S₀*U)ᴴ) (Uᴴ*C₀*U)).det=_
  simp only [T,V,W,Z,← hB,← hC,S₀,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

end NHBandPoisson
