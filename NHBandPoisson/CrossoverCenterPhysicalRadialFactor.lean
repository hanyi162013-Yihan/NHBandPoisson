module

public import NHBandPoisson.CrossoverCenterPhysicalAngularReadout
public import NHBandPoisson.GinibreRingAugmentedInverse

/-! The gauged center determinant factors into exactly one radial
determinant per spatial flavor and the radial-free left edge. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix F F ℂ
local notation "I" => J×(F×F)
local notation "V" => (J×(F×F)→ℝ)
local notation "U" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem det_ginibreRingGaugedAugmented_center_radial_factor
    (g h R : J→M) (u : J→G) :
    (ginibreRingGaugedAugmented g h R u 0).det =
      (∏ i : J,(R i).det^(k+1))*(ginibreRingGaugedAugmented g h (fun _ ↦ 1) u 0).det := by
  let T (R : J→M) : Matrix I I ℂ := fun i j ↦
    if i.1=j.1 ∧ i.2.1=j.2.1 then R i.1 i.2.2 j.2.2 else 0
  let B := ginibreRingGaugedEdgeMatrix g h u
  have hBlock (R : J→M) : ginibreRingGaugedAugmented g h R u 0=Matrix.fromBlocks (T R) 0 0 B := by
    apply Matrix.ext
    rintro (i|i) (j|j) <;> simp [ginibreRingGaugedAugmented,T,B,Matrix.fromBlocks]
  let e : (F×(J×F))≃I := (Equiv.prodComm F (J×F)).trans (Equiv.prodAssoc J F F)
  have hT (R : J→M) : (T R).submatrix e e=Matrix.blockDiagonal (fun i : J×F ↦ R i.1) := by
    ext ⟨i,j,a⟩ ⟨p,q,b⟩
    rw [Matrix.blockDiagonal_apply]
    change (if j=q ∧ a=b then R j i p else 0)=(if (j,a)=(q,b) then R j i p else 0)
    simp only [Prod.ext_iff]
  have hDet (R : J→M) : (T R).det=∏ i : J,(R i).det^(k+1) := by
    rw [← Matrix.det_submatrix_equiv_self e (T R),hT,Matrix.det_blockDiagonal,Fintype.prod_prod_type]
    simp
  rw [hBlock R,hBlock (fun _ ↦ 1),Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_zero₂₁,hDet R,hDet (fun _ ↦ 1)]
  simp

theorem ginibreRingGaugedAugmented_center_div_flat_eq_leftLog (x : U) (a : G) (Z : V)
    (hZ : ginibreOrderedFinProduct (crossoverCompactDecodedChartIncrements Z)=1) (R : J→M) :
    let u := ginibreClosedHeightReadout a (crossoverCompactDecodedChartIncrements Z)
    let y := ginibreFrameCloseCoordinates (ginibreFrameQuadraticReadout x)
    (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R u 0).det /
      (ginibreRingGaugedAugmentedFlat l (k+1) 0).det =
      (∏ i : J,(R i).det^(k+1))*crossoverCenterPhysicalEdgeRatio y (crossoverCenterPhysicalAngularLog a Z) := by
  intro u y
  let e := ginibreRingAugmentedTensorEquiv l (k+1)
  let A := ginibreRingGaugedAugmentedFlat l (k+1) 0
  have hA : A.submatrix e e=ginibreFlatAugmentedSiteEdge (l+1) 0 ⊗ₖ (1:Matrix (F×F) (F×F) ℂ) :=
    ginibreRingGaugedAugmented_flat 0 (1:G)
  rw [det_ginibreRingGaugedAugmented_center_radial_factor,crossoverCenterPhysicalEdgeRatio_leftLog_eq_gauged x a Z hZ,
    ← hA,Matrix.det_submatrix_equiv_self,mul_div_assoc]

end NHBandPoisson
