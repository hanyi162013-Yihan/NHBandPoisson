module

public import NHBandPoisson.GinibreRingFrameRowMean
public import NHBandPoisson.GinibreRingAugmentedGauge
public import NHBandPoisson.GinibreCycleEdgeJacobian

/-! Ring block rows of the conjugated cycle difference and of its
two-edge mean factor. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ} {C : Type*}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "p" => Equiv.symm (finRotate (l+1))
local notation "n" => finRotate (l+1)

def ginibreRingSpatialFrameDiagonal (H : J → M) : Matrix I I ℂ :=
  (Matrix.blockDiagonal H).submatrix (Equiv.prodComm J F) (Equiv.prodComm J F)

def ginibreRingSpatialCycleDifference (l k : ℕ) : Matrix (Fin (l+1)×Fin k) (Fin (l+1)×Fin k) ℂ :=
  ((1:Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (ginibreForwardShiftComplex (l+1)-1)).submatrix
    (Equiv.prodComm (Fin (l+1)) (Fin k)) (Equiv.prodComm (Fin (l+1)) (Fin k))

def ginibreRingFrameDifference (H : J → M) : Matrix I I ℂ :=
  (ginibreRingSpatialFrameDiagonal H)ᴴ*ginibreRingSpatialCycleDifference l k*
    ((ginibreRingSpatialFrameDiagonal H)ᴴ)⁻¹

def ginibreRingSpatialTheta (H : J → M) : Matrix I I ℂ :=
  fun i j ↦ ginibreRingLocalTheta (fun s ↦ (H s)⁻¹*H (p s)) (fun s ↦ (H s)⁻¹*H (n s))
    i.1 j.1 i.2 j.2

theorem ginibreRingSpatialFrameDiagonal_rows_mul (H : J → M) (W : Matrix I C ℂ) (i : J) :
    ginibreRingBlockRows (ginibreRingSpatialFrameDiagonal H*W) i=H i*ginibreRingBlockRows W i := by
  ext a c
  change (ginibreRingSpatialFrameDiagonal H*W) (i,a) c=(H i*ginibreRingBlockRows W i) a c
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [ginibreRingSpatialFrameDiagonal,Matrix.submatrix_apply,Equiv.prodComm_apply,
    Prod.swap,Matrix.blockDiagonal_apply,ginibreRingBlockRows,id_eq,ite_mul,zero_mul,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem ginibreRingSpatialFrameDiagonal_adjoint (H : J → M) :
    (ginibreRingSpatialFrameDiagonal H)ᴴ=ginibreRingSpatialFrameDiagonal (fun i ↦ (H i)ᴴ) := by
  simp only [ginibreRingSpatialFrameDiagonal,Matrix.conjTranspose_submatrix,
    Matrix.blockDiagonal_conjTranspose]

theorem ginibreRingSpatialFrameDiagonal_mul (H G : J → M) :
    ginibreRingSpatialFrameDiagonal H*ginibreRingSpatialFrameDiagonal G=
      ginibreRingSpatialFrameDiagonal (fun i ↦ H i*G i) := by
  simp only [ginibreRingSpatialFrameDiagonal,Matrix.submatrix_mul_equiv,Matrix.blockDiagonal_mul]

theorem ginibreRingSpatialFrameDiagonal_one :
    ginibreRingSpatialFrameDiagonal (fun _ : J ↦ (1:M))=1 := by
  change (Matrix.blockDiagonal (1:J → M)).submatrix _ _=1
  rw [Matrix.blockDiagonal_one,Matrix.submatrix_one_equiv]

theorem ginibreRingSpatialFrameDiagonal_inv (H : J → M) (hH : ∀ i, IsUnit (H i).det) :
    (ginibreRingSpatialFrameDiagonal H)⁻¹=ginibreRingSpatialFrameDiagonal (fun i ↦ (H i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [ginibreRingSpatialFrameDiagonal_mul]
  simp only [Matrix.mul_nonsing_inv _ (hH _),ginibreRingSpatialFrameDiagonal_one]

private theorem forwardShift_entry (i j : J) :
    ginibreForwardShiftComplex (l+1) i j=if n i=j then 1 else 0 := by
  change (if some (n i)=some j then (1:ℂ) else 0)=_
  simp only [Option.some.injEq]

theorem ginibreRingSpatialCycleDifference_rows_mul (W : Matrix I C ℂ) (i : J) :
    ginibreRingBlockRows (ginibreRingSpatialCycleDifference l k*W) i=
      ginibreRingBlockRows W (n i)-ginibreRingBlockRows W i := by
  ext a c
  change (ginibreRingSpatialCycleDifference l k*W) (i,a) c=W (n i,a) c-W (i,a) c
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [ginibreRingSpatialCycleDifference,Matrix.submatrix_apply,Equiv.prodComm_apply,
    Prod.swap,Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.sub_apply,ite_mul,zero_mul,one_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  simp only [sub_mul,Finset.sum_sub_distrib,forwardShift_entry,Matrix.one_apply,
    ite_mul,zero_mul,one_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem ginibreRingFrameDifference_rows_mul (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (W : Matrix I C ℂ) (i : J) :
    ginibreRingBlockRows (ginibreRingFrameDifference H*W) i=
      ginibreFrameEdgeDiff n H (ginibreRingBlockRows W) i := by
  have hA (j : J) : IsUnit ((H j)ᴴ).det := by rw [Matrix.det_conjTranspose]; exact (hH j).star
  simp only [ginibreRingFrameDifference,ginibreRingSpatialFrameDiagonal_adjoint,
    ginibreRingSpatialFrameDiagonal_inv _ hA,Matrix.mul_assoc,ginibreRingSpatialFrameDiagonal_rows_mul,
    ginibreRingSpatialCycleDifference_rows_mul,ginibreFrameEdgeDiff]

theorem ginibreRingSpatialTheta_rows_mul (H : J → M) (W : Matrix I C ℂ) (i : J) :
    let g (j : J) := (H j)⁻¹*H (p j)
    let h (j : J) := (H j)⁻¹*H (n j)
    ginibreRingBlockRows (ginibreRingSpatialTheta H*W) i=
      ginibreLocalSpecialThetaLeft (g i) (h i)*ginibreRingBlockRows W (p i)+
      ginibreLocalSpecialThetaRight (g i) (h i)*ginibreRingBlockRows W i := by
  intro g h
  ext a c
  change (ginibreRingSpatialTheta H*W) (i,a) c=_
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [ginibreRingSpatialTheta,ginibreRingLocalTheta,Matrix.add_apply,Matrix.ite_apply,
    Matrix.zero_apply,add_mul,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.mul_apply,
    ginibreRingBlockRows,Matrix.submatrix_apply,id_eq,g,h]

theorem ginibreRingSpatialScalarRegression_eq_theta_mul_difference (hL : 3≤l+1)
    (H : J → M) (hH : ∀ i, IsUnit (H i).det)
    (hS : ∀ i, IsUnit (ginibreFrameSmoothedMass n H i).det)
    {c : ℂ} (hc : c≠0) :
    let V := c • ginibreRingAmplitudeFrameFromHeights H
    (1:Matrix I I ℂ)-ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V (1:M)=
      ginibreRingSpatialTheta H*ginibreRingFrameDifference H := by
  intro V
  have hV (i : J) : IsUnit (flagConstraintCovariance (ginibreRingAmplitudeActive i)
    (ginibreRingAmplitudeFrameFromHeights H)).det := by
    rw [ginibreRingAmplitudeFrame_constraintGram hL]
    exact hS i
  dsimp only [V]
  rw [ginibreRingAmplitudeFrame_scalarMean_smul_frame _ hc hV]
  let P := ginibreAmbientFlagMean ginibreRingAmplitudeBlock ginibreRingAmplitudeActive
    (ginibreRingAmplitudeFrameFromHeights H) (1:M)
  have h (i : J) : ginibreRingBlockRows (((1:Matrix I I ℂ)-P)*(1:Matrix I I ℂ)) i =
      ginibreRingBlockRows ((ginibreRingSpatialTheta H*ginibreRingFrameDifference H)*(1:Matrix I I ℂ)) i := by
    rw [ginibreRingAmplitudeFrame_scalarMean_factor hL H hH _ i (hS i),Matrix.mul_assoc,
      ginibreRingSpatialTheta_rows_mul,ginibreRingFrameDifference_rows_mul H hH,
      ginibreRingFrameDifference_rows_mul H hH]
  ext ⟨i,a⟩ j
  simpa only [Matrix.mul_one,ginibreRingBlockRows,Matrix.submatrix_apply,id_eq] using
    congrArg (fun B : Matrix F I ℂ ↦ B a j) (h i)

end NHBandPoisson
