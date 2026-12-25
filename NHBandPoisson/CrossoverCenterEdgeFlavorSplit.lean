module

public import NHBandPoisson.CrossoverCenterPositiveEdge
public import NHBandPoisson.CrossoverCenterAngularEdge

/-! Diagonal spatial and flavor frame variables split the full center
gauged operator into scalar operators on pairs of eigenlines. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

/-- The scalar center site-edge matrix in real relative frame
coordinates and arbitrary complex forward phases. -/
def crossoverCenterScalarSiteEdge (u v : J → ℝ) (phase : J → ℂ) :
    Matrix (J ⊕ J) (J ⊕ J) ℂ :=
  let d (i : J) := 3*((u i)^2+1+(v i)^2)
  let A (i : J) : ℂ := ((1+(v i)^2)/d i : ℝ)
  let B (i : J) : ℂ := (u i*(v i)^2/d i : ℝ)
  let D (i : J) : ℂ := ((v i)^2*(1+(u i)^2)/d i : ℝ)
  fun i j ↦ match i,j with
  | .inl i,.inl j => if i=j then 1 else 0
  | .inl _,.inr _ => 0
  | .inr _,.inl _ => 0
  | .inr i,.inr j =>
      (if i=j then A (next i)*phase i+D i else 0)+
      (if j=next i then B j*phase i else 0)+
      (if j=prev i then B i else 0)

set_option maxHeartbeats 4500000 in
theorem crossoverLocalGaugedAugmented_center_diagonal_eq_blockDiagonal
    (u v : J → F → ℝ) (phase : J → F → ℂ) :
    let g (i : J) : M := Matrix.diagonal (fun c ↦ (u i c:ℂ))
    let h (i : J) : M := Matrix.diagonal (fun c ↦ (v i c:ℂ))
    let V (i : J) : M := Matrix.diagonal (phase i)
    let e := ginibreRingAugmentedTensorEquiv l k
    (crossoverLocalGaugedAugmented g h (fun _ ↦ 1) V 0).submatrix e e =
      Matrix.blockDiagonal (fun cd : F × F ↦
        crossoverCenterScalarSiteEdge (fun i ↦ u i cd.1)
          (fun i ↦ v i cd.1) (fun i ↦ phase i cd.2)) := by
  intro g h V e
  have hK (i : J) := ginibreLocalSpecialEdgeCovariance_real_diagonal (u i) (v i)
  ext ⟨i,c,d⟩ ⟨j,f,b⟩
  cases i <;> cases j <;>
    simp only [Matrix.submatrix_apply, e, ginibreRingAugmentedTensorEquiv,
      Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
      crossoverLocalGaugedAugmented, Matrix.blockDiagonal, Matrix.of_apply, Prod.mk.injEq,
      crossoverCenterScalarSiteEdge, zero_mul, star_zero, neg_zero]
  · by_cases h₁ : c=f <;> by_cases h₂ : d=b <;>
      simp [h₁,h₂,Matrix.one_apply]
  · simp
  · simp
  · unfold crossoverLocalGaugedEdgeMatrix
    simp only [g,h,V,hK,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂]
    by_cases h₁ : c=f <;> by_cases h₂ : d=b
    · subst f b
      simp
    · simp [h₁,h₂,Matrix.diagonal_apply_ne]
    · simp [h₁,h₂,Matrix.diagonal_apply_ne]
    · simp [h₁,h₂,Matrix.diagonal_apply_ne]

theorem det_crossoverLocalGaugedAugmented_center_diagonal
    (u v : J → F → ℝ) (phase : J → F → ℂ) :
    let g (i : J) : M := Matrix.diagonal (fun c ↦ (u i c:ℂ))
    let h (i : J) : M := Matrix.diagonal (fun c ↦ (v i c:ℂ))
    let V (i : J) : M := Matrix.diagonal (phase i)
    (crossoverLocalGaugedAugmented g h (fun _ ↦ 1) V 0).det =
      ∏ c : F, ∏ d : F,
        (crossoverCenterScalarSiteEdge (fun i ↦ u i c)
          (fun i ↦ v i c) (fun i ↦ phase i d)).det := by
  intro g h V
  rw [← Matrix.det_submatrix_equiv_self (ginibreRingAugmentedTensorEquiv l k),
    crossoverLocalGaugedAugmented_center_diagonal_eq_blockDiagonal u v phase,
    Matrix.det_blockDiagonal, Fintype.prod_prod_type]

/-- With phases flat, each spatial scalar determinant occurs once per
flavor. With positive frames flat, the same holds with the roles reversed. -/
theorem det_crossoverLocalGaugedAugmented_center_positive_diagonal (u v : J → F → ℝ) :
    let g (i : J) : M := Matrix.diagonal (fun c ↦ (u i c:ℂ))
    let h (i : J) : M := Matrix.diagonal (fun c ↦ (v i c:ℂ))
    (crossoverLocalGaugedAugmented g h (fun _ ↦ 1) (fun _ ↦ 1) 0).det =
      ∏ c : F, (crossoverCenterScalarSiteEdge (fun i ↦ u i c)
        (fun i ↦ v i c) (fun _ ↦ 1)).det^k := by
  simpa [Matrix.diagonal_one] using
    det_crossoverLocalGaugedAugmented_center_diagonal u v (fun _ _ ↦ 1)

theorem det_crossoverLocalGaugedAugmented_center_angular_diagonal (phase : J → F → ℂ) :
    (crossoverLocalGaugedAugmented (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun i ↦ Matrix.diagonal (phase i)) 0).det =
      ∏ d : F, (crossoverCenterScalarSiteEdge (fun _ ↦ 1)
        (fun _ ↦ 1) (fun i ↦ phase i d)).det^k := by
  have h := det_crossoverLocalGaugedAugmented_center_diagonal
    (k:=k) (l:=l) (fun _ _ ↦ 1) (fun _ _ ↦ 1) phase
  simp only [Complex.ofReal_one, Matrix.diagonal_one] at h
  rw [h, Finset.prod_comm]
  simp

end NHBandPoisson
