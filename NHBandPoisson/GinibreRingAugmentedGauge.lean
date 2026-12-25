module

public import NHBandPoisson.GinibreRingFlavorBlocks

/-! The entrywise local operator is the unitary gauge of the ungauged
site-edge blocks used in the scalar determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "S" => (J × F)
local notation "I" => (J × (F × F))
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix I I ℂ
local notation "U" => ComplexUnitary F

def ginibreRingThetaMatrix (g h : J → M) : A :=
  ginibreRingFlavorBlocks (fun i j ↦ ginibreRingLocalTheta g h i.1 j.1 i.2 j.2 • (1:M))

def ginibreRingEdgeBlocks (g h : J → M) (u : J → U) (i j : S) : M :=
  let B (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
  let next := finRotate (l+1)
  (if i.1=j.1 then
    B (next i.1) (.inl i.2) (.inl j.2) • (u (next i.1)).valᴴ+
      B i.1 (.inr i.2) (.inr j.2) • (u i.1).valᴴ else 0)+
  (if j.1=next i.1 then B j.1 (.inl i.2) (.inr j.2) • (u j.1).valᴴ else 0)+
  (if j.1=next.symm i.1 then B i.1 (.inr i.2) (.inl j.2) • (u i.1).valᴴ else 0)

def ginibreRingUngaugedAugmented (g h R : J → M) (u : J → U) (a : ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  ginibreScalarAugmentedOperator (ginibreRingFlavorDiagonal (fun i ↦ R i*(u i).val))
    (ginibreRingThetaMatrix g h) (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h u)) a

def ginibreRingSiteFlavorUnitary (u : J → U) : ComplexUnitary I :=
  ⟨ginibreRingFlavorDiagonal (fun i ↦ (u i).val),ginibreRingFlavorDiagonal_mem_unitary u⟩

theorem ginibreRingSiteFlavor_mul_edgeBlocks (g h : J → M) (u : J → U) :
    (ginibreRingSiteFlavorUnitary u).val*ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h u)=
      ginibreRingGaugedEdgeMatrix g h u := by
  change ginibreRingFlavorDiagonal (fun i ↦ (u i).val)*
    ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h u)=_
  rw [ginibreRingFlavorDiagonal_mul_blocks]
  ext ⟨i,c,d⟩ ⟨j,f,e⟩
  let B (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
  let p := finRotate (l+1)
  have hu (i : J) : (u i).val*(u i).valᴴ=1 := Unitary.mul_star_self_of_mem (u i).property
  unfold ginibreRingFlavorBlocks ginibreRingEdgeBlocks ginibreRingGaugedEdgeMatrix
    ginibreRingRelativeUnitary
  simp only [Matrix.mul_add,mul_ite,Matrix.mul_zero,Matrix.mul_smul,hu,Matrix.add_apply,
    Matrix.ite_apply,Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul]

set_option maxHeartbeats 3700000 in
theorem ginibreRingGaugedAugmented_eq (g h R : J → M) (u : J → U) (a : ℂ) :
    ginibreRingGaugedAugmented g h R u a=
      ginibreGaugedAugmentedOperator (ginibreRingFlavorDiagonal (fun i ↦ R i*(u i).val))
        (ginibreRingThetaMatrix g h) (ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h u))
        (ginibreRingSiteFlavorUnitary u).val a := by
  let V := ginibreRingFlavorDiagonal (fun i ↦ (u i).val)
  let Θ := ginibreRingThetaMatrix g h
  let K := ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h u)
  let B := ginibreRingFlavorDiagonal (fun i ↦ R i*(u i).val)
  have hu (i : J) : (u i).val*(u i).valᴴ=1 := Unitary.mul_star_self_of_mem (u i).property
  have hB : B*Vᴴ=ginibreRingFlavorDiagonal R := by
    unfold B V
    rw [ginibreRingFlavorDiagonal_conjTranspose,ginibreRingFlavorDiagonal_mul]
    simp only [Matrix.mul_assoc,hu,Matrix.mul_one]
  have hK : V*K=ginibreRingGaugedEdgeMatrix g h u := ginibreRingSiteFlavor_mul_edgeBlocks g h u
  have hΘ : (V*Θᴴ)*Vᴴ=ginibreRingFlavorBlocks
      (fun i j ↦ star (ginibreRingLocalTheta g h j.1 i.1 j.2 i.2) •
        ginibreRingRelativeUnitary u i.1 j.1) := by
    unfold V Θ ginibreRingThetaMatrix ginibreRingRelativeUnitary
    rw [ginibreRingFlavorDiagonal_conjTranspose,ginibreRingFlavorBlocks_conjTranspose,
      ginibreRingFlavorDiagonal_mul_blocks,ginibreRingFlavorBlocks_mul_diagonal]
    simp only [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one]
  change _=ginibreGaugedAugmentedOperator B Θ K V a
  unfold ginibreGaugedAugmentedOperator
  rw [hB,hK,hΘ]
  ext (⟨i,c,d⟩|⟨i,c,d⟩) (⟨j,f,e⟩|⟨j,f,e⟩)
  · change (if i=j ∧ c=f then R i d e else 0)=(ginibreRingFlavorDiagonal R) (i,c,d) (j,f,e)
    simp only [ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks,Matrix.ite_apply,Matrix.zero_apply,
      Prod.mk.injEq]
  · change a*ginibreRingLocalTheta g h i j c f*(1:M) d e=
      a • (ginibreRingLocalTheta g h i j c f • (1:M) d e)
    simp only [smul_eq_mul,mul_assoc]
  · change (-star a)*star (ginibreRingLocalTheta g h j i f c)*ginibreRingRelativeUnitary u i j d e=
      (-star a) • (star (ginibreRingLocalTheta g h j i f c) • ginibreRingRelativeUnitary u i j d e)
    simp only [smul_eq_mul,mul_assoc]
  · rfl

theorem det_ginibreRingGaugedAugmented_eq_ungauged (g h R : J → M) (u : J → U) (a : ℂ) :
    (ginibreRingGaugedAugmented g h R u a).det=(ginibreRingUngaugedAugmented g h R u a).det := by
  rw [ginibreRingGaugedAugmented_eq]
  exact det_ginibreGaugedAugmentedOperator _ _ _ (ginibreRingSiteFlavorUnitary u) a

end NHBandPoisson
