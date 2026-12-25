module

public import NHBandPoisson.GinibreRingLocalAugmented
public import NHBandPoisson.GinibreScalarAugmentedGauge

/-! Multiplication by the common sitewise flavor gauge acts inside each
spatial block of the augmented operator. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "S" => (J × F)
local notation "I" => (J × (F × F))
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix I I ℂ
local notation "U" => ComplexUnitary F

def ginibreRingFlavorBlocks (X : S → S → M) : A :=
  fun i j ↦ X (i.1,i.2.1) (j.1,j.2.1) i.2.2 j.2.2

def ginibreRingFlavorDiagonal (X : J → M) : A :=
  ginibreRingFlavorBlocks fun i j ↦ if i=j then X i.1 else 0

theorem ginibreRingFlavorDiagonal_mul_blocks (X : J → M) (Y : S → S → M) :
    ginibreRingFlavorDiagonal X*ginibreRingFlavorBlocks Y=
      ginibreRingFlavorBlocks (fun i j ↦ X i.1*Y i j) := by
  ext ⟨i,a,c⟩ ⟨j,b,d⟩
  let e := Equiv.prodAssoc J F F
  rw [Matrix.mul_apply,← Equiv.sum_comp e, Fintype.sum_prod_type]
  change (∑ s : S, ∑ r : F,
    (if (i,a)=s then X i else 0) c r*Y s (j,b) r d)=_
  simp only [Matrix.ite_apply,ite_mul,Matrix.zero_apply,zero_mul,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

theorem ginibreRingFlavorBlocks_mul_diagonal (X : S → S → M) (Y : J → M) :
    ginibreRingFlavorBlocks X*ginibreRingFlavorDiagonal Y=
      ginibreRingFlavorBlocks (fun i j ↦ X i j*Y j.1) := by
  ext ⟨i,a,c⟩ ⟨j,b,d⟩
  let e := Equiv.prodAssoc J F F
  rw [Matrix.mul_apply,← Equiv.sum_comp e,Fintype.sum_prod_type]
  change (∑ s : S, ∑ r : F,
    X (i,a) s c r*(if s=(j,b) then Y s.1 else 0) r d)=_
  simp only [Matrix.ite_apply,mul_ite,Matrix.zero_apply,mul_zero,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem ginibreRingFlavorBlocks_conjTranspose (X : S → S → M) :
    (ginibreRingFlavorBlocks X)ᴴ=ginibreRingFlavorBlocks (fun i j ↦ (X j i)ᴴ) := by
  ext ⟨i,a,c⟩ ⟨j,b,d⟩
  rfl

theorem ginibreRingFlavorDiagonal_conjTranspose (X : J → M) :
    (ginibreRingFlavorDiagonal X)ᴴ=ginibreRingFlavorDiagonal (fun i ↦ (X i)ᴴ) := by
  rw [ginibreRingFlavorDiagonal,ginibreRingFlavorBlocks_conjTranspose,ginibreRingFlavorDiagonal]
  apply congrArg ginibreRingFlavorBlocks
  funext i j
  by_cases h : i=j
  · subst j
    simp
  · simp [h,Ne.symm h]

theorem ginibreRingFlavorDiagonal_mul (X Y : J → M) :
    ginibreRingFlavorDiagonal X*ginibreRingFlavorDiagonal Y=
      ginibreRingFlavorDiagonal (fun i ↦ X i*Y i) := by
  change ginibreRingFlavorDiagonal X*ginibreRingFlavorBlocks (fun i j ↦ if i=j then Y i.1 else 0)=_
  rw [ginibreRingFlavorDiagonal_mul_blocks]
  unfold ginibreRingFlavorDiagonal
  apply congrArg ginibreRingFlavorBlocks
  funext i j
  split_ifs with hi
  · rw [hi]
  · exact Matrix.mul_zero _

theorem ginibreRingFlavorDiagonal_one : ginibreRingFlavorDiagonal (fun _ ↦ (1:M))=(1:A) := by
  ext ⟨i,a,c⟩ ⟨j,b,d⟩
  unfold ginibreRingFlavorDiagonal ginibreRingFlavorBlocks
  simp only [Matrix.ite_apply,Matrix.zero_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp_all only [and_true,true_and] <;> contradiction

theorem ginibreRingFlavorDiagonal_mem_unitary (u : J → U) :
    ginibreRingFlavorDiagonal (fun i ↦ (u i).val)∈Matrix.unitaryGroup I ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,ginibreRingFlavorDiagonal_conjTranspose,ginibreRingFlavorDiagonal_mul]
  have hu (i : J) : (u i).valᴴ*(u i).val=1 := Unitary.star_mul_self_of_mem (u i).property
  simp only [hu,ginibreRingFlavorDiagonal_one]

end NHBandPoisson
