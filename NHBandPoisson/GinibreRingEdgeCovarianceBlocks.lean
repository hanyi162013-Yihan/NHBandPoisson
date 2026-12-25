module

public import NHBandPoisson.GinibreRingFrameEdgeCovariance

/-! The four contributions of a selected edge pair assemble into the
ungauged cyclic edge covariance with its actual angular blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => J × F
local notation "M" => Matrix F F ℂ
local notation "p" => Equiv.symm (finRotate (l+1))
local notation "n" => finRotate (l+1)

private theorem pairEdgeRows_left (i j : J) (a b : F) :
    ginibreRingPairEdgeRows (k:=k) i (.inl a) (j,b)=(if p i=j then (1:M) a b else 0) := by
  simp [ginibreRingPairEdgeRows,ginibreRingBlockRows,Matrix.one_apply,Prod.mk.injEq,ite_and]

private theorem pairEdgeRows_right (i j : J) (a b : F) :
    ginibreRingPairEdgeRows (k:=k) i (.inr a) (j,b)=(if i=j then (1:M) a b else 0) := by
  simp [ginibreRingPairEdgeRows,ginibreRingBlockRows,Matrix.one_apply,Prod.mk.injEq,ite_and]

set_option maxHeartbeats 2500000 in
theorem ginibreRingPairEdgeRows_compress_entry
    (i j s : J) (a b : F) (C : Matrix (F⊕F) (F⊕F) ℂ) :
    ((ginibreRingPairEdgeRows (k:=k) i)ᴴ*C*ginibreRingPairEdgeRows (k:=k) i : Matrix I I ℂ) (j,a) (s,b)=
      (if j=p i ∧ s=p i then C (.inl a) (.inl b) else 0)+
      (if j=p i ∧ s=i then C (.inl a) (.inr b) else 0)+
      (if j=i ∧ s=p i then C (.inr a) (.inl b) else 0)+
      (if j=i ∧ s=i then C (.inr a) (.inr b) else 0) := by
  have hpj : p i=j ↔ j=p i := eq_comm
  have hps : p i=s ↔ s=p i := eq_comm
  have hij : i=j ↔ j=i := eq_comm
  have his : i=s ↔ s=i := eq_comm
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.conjTranspose_apply,
    pairEdgeRows_left,pairEdgeRows_right,hpj,hps,hij,his,Matrix.one_apply,apply_ite (star : ℂ → ℂ),
    star_one,star_zero,ite_mul,mul_ite,one_mul,zero_mul,mul_one,mul_zero,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Finset.sum_add_distrib,add_zero,zero_add,ite_and]
  split_ifs <;> abel

private theorem sum_edge_guard (s : J) (b : Prop) [Decidable b] (f : J → ℂ) :
    (∑ i, if i=s ∧ b then f i else 0)=if b then f s else 0 := by
  by_cases h : b <;> simp [h]

theorem ginibreRingEdgeBlocks_eq_sum_pair_compressions
    (g h : J → M) (Y : J → ComplexUnitary F) :
    let C (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
    let R (i : J) := ginibreRingPairEdgeRows (k:=k) i
    let e := (Equiv.prodAssoc J F F).symm
    ((∑ i, ((R i)ᴴ*C i*R i) ⊗ₖ (Y i).valᴴ).submatrix e e)=
      ginibreRingFlavorBlocks (ginibreRingEdgeBlocks g h Y) := by
  intro C R e
  ext ⟨j,a,c⟩ ⟨s,b,d⟩
  change (∑ i, ((R i)ᴴ*C i*R i) ⊗ₖ (Y i).valᴴ) ((j,a),c) ((s,b),d)=_
  simp only [Matrix.sum_apply,Matrix.kroneckerMap_apply,R,ginibreRingPairEdgeRows_compress_entry,
    add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
  have hp (j i : J) : j=p i ↔ i=n j := by
    constructor
    · intro h; rw [h,Equiv.apply_symm_apply]
    · intro h; rw [h,Equiv.symm_apply_apply]
  have h₀₀ (i : J) : (j=p i ∧ s=p i) ↔ i=n j ∧ j=s := by
    constructor
    · rintro ⟨h₁,h₂⟩; exact ⟨(hp _ _).mp h₁,h₁.trans h₂.symm⟩
    · rintro ⟨h₁,h₂⟩; subst i; subst s; simp
  have h₀₁ (i : J) : (j=p i ∧ s=i) ↔ i=s ∧ s=n j := by
    rw [hp]
    exact ⟨fun ⟨u,v⟩ ↦ ⟨v.symm,v.trans u⟩,fun ⟨u,v⟩ ↦ ⟨u.trans v,u.symm⟩⟩
  have h₁₀ (i : J) : (j=i ∧ s=p i) ↔ i=j ∧ s=p j := by
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
  have h₁₁ (i : J) : (j=i ∧ s=i) ↔ i=j ∧ j=s := by
    constructor
    · rintro ⟨rfl,h⟩; exact ⟨rfl,h.symm⟩
    · rintro ⟨rfl,h⟩; exact ⟨rfl,h.symm⟩
  simp only [h₀₀,h₀₁,h₁₀,h₁₁,sum_edge_guard,ginibreRingFlavorBlocks,ginibreRingEdgeBlocks,
    Matrix.ite_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply,C]
  by_cases h : j=s <;> simp only [h,ite_true,ite_false,zero_add,add_zero] <;> abel

end NHBandPoisson
