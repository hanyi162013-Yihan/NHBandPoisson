module

public import NHBandPoisson.GinibreLocalSpecialCoefficients
public import NHBandPoisson.GinibrePeriodicSparseNorm
public import NHBandPoisson.GinibreFlatAugmentedFlavorNorm
public import NHBandPoisson.UnitaryHaarSymmetries

/-! The gauged augmented operator in the relative frame, unitary and
radial coordinates on the cycle. Each entry uses one or two adjacent sites. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => (J × (F × F))
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix I I ℂ
local notation "U" => ComplexUnitary F
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def ginibreRingLocalTheta (g h : J → M) (i j : J) : M :=
  (if j=prev i then ginibreLocalSpecialThetaLeft (g i) (h i) else 0)+
    if j=i then ginibreLocalSpecialThetaRight (g i) (h i) else 0

def ginibreRingRelativeUnitary (u : J → U) (i j : J) : M :=
  (u i).val*(u j).valᴴ

@[simp] theorem ginibreRingRelativeUnitary_self (u : J → U) (i : J) :
    ginibreRingRelativeUnitary u i i=1 := Unitary.mul_star_self_of_mem (u i).property

def ginibreRingGaugedEdgeMatrix (g h : J → M) (u : J → U) : A :=
  let B (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
  fun i j ↦
    (if i.1=j.1 then B (next i.1) (Sum.inl i.2.1) (Sum.inl j.2.1) *
        ginibreRingRelativeUnitary u i.1 (next i.1) i.2.2 j.2.2+
      B i.1 (Sum.inr i.2.1) (Sum.inr j.2.1)*(1:M) i.2.2 j.2.2 else 0)+
    (if j.1=next i.1 then B j.1 (Sum.inl i.2.1) (Sum.inr j.2.1) *
      ginibreRingRelativeUnitary u i.1 j.1 i.2.2 j.2.2 else 0)+
    (if j.1=prev i.1 then B i.1 (Sum.inr i.2.1) (Sum.inl j.2.1)*(1:M) i.2.2 j.2.2 else 0)

def ginibreRingGaugedAugmented (g h R : J → M) (u : J → U) (a : ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  fun i j ↦ match i,j with
  | .inl i,.inl j => if i.1=j.1 ∧ i.2.1=j.2.1 then R i.1 i.2.2 j.2.2 else 0
  | .inl i,.inr j => a*ginibreRingLocalTheta g h i.1 j.1 i.2.1 j.2.1*(1:M) i.2.2 j.2.2
  | .inr i,.inl j => (-star a)*star (ginibreRingLocalTheta g h j.1 i.1 j.2.1 i.2.1)*
      ginibreRingRelativeUnitary u i.1 j.1 i.2.2 j.2.2
  | .inr i,.inr j => ginibreRingGaugedEdgeMatrix g h u i j

def ginibreRingAugmentedSite (i : I ⊕ I) : J :=
  i.elim Prod.fst Prod.fst

private theorem ginibre_ring_far_ne {i j : J} (h : 1<cyclicBlockDistance i j) :
    i≠j ∧ j≠next i ∧ j≠prev i := by
  refine ⟨fun he ↦ ?_,fun he ↦ ?_,fun he ↦ ?_⟩
  · simp [he,cyclicBlockDistance_self] at h
  · exact (not_le_of_gt h) (by rw [he]; exact cyclicBlockDistance_finRotate_le i)
  · have hi : next j=i := by rw [he,Equiv.apply_symm_apply]
    exact (not_le_of_gt h) (by
      rw [cyclicBlockDistance_comm]
      simpa only [hi] using cyclicBlockDistance_finRotate_le j)

theorem ginibreBandedWithin_ringGaugedAugmented (g h R : J → M) (u : J → U) (a : ℂ) :
    ginibreBandedWithin (fun i j ↦ cyclicBlockDistance
      (ginibreRingAugmentedSite (k:=k) i) (ginibreRingAugmentedSite j)) 1
      (ginibreRingGaugedAugmented g h R u a) := by
  rintro (i|i) (j|j) hij <;>
    change 1<cyclicBlockDistance i.1 j.1 at hij
  · have he := (ginibre_ring_far_ne hij).1
    simp only [ginibreRingGaugedAugmented,he,false_and,ite_false]
  · obtain ⟨he,_,hp⟩ := ginibre_ring_far_ne hij
    simp only [ginibreRingGaugedAugmented,ginibreRingLocalTheta,he.symm,hp,ite_false,add_zero,
      Matrix.zero_apply,mul_zero,zero_mul]
  · rw [cyclicBlockDistance_comm] at hij
    obtain ⟨he,_,hp⟩ := ginibre_ring_far_ne hij
    simp only [ginibreRingGaugedAugmented,ginibreRingLocalTheta,he.symm,hp,ite_false,add_zero,
      Matrix.zero_apply,mul_zero,zero_mul,star_zero]
  · obtain ⟨he,hn,hp⟩ := ginibre_ring_far_ne hij
    simp only [ginibreRingGaugedAugmented,ginibreRingGaugedEdgeMatrix,he,hn,hp,ite_false,add_zero]

def ginibreRingAugmentedTensorEquiv (l k : ℕ) :
    ((Fin (l+1) ⊕ Fin (l+1)) × (Fin k × Fin k)) ≃
      ((Fin (l+1) × (Fin k × Fin k)) ⊕ (Fin (l+1) × (Fin k × Fin k))) :=
  Equiv.sumProdDistrib _ _ _

private theorem ginibreForwardShiftComplex_entry (i j : J) :
    ginibreForwardShiftComplex (l+1) i j=if j=next i then 1 else 0 := by
  change (if (some (next i) : Option J)=some j then (1:ℂ) else 0)=_
  simp only [show ((some (next i) : Option J)=some j) ↔ j=next i from
    ⟨fun h ↦ (Option.some.inj h).symm,fun h ↦ congrArg some h.symm⟩]

private theorem ginibreForwardShiftComplex_transpose_entry (i j : J) :
    (ginibreForwardShiftComplex (l+1)).transpose i j=if j=prev i then 1 else 0 := by
  rw [Matrix.transpose_apply,ginibreForwardShiftComplex_entry]
  by_cases h : j=prev i
  · have he : i=next j := by rw [h,Equiv.apply_symm_apply]
    rw [ite_eq_left he,ite_eq_left h]
  · have he : i≠next j := fun hh ↦ h (((Equiv.symm_apply_eq _).mpr hh).symm)
    rw [ite_eq_right he,ite_eq_right h]

private theorem ginibreRingLocalTheta_flat_entry (i j : J) (c d : F) :
    ginibreRingLocalTheta (fun _ ↦ (1:M)) (fun _ ↦ 1) i j c d=
      ginibreFlatEdgeTheta (l+1) i j*(1:M) c d := by
  unfold ginibreRingLocalTheta ginibreFlatEdgeTheta
  rw [Matrix.smul_apply,Matrix.sub_apply,ginibreForwardShiftComplex_transpose_entry,Matrix.one_apply,
    Matrix.add_apply]
  simp only [show i=j ↔ j=i from eq_comm,ginibreLocalSpecialThetaLeft_flat,
    ginibreLocalSpecialThetaRight_flat,Complex.real_smul]
  split_ifs <;> simp only [Matrix.smul_apply,Matrix.zero_apply,smul_eq_mul] <;> norm_num

theorem ginibreRingGaugedEdgeMatrix_flat (u₀ : U) (i j : I) :
    ginibreRingGaugedEdgeMatrix (fun _ ↦ (1:M)) (fun _ ↦ 1) (fun _ ↦ u₀) i j=
      ginibreFlatEdgeKernel (l+1) i.1 j.1*(1:M) i.2.1 j.2.1*(1:M) i.2.2 j.2.2 := by
  have hu (p q : J) : ginibreRingRelativeUnitary (fun _ ↦ u₀) p q=1 :=
    ginibreRingRelativeUnitary_self (fun _ ↦ u₀) p
  unfold ginibreRingGaugedEdgeMatrix ginibreFlatEdgeKernel ginibreCycleAveragingComplex
  simp only [hu,ginibreLocalSpecialEdgeCovariance_flat,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Matrix.add_apply,Matrix.smul_apply,ginibreForwardShiftComplex_entry,ginibreForwardShiftComplex_transpose_entry]
  simp only [Matrix.one_apply,Complex.real_smul,smul_eq_mul]
  split_ifs <;> norm_num

set_option maxHeartbeats 4500000 in
theorem ginibreRingGaugedAugmented_flat (a : ℂ) (u₀ : U) :
    let e := ginibreRingAugmentedTensorEquiv l k
    (ginibreRingGaugedAugmented (fun _ ↦ (1:M)) (fun _ ↦ 1)
      (fun _ ↦ ((1-‖a‖^2:ℝ):ℂ) • (1:M)) (fun _ ↦ u₀) a).submatrix e e=
        ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix (F × F) (F × F) ℂ) := by
  intro e
  have hu (p q : J) : ginibreRingRelativeUnitary (fun _ ↦ u₀) p q=1 :=
    ginibreRingRelativeUnitary_self (fun _ ↦ u₀) p
  ext ⟨i,c,d⟩ ⟨j,f,g⟩
  cases i <;> cases j <;>
    simp only [Matrix.submatrix_apply,e,ginibreRingAugmentedTensorEquiv,Equiv.sumProdDistrib_apply_left,
      Equiv.sumProdDistrib_apply_right,ginibreRingGaugedAugmented,ginibreFlatAugmentedSiteEdge,
      Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂,Matrix.kronecker_apply,Matrix.smul_apply,Matrix.conjTranspose_apply,
      ginibreRingLocalTheta_flat_entry,ginibreRingGaugedEdgeMatrix_flat,hu] <;>
    simp only [Matrix.one_apply,Prod.mk.injEq,star_mul,smul_eq_mul] <;>
    split_ifs <;> simp_all only [mul_one,mul_zero,zero_mul,star_one,star_zero,and_true, true_and,
      false_and,and_false,one_mul] <;> try contradiction

end NHBandPoisson
