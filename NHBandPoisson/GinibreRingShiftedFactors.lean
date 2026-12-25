module

public import NHBandPoisson.GinibreFlatShiftedTrace
public import NHBandPoisson.GinibreLocalSpecialLinear
public import NHBandPoisson.GinibreRingLocalAugmented

/-! The gauged operator is the sum of nine fixed-offset site-edge blocks. -/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker BigOperators Fin.CommRing

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "B" => Matrix ((J⊕J) × (F×F)) ((J⊕J) × (F×F)) ℂ
local notation "U" => ComplexUnitary F
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

theorem ginibreShiftedBlockPerturbation_apply_labels {X : Type*} [Fintype X] [DecidableEq X]
    (s t : Bool) (d : J) (A : J → Matrix X X ℂ)
    (p q : Bool) (i j : J) (e f : X) :
    ginibreShiftedBlockPerturbation s t d A (ginibreSiteEdgeLabel p i,e) (ginibreSiteEdgeLabel q j,f)=
      if p=s ∧ q=t ∧ j=i+d then A i e f else 0 := by
  classical
  have he (v w : Bool) (r t : J) :
      ginibreSiteEdgeLabel v r=ginibreSiteEdgeLabel w t ↔ v=w ∧ r=t := by
    cases v <;> cases w <;> simp [ginibreSiteEdgeLabel]
  unfold ginibreShiftedBlockPerturbation
  rw [Matrix.sum_apply]
  simp only [Matrix.kronecker_apply,Matrix.single_apply,he,ite_mul,one_mul,zero_mul]
  by_cases h : p=s ∧ q=t ∧ j=i+d
  · obtain ⟨rfl,rfl,rfl⟩ := h
    rw [Finset.sum_eq_single i (fun p _ hp ↦ by simp [hp]) (by simp)]
    simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : i=b
    · subst b
      exact ite_eq_right (fun hh ↦ h ⟨hh.1.1.symm,hh.2.1.symm,hh.2.2.symm⟩)
    · exact ite_eq_right (fun hh ↦ hb hh.1.2.symm)

/-- Assemble the cyclic contributions with a readout of the
two internal factors. The tensor readout gives the gauged operator. -/
def ginibreRingShiftedFactors (read : ℂ → M → M → P) (a : ℂ)
    (R Tₗ Tᵣ K₁₁ K₁₂ K₂₁ K₂₂ V : J → M) : B :=
  ginibreShiftedBlockPerturbation true true 0 (fun i ↦ read 1 1 (R i))+
  ginibreShiftedBlockPerturbation true false (-1) (fun i ↦ read a (Tₗ i) 1)+
  ginibreShiftedBlockPerturbation true false 0 (fun i ↦ read a (Tᵣ i) 1)+
  ginibreShiftedBlockPerturbation false true 1 (fun i ↦ read (-star a) (Tₗ (next i))ᴴ (V i))+
  ginibreShiftedBlockPerturbation false true 0 (fun i ↦ read (-star a) (Tᵣ i)ᴴ 1)+
  ginibreShiftedBlockPerturbation false false 0 (fun i ↦ read 1 (K₁₁ (next i)) (V i))+
  ginibreShiftedBlockPerturbation false false 0 (fun i ↦ read 1 (K₂₂ i) 1)+
  ginibreShiftedBlockPerturbation false false 1 (fun i ↦ read 1 (K₁₂ (next i)) (V i))+
  ginibreShiftedBlockPerturbation false false (-1) (fun i ↦ read 1 (K₂₁ i) 1)

set_option maxHeartbeats 4200000 in
theorem ginibreRingGaugedAugmented_eq_shiftedFactors (hl : 3≤l+1) (g h R : J → M) (u : J → U) (a : ℂ) :
    let e := ginibreRingAugmentedTensorEquiv l k
    let Tₗ (i : J) := ginibreLocalSpecialThetaLeft (g i) (h i)
    let Tᵣ (i : J) := ginibreLocalSpecialThetaRight (g i) (h i)
    let K (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
    let V (i : J) := ginibreRingRelativeUnitary u i (next i)
    (ginibreRingGaugedAugmented g h R u a).submatrix e e=
      ginibreRingShiftedFactors (fun c A H ↦ c • (A ⊗ₖ H)) a R Tₗ Tᵣ
        (fun i ↦ (K i).toBlocks₁₁) (fun i ↦ (K i).toBlocks₁₂)
        (fun i ↦ (K i).toBlocks₂₁) (fun i ↦ (K i).toBlocks₂₂) V := by
  intro e Tₗ Tᵣ K V
  have hn (i : J) : next i=i+1 := finRotate_apply i
  have hp (i : J) : prev i=i+(-1) := by
    apply (finRotate (l+1)).injective
    rw [Equiv.apply_symm_apply,hn]
    simp
  have hNe (i : J) : i≠next i := by
    intro he
    have hOne : (0:J)=1 := add_left_cancel (by simpa only [add_zero,hn] using he)
    have hv := congrArg Fin.val hOne
    rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hEq (i j : J) : i=prev j ↔ j=next i := by
    constructor
    · intro hh
      rw [hh,Equiv.apply_symm_apply]
    · intro hh
      rw [hh,Equiv.symm_apply_apply]
  classical
  have hSub (q : Bool) (i : J) (c d : F) :
      e (ginibreSiteEdgeLabel q i,(c,d))=
        if q then Sum.inl (i,(c,d)) else Sum.inr (i,(c,d)) := by cases q <;> rfl
  have hByCases (p q : Bool) (i j : J) (c d f g' : F) :
      let L := (ginibreRingGaugedAugmented g h R u a).submatrix e e
      let T := ginibreRingShiftedFactors (fun c A H ↦ c • (A ⊗ₖ H)) a R Tₗ Tᵣ
        (fun i ↦ (K i).toBlocks₁₁) (fun i ↦ (K i).toBlocks₁₂)
        (fun i ↦ (K i).toBlocks₂₁) (fun i ↦ (K i).toBlocks₂₂) V
      L (ginibreSiteEdgeLabel p i,(c,d)) (ginibreSiteEdgeLabel q j,(f,g'))=
      T (ginibreSiteEdgeLabel p i,(c,d)) (ginibreSiteEdgeLabel q j,(f,g')) := by
    intro L T
    unfold L T ginibreRingShiftedFactors
    simp only [Matrix.submatrix_apply,hSub,Matrix.add_apply,ginibreShiftedBlockPerturbation_apply_labels,
      ← hn,← hp,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply]
    cases p <;> cases q <;>
      simp only [Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,ite_true,ite_false,
        zero_add,add_zero,ginibreRingGaugedAugmented,ginibreRingGaugedEdgeMatrix,ginibreRingLocalTheta,
        Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,
        Matrix.toBlocks₂₂,Tₗ,Tᵣ,K,V,hEq,
        Matrix.of_apply,one_mul,show i=j ↔ j=i from eq_comm]
    all_goals
      by_cases hd : j=i
      · subst j
        simp only [↓reduceIte,true_and,hNe i,ginibreRingRelativeUnitary_self,Matrix.one_apply] <;>
          (try split_ifs) <;>
          (try simp only [Matrix.zero_apply,zero_add,add_zero,zero_mul,mul_zero,star_zero,
            mul_assoc,mul_add,add_mul,star_add,mul_one,one_mul]) <;> try ring
      · by_cases hf : j=next i <;>
          simp only [hd,hf,Ne.symm (hNe i),ite_false,↓reduceIte,false_and,Matrix.one_apply] <;>
          (try split_ifs) <;>
          (try simp only [Matrix.zero_apply,zero_add,add_zero,zero_mul,mul_zero,star_zero,
            mul_assoc,mul_add,add_mul,star_add,mul_one,one_mul]) <;> try ring
  ext ⟨r,c,d⟩ ⟨s,f,g'⟩
  rcases r with i|i <;> rcases s with j|j
  · exact hByCases true true i j c d f g'
  · exact hByCases true false i j c d f g'
  · exact hByCases false true i j c d f g'
  · exact hByCases false false i j c d f g'

end NHBandPoisson
