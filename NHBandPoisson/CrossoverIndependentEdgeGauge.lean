module

public import NHBandPoisson.CrossoverDefectAugmentedRows
public import NHBandPoisson.GinibreRingShiftedFactors

/-! The determinant comparison uses the gauged entries after
defective increments are set to zero. The modified edge phases
need not come from a periodic sequence of site frames. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker Fin.CommRing

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => (J × (F × F))
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix (I ⊕ I) (I ⊕ I) ℂ
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverLocalGaugedEdgeMatrix (g h edge : J → M) : Matrix I I ℂ :=
  let B (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
  fun i j ↦
    (if i.1=j.1 then B (next i.1) (.inl i.2.1) (.inl j.2.1) * edge i.1 i.2.2 j.2.2+
      B i.1 (.inr i.2.1) (.inr j.2.1)*(1:M) i.2.2 j.2.2 else 0)+
    (if j.1=next i.1 then B j.1 (.inl i.2.1) (.inr j.2.1) * edge i.1 i.2.2 j.2.2 else 0)+
    (if j.1=prev i.1 then B i.1 (.inr i.2.1) (.inl j.2.1)*(1:M) i.2.2 j.2.2 else 0)

def crossoverLocalGaugedAugmented (g h R edge : J → M) (a : ℂ) : A :=
  fun i j ↦ match i,j with
  | .inl i,.inl j => if i.1=j.1 ∧ i.2.1=j.2.1 then R i.1 i.2.2 j.2.2 else 0
  | .inl i,.inr j => a*ginibreRingLocalTheta g h i.1 j.1 i.2.1 j.2.1*(1:M) i.2.2 j.2.2
  | .inr i,.inl j => (-star a)*star (ginibreRingLocalTheta g h j.1 i.1 j.2.1 i.2.1)*
      (if i.1=j.1 then (1:M) else edge i.1) i.2.2 j.2.2
  | .inr i,.inr j => crossoverLocalGaugedEdgeMatrix g h edge i j

private theorem crossoverLocalTheta_reverse_zero (g h : J → M) {i j : J}
    (h₀ : j ≠ i) (h₁ : j ≠ next i) :
    ginibreRingLocalTheta g h j i = 0 := by
  have hp : i ≠ prev j := fun he ↦ h₁ ((Equiv.eq_symm_apply _).mp he).symm
  simp only [ginibreRingLocalTheta,hp,Ne.symm h₀,ite_false,add_zero]

theorem crossoverLocalGaugedAugmented_eq (g h R : J → M)
    (u : J → ComplexUnitary F) (a : ℂ) :
    crossoverLocalGaugedAugmented g h R (fun i ↦ ginibreRingRelativeUnitary u i (next i)) a =
      ginibreRingGaugedAugmented g h R u a := by
  ext (i|i) (j|j) <;> try rfl
  · by_cases h₀ : j.1=i.1
    · simp only [crossoverLocalGaugedAugmented,ginibreRingGaugedAugmented,h₀,
        ginibreRingRelativeUnitary_self,ite_true]
    · by_cases h₁ : j.1=next i.1
      · have hn : i.1 ≠ next i.1 := fun h ↦ h₀ (h₁.trans h.symm)
        simp only [crossoverLocalGaugedAugmented,ginibreRingGaugedAugmented,h₁,hn,ite_false]
      · simp only [crossoverLocalGaugedAugmented,ginibreRingGaugedAugmented,
          crossoverLocalTheta_reverse_zero g h h₀ h₁,Matrix.zero_apply,star_zero,mul_zero,zero_mul]
  · by_cases h₁ : j.1=next i.1 <;>
      simp only [crossoverLocalGaugedAugmented,ginibreRingGaugedAugmented,
        crossoverLocalGaugedEdgeMatrix,ginibreRingGaugedEdgeMatrix,h₁,ite_true,ite_false]

theorem crossoverLocalGaugedAugmented_row_eq_of_local
    (g h R edge G H S Edge : J → M) (a : ℂ) (i : I ⊕ I)
    (hg : g (ginibreRingAugmentedSite i) = G (ginibreRingAugmentedSite i))
    (hh : h (ginibreRingAugmentedSite i) = H (ginibreRingAugmentedSite i))
    (hg' : g (next (ginibreRingAugmentedSite i)) = G (next (ginibreRingAugmentedSite i)))
    (hh' : h (next (ginibreRingAugmentedSite i)) = H (next (ginibreRingAugmentedSite i)))
    (hr : R (ginibreRingAugmentedSite i) = S (ginibreRingAugmentedSite i))
    (hu : edge (ginibreRingAugmentedSite i) = Edge (ginibreRingAugmentedSite i)) :
    ∀ j, crossoverLocalGaugedAugmented g h R edge a i j =
      crossoverLocalGaugedAugmented G H S Edge a i j := by
  intro j
  cases i with
  | inl i =>
      dsimp only [ginibreRingAugmentedSite,Sum.elim_inl] at hg hh hr
      cases j <;> simp only [crossoverLocalGaugedAugmented,ginibreRingLocalTheta,hg,hh,hr]
  | inr i =>
      dsimp only [ginibreRingAugmentedSite,Sum.elim_inr] at hg hh hg' hh' hu
      cases j with
      | inl j =>
          by_cases h₀ : j.1=i.1
          · simp only [crossoverLocalGaugedAugmented,ginibreRingLocalTheta,h₀,hg,hh,hu]
          · by_cases h₁ : j.1=next i.1
            · simp only [crossoverLocalGaugedAugmented,ginibreRingLocalTheta,h₁,hg',hh',hu]
            · simp only [crossoverLocalGaugedAugmented,crossoverLocalTheta_reverse_zero g h h₀ h₁,
                crossoverLocalTheta_reverse_zero G H h₀ h₁,Matrix.zero_apply,star_zero,mul_zero,zero_mul]
      | inr j =>
          by_cases h₁ : j.1=next i.1 <;>
            simp only [crossoverLocalGaugedAugmented,crossoverLocalGaugedEdgeMatrix,h₁,
              hg,hh,hg',hh',hu,ite_true,ite_false]

theorem ginibreBandedWithin_crossoverLocalGaugedAugmented (g h R edge : J → M) (a : ℂ) :
    ginibreBandedWithin (fun i j ↦ cyclicBlockDistance
      (ginibreRingAugmentedSite (k:=k) i) (ginibreRingAugmentedSite j)) 1
      (crossoverLocalGaugedAugmented g h R edge a) := by
  rintro (i|i) (j|j) hij <;> change 1<cyclicBlockDistance i.1 j.1 at hij
  all_goals
    have h₀ : j.1 ≠ i.1 := by intro he; simp [he,cyclicBlockDistance_self] at hij
    have h₁ : j.1 ≠ next i.1 :=
      fun hj ↦ (not_le_of_gt hij) (hj ▸ cyclicBlockDistance_finRotate_le i.1)
    have h₂ : j.1 ≠ prev i.1 := by
      intro he
      have hh : next j.1=i.1 := (Equiv.eq_symm_apply _).mp he
      exact (not_le_of_gt hij) (by rw [cyclicBlockDistance_comm,← hh]; exact cyclicBlockDistance_finRotate_le j.1)
  · simp only [crossoverLocalGaugedAugmented,Ne.symm h₀,false_and,ite_false]
  · simp only [crossoverLocalGaugedAugmented,ginibreRingLocalTheta,h₀,h₂,ite_false,add_zero,
      Matrix.zero_apply,mul_zero,zero_mul]
  · simp only [crossoverLocalGaugedAugmented,crossoverLocalTheta_reverse_zero g h h₀ h₁,
      Matrix.zero_apply,star_zero,mul_zero,zero_mul]
  · simp only [crossoverLocalGaugedAugmented,crossoverLocalGaugedEdgeMatrix,Ne.symm h₀,h₁,h₂,
      ite_false,add_zero]

set_option maxHeartbeats 4200000 in
theorem crossoverLocalGaugedAugmented_eq_shiftedFactors (hl : 3≤l+1)
    (g h R edge : J → M) (a : ℂ) :
    let e := ginibreRingAugmentedTensorEquiv l k
    let Tₗ (i : J) := ginibreLocalSpecialThetaLeft (g i) (h i)
    let Tᵣ (i : J) := ginibreLocalSpecialThetaRight (g i) (h i)
    let K (i : J) := ginibreLocalSpecialEdgeCovariance (g i) (h i)
    (crossoverLocalGaugedAugmented g h R edge a).submatrix e e =
      ginibreRingShiftedFactors (fun c X Y ↦ c • (X ⊗ₖ Y)) a R Tₗ Tᵣ
        (fun i ↦ (K i).toBlocks₁₁) (fun i ↦ (K i).toBlocks₁₂)
        (fun i ↦ (K i).toBlocks₂₁) (fun i ↦ (K i).toBlocks₂₂) edge := by
  intro e Tₗ Tᵣ K
  have hn (i : J) : next i=i+1 := finRotate_apply i
  have hp (i : J) : prev i=i+(-1) := by
    apply (next).injective
    rw [Equiv.apply_symm_apply,hn]
    simp
  have hNe (i : J) : i≠next i := by
    intro he
    have hOne : (0:J)=1 := add_left_cancel (by simpa only [add_zero,hn] using he)
    have hv := congrArg Fin.val hOne
    rw [Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hEq (i j : J) : i=prev j ↔ j=next i :=
    (Equiv.eq_symm_apply _).trans eq_comm
  let L := (crossoverLocalGaugedAugmented g h R edge a).submatrix e e
  let T := ginibreRingShiftedFactors (fun c X Y ↦ c • (X ⊗ₖ Y)) a R Tₗ Tᵣ
    (fun i ↦ (K i).toBlocks₁₁) (fun i ↦ (K i).toBlocks₁₂)
    (fun i ↦ (K i).toBlocks₂₁) (fun i ↦ (K i).toBlocks₂₂) edge
  have hLabel (q : Bool) (i : J) (c d : F) :
      e (ginibreSiteEdgeLabel q i,(c,d)) =
        if q then Sum.inl (i,(c,d)) else Sum.inr (i,(c,d)) := by cases q <;> rfl
  have hEntry (p q : Bool) (i j : J) (c d f g' : F) :
      L (ginibreSiteEdgeLabel p i,(c,d)) (ginibreSiteEdgeLabel q j,(f,g')) =
      T (ginibreSiteEdgeLabel p i,(c,d)) (ginibreSiteEdgeLabel q j,(f,g')) := by
    unfold L T ginibreRingShiftedFactors
    simp only [Matrix.submatrix_apply,hLabel,Matrix.add_apply,ginibreShiftedBlockPerturbation_apply_labels,
      ← hn,← hp,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply]
    cases p <;> cases q <;>
      simp only [Bool.false_eq_true,Bool.true_eq_false,true_and,false_and,ite_true,ite_false,
        zero_add,add_zero,crossoverLocalGaugedAugmented,crossoverLocalGaugedEdgeMatrix,
        ginibreRingLocalTheta,Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.toBlocks₁₁,
        Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,Matrix.toBlocks₂₂,Tₗ,Tᵣ,K,hEq,Matrix.of_apply,
        one_mul,show i=j ↔ j=i from eq_comm]
    all_goals
      by_cases hd : j=i
      · subst j
        simp only [↓reduceIte,true_and,hNe i,Matrix.one_apply,Matrix.zero_apply,
          zero_add,mul_assoc,ite_mul,one_mul,zero_mul]
      · by_cases hf : j=next i <;>
          simp only [hd,hf,Ne.symm (hNe i),↓reduceIte,false_and,Matrix.one_apply] <;>
          (try split_ifs) <;>
          (try simp only [Matrix.zero_apply,zero_add,add_zero,zero_mul,mul_zero,star_zero,
            mul_assoc,mul_one])
  ext ⟨r,c,d⟩ ⟨s,f,g'⟩
  rcases r with i|i <;> rcases s with j|j
  · exact hEntry true true i j c d f g'
  · exact hEntry true false i j c d f g'
  · exact hEntry false true i j c d f g'
  · exact hEntry false false i j c d f g'

end NHBandPoisson
