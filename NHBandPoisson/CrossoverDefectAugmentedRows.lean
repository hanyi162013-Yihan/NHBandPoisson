module

public import NHBandPoisson.GinibreRingLocalAugmented

/-! Changing increments at specified sites affects only the
nearest neighboring rows of the gauged site-edge operator. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => (J × (F × F))
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

theorem ginibreRingGaugedAugmented_row_eq_of_local
    (g h R G H S : J → M) (u v : J → U) (a : ℂ) (i : I ⊕ I)
    (hg : g (ginibreRingAugmentedSite i) = G (ginibreRingAugmentedSite i))
    (hh : h (ginibreRingAugmentedSite i) = H (ginibreRingAugmentedSite i))
    (hg' : g (next (ginibreRingAugmentedSite i)) = G (next (ginibreRingAugmentedSite i)))
    (hh' : h (next (ginibreRingAugmentedSite i)) = H (next (ginibreRingAugmentedSite i)))
    (hr : R (ginibreRingAugmentedSite i) = S (ginibreRingAugmentedSite i))
    (hu : ginibreRingRelativeUnitary u (ginibreRingAugmentedSite i) (next (ginibreRingAugmentedSite i)) =
      ginibreRingRelativeUnitary v (ginibreRingAugmentedSite i) (next (ginibreRingAugmentedSite i))) :
    ∀ j, ginibreRingGaugedAugmented g h R u a i j = ginibreRingGaugedAugmented G H S v a i j := by
  intro j
  cases i with
  | inl i =>
      dsimp only [ginibreRingAugmentedSite,Sum.elim_inl] at hg hh hr
      cases j <;> simp only [ginibreRingGaugedAugmented,ginibreRingLocalTheta,hg,hh,hr]
  | inr i =>
      dsimp only [ginibreRingAugmentedSite,Sum.elim_inr] at hg hh hg' hh' hu
      cases j with
      | inl j =>
          by_cases h₀ : j.1=i.1
          · simp only [ginibreRingGaugedAugmented,h₀,ginibreRingLocalTheta,hg,hh,
              ginibreRingRelativeUnitary_self]
          · by_cases h₁ : j.1=next i.1
            · simp only [ginibreRingGaugedAugmented,h₁,ginibreRingLocalTheta,hg',hh',hu]
            · have hp : i.1 ≠ prev j.1 := fun hp ↦ h₁ ((Equiv.eq_symm_apply _).mp hp).symm
              simp only [ginibreRingGaugedAugmented,ginibreRingLocalTheta,Ne.symm h₀,hp,ite_false,
                add_zero,Matrix.zero_apply,star_zero,mul_zero,zero_mul]
      | inr j =>
          unfold ginibreRingGaugedAugmented
          simp only [ginibreRingGaugedEdgeMatrix,hg,hh,hg',hh',hu]
          by_cases h₁ : j.1=next i.1
          · simp only [h₁,hg',hh',hu,ite_true]
          · simp only [h₁,ite_false]

/-- The affected rows are the two block rows over sites at distance
at most one from a changed scalar increment. -/
def crossoverAugmentedDefectRows (k : ℕ) (D : Finset J) :
    Finset ((J × (Fin k × Fin k)) ⊕ (J × (Fin k × Fin k))) :=
  Finset.univ.filter fun i ↦ let j := ginibreRingAugmentedSite i
    prev j ∈ D ∨ j ∈ D ∨ next j ∈ D

theorem card_crossoverAugmentedDefectRows_le (k : ℕ) (D : Finset J) :
    (crossoverAugmentedDefectRows k D).card ≤ 6*k^2*D.card := by
  let A := D.map (next).toEmbedding
  let B := D.map (prev).toEmbedding
  let S := A ∪ D ∪ B
  let T := S ×ˢ (Finset.univ : Finset (Fin k × Fin k))
  have hS (i : J) : i ∈ S ↔ prev i ∈ D ∨ i ∈ D ∨ next i ∈ D := by
    simp only [S,A,B,Finset.mem_union,Finset.mem_map,Equiv.toEmbedding_apply,
      ← Equiv.eq_symm_apply,Equiv.symm_symm]
    constructor
    · rintro ((⟨_,hi,rfl⟩ | hi) | ⟨_,hi,rfl⟩)
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · rintro (hi | hi | hi)
      · exact Or.inl (Or.inl ⟨_,hi,rfl⟩)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr ⟨_,hi,rfl⟩
  have hT : crossoverAugmentedDefectRows k D = T.disjSum T := by
    ext (i|i) <;> simp [crossoverAugmentedDefectRows,ginibreRingAugmentedSite,T,hS]
  have hCard : S.card ≤ 3*D.card := by
    refine (Finset.card_union_le (A ∪ D) B).trans ?_
    have h := Finset.card_union_le A D
    simp only [A,B,Finset.card_map] at h ⊢
    omega
  rw [hT,Finset.card_disjSum]
  simp only [T,Finset.card_product,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  rw [← pow_two,← add_mul]
  exact (Nat.mul_le_mul_right (k^2) (Nat.add_le_add hCard hCard)).trans_eq (by ring)

end NHBandPoisson
