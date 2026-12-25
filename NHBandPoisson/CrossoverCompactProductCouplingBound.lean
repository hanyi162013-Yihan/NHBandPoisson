module

public import NHBandPoisson.GinibreUnitaryChordalDistance
public import NHBandPoisson.GinibreBridgeConvolution

/-! The chordal distance of coupled products is bounded by the sum
of the chordal step discrepancies. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreUnitaryChordalLength_inv_mul_product_le (u v x y : U) :
    ginibreUnitaryChordalLength ((u*v)⁻¹*(x*y))≤
      ginibreUnitaryChordalLength (u⁻¹*x)+ginibreUnitaryChordalLength (v⁻¹*y) := by
  simp only [ginibreUnitaryChordalLength_inv_mul]
  change Real.sqrt (ginibreHilbertSchmidtSq (x.val*y.val-u.val*v.val))≤_
  have h : x.val*y.val-u.val*v.val=(x.val-u.val)*y.val+u.val*(y.val-v.val) := by noncomm_ring
  rw [h]
  refine (sqrt_ginibreHilbertSchmidtSq_add_le _ _).trans_eq ?_
  rw [ginibreHilbertSchmidtSq_mul_unitary,ginibreHilbertSchmidtSq_unitary_mul]

theorem ginibreUnitaryChordalLength_inv_mul_orderedFinProduct_le {L : ℕ} (u v : Fin L→U) :
    ginibreUnitaryChordalLength ((ginibreOrderedFinProduct u)⁻¹*ginibreOrderedFinProduct v)≤
      ∑ i,ginibreUnitaryChordalLength ((u i)⁻¹*v i) := by
  induction L with
  | zero =>
    simp [ginibreUnitaryChordalLength,ginibreAngularStepEnergy,ginibreHilbertSchmidtSq]
  | succ L ih =>
    rw [ginibreOrderedFinProduct_succ,ginibreOrderedFinProduct_succ,Fin.sum_univ_succ]
    exact (ginibreUnitaryChordalLength_inv_mul_product_le _ _ _ _).trans
      (add_le_add (le_refl _) (ih _ _))

theorem ginibreUnitaryChordalLength_inv_mul_orderedFinProduct_le_mismatches {L : ℕ}
    (u v : Fin L→U) {D : ℝ}
    (hStep : ∀ i,ginibreUnitaryChordalLength ((u i)⁻¹*v i)≤D) :
    ginibreUnitaryChordalLength ((ginibreOrderedFinProduct u)⁻¹*ginibreOrderedFinProduct v)≤
      ((Finset.univ.filter fun i ↦ u i≠v i).card:ℝ)*D := by
  classical
  have h (i : Fin L) : ginibreUnitaryChordalLength ((u i)⁻¹*v i)≤
      if u i≠v i then D else 0 := by
    by_cases hi : u i=v i
    · simp [hi,ginibreUnitaryChordalLength,ginibreAngularStepEnergy,ginibreHilbertSchmidtSq]
    · rw [ite_eq_left hi]
      exact hStep i
  refine (ginibreUnitaryChordalLength_inv_mul_orderedFinProduct_le u v).trans ?_
  calc
    _ ≤ ∑ i,if u i≠v i then D else 0 := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

theorem ginibreUnitaryChordalLength_inv_mul_le_step_lengths (u v : U) :
    ginibreUnitaryChordalLength (u⁻¹*v)≤
      ginibreUnitaryChordalLength u+ginibreUnitaryChordalLength v := by
  rw [← ginibreUnitaryChordalLength_inv u]
  exact ginibreUnitaryChordalLength_mul_le _ _

theorem ginibreUnitaryChordalLength_inv_mul_orderedPrefix_le {m L : ℕ} (h : m≤L)
    (u v : Fin L→U) :
    ginibreUnitaryChordalLength ((ginibreOrderedFinProduct (u ∘ Fin.castLE h))⁻¹ *
      ginibreOrderedFinProduct (v ∘ Fin.castLE h))≤
      ∑ i,ginibreUnitaryChordalLength ((u i)⁻¹*v i) := by
  classical
  let f (i : Fin L) := ginibreUnitaryChordalLength ((u i)⁻¹*v i)
  refine (ginibreUnitaryChordalLength_inv_mul_orderedFinProduct_le _ _).trans ?_
  change (∑ i : Fin m,f (Fin.castLE h i))≤∑ i,f i
  have hInj : Function.Injective (Fin.castLE h) := Fin.castLE_injective h
  rw [← Finset.sum_image (fun _ _ _ _ he ↦ hInj he)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ ↦ ginibreUnitaryChordalLength_nonneg _)

theorem ginibreUnitaryChordalLength_inv_mul_orderedPrefix_le_mismatches {m L : ℕ} (h : m≤L)
    (u v : Fin L→U) {D : ℝ} (hStep : ∀ i,ginibreUnitaryChordalLength ((u i)⁻¹*v i)≤D) :
    ginibreUnitaryChordalLength ((ginibreOrderedFinProduct (u ∘ Fin.castLE h))⁻¹ *
      ginibreOrderedFinProduct (v ∘ Fin.castLE h))≤
      ((Finset.univ.filter fun i ↦ u i≠v i).card:ℝ)*D := by
  classical
  refine (ginibreUnitaryChordalLength_inv_mul_orderedPrefix_le h u v).trans ?_
  calc
    _ ≤ ∑ i,if u i≠v i then D else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : u i=v i
      · simp [hi,ginibreUnitaryChordalLength,ginibreAngularStepEnergy,ginibreHilbertSchmidtSq]
      · rw [ite_eq_left hi]
        exact hStep i
    _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

end NHBandPoisson
