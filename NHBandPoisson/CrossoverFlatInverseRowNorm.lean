module

public import NHBandPoisson.CrossoverPhysicalTraceFreezing
public import NHBandPoisson.CrossoverFlatOrderedResponse
public import NHBandPoisson.GinibreRingAugmentedInverse

/-! The flat physical inverse has length-independent row sums,
including every tensor component. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.Operator

namespace NHBandPoisson

theorem exists_crossoverFlatInverse_linftyNorm_le {δ : ℝ} (hδ : 0<δ) :
    ∃ C>0,∀ {l k : ℕ},3≤l+1 → ∀ a : ℂ,δ≤1-‖a‖^2 →
      ‖(ginibreRingGaugedAugmentedFlat l k a)⁻¹‖≤C := by
  obtain ⟨C,q,hC,hq,hq₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  refine ⟨4*C*(1-q)⁻¹,by positivity [sub_pos.mpr hq₁],?_⟩
  intro l k hL a ha
  let J := Fin (l+1)
  let P := Fin k×Fin k
  let G := ginibreRingGaugedAugmentedFlat l k a
  let e := ginibreRingAugmentedTensorEquiv l k
  let B := (ginibreFlatAugmentedSiteEdge (l+1) a)⁻¹
  have hE : G⁻¹.submatrix e e=B ⊗ₖ (1:Matrix P P ℂ) := by
    rw [← Matrix.inv_submatrix_equiv,show G.submatrix e e=
      ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix P P ℂ) from
      ginibreRingGaugedAugmented_flat a (1:ComplexUnitary (Fin k)),
      Matrix.inv_kronecker,inv_one]
  apply crossover_linftyNorm_le_of_row_sums _ (by positivity)
  intro i
  obtain ⟨⟨s,p⟩,rfl⟩ := e.surjective i
  rw [← Equiv.sum_comp e]
  change (∑ j : (J⊕J)×P, ‖(G⁻¹.submatrix e e) (s,p) j‖)≤_
  rw [hE,Fintype.sum_prod_type]
  have hInner (t : J⊕J) :
      (∑ q₀ : P,‖(B ⊗ₖ (1:Matrix P P ℂ)) (s,p) (t,q₀)‖)=‖B s t‖ := by
    calc
      _ = ∑ q₀ : P,if p=q₀ then ‖B s t‖ else 0 := by
        apply Finset.sum_congr rfl
        intro q₀ _
        by_cases h : p=q₀ <;>
          simp only [Matrix.kronecker_apply,Matrix.one_apply,h,ite_true,ite_false,mul_one,mul_zero,norm_zero]
      _ = _ := by simp
  simp only [hInner]
  have hRow (b t : Bool) (i : J) :
      (∑ j : J,‖B (ginibreSiteEdgeLabel b i) (ginibreSiteEdgeLabel t j)‖)≤2*C*(1-q)⁻¹ := by
    calc
      _ ≤ ∑ j : J,C*q^(cyclicBlockDistance i j) := Finset.sum_le_sum fun j _ ↦ H l hL a ha b t i j
      _ ≤ C*(2*(1-q)⁻¹) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le i hq.le hq₁) hC.le
      _ = _ := by ring
  rw [Fintype.sum_sum_type]
  rcases s with i|i
  · exact (add_le_add (hRow true true i) (hRow true false i)).trans_eq
      (show 2*C*(1-q)⁻¹+2*C*(1-q)⁻¹=4*C*(1-q)⁻¹ by ring)
  · exact (add_le_add (hRow false true i) (hRow false false i)).trans_eq
      (show 2*C*(1-q)⁻¹+2*C*(1-q)⁻¹=4*C*(1-q)⁻¹ by ring)

end NHBandPoisson
