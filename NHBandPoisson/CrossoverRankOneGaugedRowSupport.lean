module

public import NHBandPoisson.CrossoverRankOneGaugedRowBounds

/-! A rank-one spatial row has at most six nonzero columns,
uniformly in the ring length and all the increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

theorem crossoverRankOneLocalGauged_entry_eq_zero_of_nonadjacent
    (b y : J → ℝ) (R : J → ℂ) (a : ℂ) (i j : I ⊕ I)
    (h₀ : ginibreRingAugmentedSite j ≠ ginibreRingAugmentedSite i)
    (h₁ : ginibreRingAugmentedSite j ≠ next (ginibreRingAugmentedSite i))
    (h₂ : ginibreRingAugmentedSite j ≠ prev (ginibreRingAugmentedSite i)) :
    crossoverRankOneLocalGauged b y R a i j = 0 := by
  rcases i with i|i <;> rcases j with j|j <;>
    dsimp only [ginibreRingAugmentedSite,Sum.elim_inl,Sum.elim_inr] at h₀ h₁ h₂
  · simp only [crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,
      Ne.symm h₀,false_and,ite_false]
  · simp only [crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,ginibreRingLocalTheta,
      h₀,h₂,ite_false,add_zero,Matrix.zero_apply,mul_zero,zero_mul]
  · have hp : i.1 ≠ prev j.1 := fun h ↦ h₁ ((Equiv.eq_symm_apply _).mp h).symm
    simp only [crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,ginibreRingLocalTheta,
      Ne.symm h₀,hp,ite_false,add_zero,Matrix.zero_apply,star_zero,mul_zero,zero_mul]
  · simp only [crossoverRankOneLocalGauged,crossoverLocalGaugedAugmented,crossoverLocalGaugedEdgeMatrix,
      Ne.symm h₀,h₁,h₂,ite_false,add_zero]

theorem norm_crossoverRankOneLocalGauged_row_le
    (b y : J → ℝ) (R : J → ℂ) (a : ℂ) (ha : ‖a‖ ≤ 1) (i : I ⊕ I) :
    let s := ginibreRingAugmentedSite i
    ‖crossoverMatrixRow (crossoverRankOneLocalGauged b y R a) i‖ ≤
      Real.sqrt 6*(‖R s‖+4*(2+Real.exp |b s|+Real.exp |b (next s)|)) := by
  intro s
  let P : Finset J := {s,prev s,next s}
  let T := P ×ˢ (Finset.univ : Finset (Fin 1 × Fin 1))
  let S := T.disjSum T
  let C := ‖R s‖+4*(2+Real.exp |b s|+Real.exp |b (next s)|)
  let A := crossoverRankOneLocalGauged b y R a
  have hC : 0 ≤ C := by unfold C; positivity
  have hP : P.card ≤ 3 := by
    unfold P
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (prev s) ({next s} : Finset J)
      simp only [Finset.card_singleton] at this
      omega)
  have hS : S.card ≤ 6 := by
    simp only [S,T,Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,mul_one]
    omega
  have hOut (j : I ⊕ I) (hj : j ∉ S) : A i j=0 := by
    have h : ginibreRingAugmentedSite j ∉ P := by
      cases j <;> simpa [S,T,ginibreRingAugmentedSite] using hj
    unfold P at h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    exact crossoverRankOneLocalGauged_entry_eq_zero_of_nonadjacent b y R a i j h.1 h.2.2 h.2.1
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp
  rw [sq_norm_crossoverMatrixRow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤6)]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by
    change ‖A i j‖^2 = 0
    rw [hOut j hj,norm_zero]
    simp)]
  calc
    _ ≤ ∑ _ ∈ S, C^2 := Finset.sum_le_sum fun j _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_entry_crossoverRankOneLocalGauged_le b y R a ha i j) 2
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (sq_nonneg _)

theorem sum_norm_crossoverRankOneLocalGauged_difference_row_le
    (b y b₀ y₀ : J→ℝ) (R R₀ : J→ℂ) (a : ℂ) (i : I⊕I) :
    let A := crossoverRankOneLocalGauged b y R a-crossoverRankOneLocalGauged b₀ y₀ R₀ a
    (∑ j,‖A i j‖)≤6*‖crossoverMatrixRow A i‖ := by
  intro A
  let s := ginibreRingAugmentedSite i
  let P : Finset J := {s,prev s,next s}
  let T := P ×ˢ (Finset.univ : Finset (Fin 1 × Fin 1))
  let S := T.disjSum T
  have hP : P.card≤3 := (Finset.card_insert_le _ _).trans (by
    have h := Finset.card_insert_le (prev s) ({next s}:Finset J)
    simp only [Finset.card_singleton] at h
    omega)
  have hS : S.card≤6 := by
    simp only [S,T,Finset.card_disjSum,Finset.card_product,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,mul_one]
    omega
  have hOut (j : I⊕I) (hj : j∉S) : A i j=0 := by
    have h : ginibreRingAugmentedSite j∉P := by
      cases j <;> simpa [S,T,ginibreRingAugmentedSite] using hj
    simp only [P,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    unfold A
    rw [Matrix.sub_apply,crossoverRankOneLocalGauged_entry_eq_zero_of_nonadjacent b y R a
      i j h.1 h.2.2 h.2.1,
      crossoverRankOneLocalGauged_entry_eq_zero_of_nonadjacent b₀ y₀ R₀ a i j h.1 h.2.2 h.2.1,sub_zero]
  have hEntry (j : I⊕I) : ‖A i j‖≤‖crossoverMatrixRow A i‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sq_norm_crossoverMatrixRow]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖A i j‖) (Finset.mem_univ j)
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by rw [hOut j hj,norm_zero])]
  calc
    _ ≤ ∑ _ ∈ S,‖crossoverMatrixRow A i‖ := Finset.sum_le_sum (fun j _ ↦ hEntry j)
    _ = (S.card:ℝ)*‖crossoverMatrixRow A i‖ := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (norm_nonneg _)

end NHBandPoisson
