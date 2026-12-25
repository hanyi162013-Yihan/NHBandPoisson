module

public import NHBandPoisson.CrossoverDefectAugmentedRows

/-! The row costs in the rank-one determinant bound charge each
defect increment and each unresolved radial only a fixed number
of times. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "I" => (J × (Fin 1 × Fin 1))
local notation "next" => finRotate (l+1)
local notation "prev" => Equiv.symm (finRotate (l+1))

def crossoverRankOneRadialDefectSites (D : Finset J) : Finset J :=
  Finset.univ.filter (fun i ↦ prev i ∈ D ∨ i ∈ D)

def crossoverRankOneDefectRadialWeight (D : Finset J) (R : J → ℂ) (i : J) : ℝ :=
  if prev i ∈ D ∨ i ∈ D then 1+‖R i‖ else 1

theorem one_le_crossoverRankOneDefectRadialWeight (D : Finset J) (R : J → ℂ) (i : J) :
    1 ≤ crossoverRankOneDefectRadialWeight D R i := by
  unfold crossoverRankOneDefectRadialWeight
  split_ifs
  · exact le_add_of_nonneg_right (norm_nonneg _)
  · exact le_rfl

theorem prod_crossoverRankOneDefectRows_radialWeight_le (D : Finset J) (R : J → ℂ) :
    (∏ j ∈ crossoverAugmentedDefectRows 1 D,
      crossoverRankOneDefectRadialWeight D R (ginibreRingAugmentedSite j)) ≤
      (∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖))^2 := by
  let f := crossoverRankOneDefectRadialWeight D R
  let F (j : I ⊕ I) := f (ginibreRingAugmentedSite j)
  have hP : (∏ j : I ⊕ I, F j) = (∏ i : J, f i)^2 := by
    simp only [F,Fintype.prod_sum_type,ginibreRingAugmentedSite,Sum.elim_inl,Sum.elim_inr,
      Fintype.prod_prod_type,Finset.prod_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      mul_one,pow_one,pow_two]
  have hf : (∏ i : J, f i) = ∏ i ∈ crossoverRankOneRadialDefectSites D, (1+‖R i‖) := by
    simp only [f,crossoverRankOneDefectRadialWeight,crossoverRankOneRadialDefectSites,Finset.prod_filter]
  calc
    _ ≤ ∏ i : I ⊕ I, F i :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun j _ ↦ zero_le_one.trans (one_le_crossoverRankOneDefectRadialWeight D R
          (ginibreRingAugmentedSite j))) (fun j _ _ ↦
          one_le_crossoverRankOneDefectRadialWeight D R (ginibreRingAugmentedSite j))
    _ = _ := by rw [hP,hf]

theorem sum_crossoverRankOneDefectRows_abs_le (D : Finset J) (b : J → ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ i ∉ D, |b i|≤ε) :
    (∑ j ∈ crossoverAugmentedDefectRows 1 D,
      (|b (ginibreRingAugmentedSite j)|+|b (next (ginibreRingAugmentedSite j))|)) ≤
      2*ε*((crossoverAugmentedDefectRows 1 D).card:ℝ)+4*(∑ i ∈ D, |b i|) := by
  let S := crossoverAugmentedDefectRows 1 D
  let f (i : J) := if i ∈ D then |b i| else 0
  let F (j : I ⊕ I) := f (ginibreRingAugmentedSite j)+f (next (ginibreRingAugmentedSite j))
  have hf₀ (i : J) : 0 ≤ f i := by unfold f; split_ifs <;> positivity
  have hf (i : J) : |b i|≤ε+f i := by
    unfold f
    split_ifs with hi
    · exact le_add_of_nonneg_left hε
    · simpa only [add_zero] using hB i hi
  have hF₀ (j : I ⊕ I) : 0 ≤ F j := add_nonneg (hf₀ _) (hf₀ _)
  have hF (j : I ⊕ I) : |b (ginibreRingAugmentedSite j)|+
      |b (next (ginibreRingAugmentedSite j))| ≤ 2*ε+F j :=
    (add_le_add (hf _) (hf _)).trans_eq (by unfold F; ring)
  have hSum : (∑ i : J, f i) = ∑ i ∈ D, |b i| := by
    simp only [f,Finset.sum_ite_mem,Finset.univ_inter]
  have hFull : (∑ j : I ⊕ I, F j) = 4*∑ i ∈ D, |b i| := by
    simp only [F,Fintype.sum_sum_type,ginibreRingAugmentedSite,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      mul_one,one_smul,Finset.sum_add_distrib,Equiv.sum_comp next f,hSum]
    ring
  calc
    _ ≤ ∑ j ∈ S, (2*ε+F j) := Finset.sum_le_sum fun j _ ↦ hF j
    _ ≤ (S.card:ℝ)*(2*ε)+(∑ j : I ⊕ I, F j) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ ↦ hF₀ j)) _
    _ = _ := by rw [hFull,mul_comm (S.card:ℝ)]

end NHBandPoisson
