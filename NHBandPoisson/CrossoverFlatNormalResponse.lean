module

public import NHBandPoisson.CrossoverFlatOrderedResponse

/-! The flat inverse acting on an incoming normal uses the same zero
mode as the causal kernel. The incoming normal has no cut. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix J J ℂ

theorem exists_crossoverFlatResponse_normalLocalContraction {δ : ℝ} (hδ : 0<δ) :
    ∃ K q : ℝ, 0<K ∧ 0<q ∧ q<1 ∧
      ∀ {l : ℕ}, 3≤l+1 → ∀ (a : ℂ), δ≤1-‖a‖^2 →
      ∀ (s t : Bool) (v : Fin (l+1)→ℂ) (m : ℕ) {B ε : ℝ}, 0≤B → 0≤ε →
      (∀ i,‖v i‖≤B) →
      (∀ i j,cyclicBlockDistance i j≤m → ‖v j-v i‖≤ε) →
      ∀ i,‖(crossoverFlatResponse a s t *ᵥ v) i-crossoverFlatResponseScalar a s t*v i‖≤
        K*(ε+2*B*q^m) := by
  obtain ⟨C,ρ,hC,hρ,hρ₁,H⟩ := exists_crossoverRankOneFlatInverse_entry_geometric hδ
  let q := Real.sqrt ρ
  have hq : 0<q := Real.sqrt_pos.mpr hρ
  have hq₂ : q^2=ρ := Real.sq_sqrt hρ.le
  have hq₁ : q<1 := (sq_lt_sq₀ hq.le zero_le_one).mp (by rw [hq₂,one_pow]; exact hρ₁)
  let K := 2*C*(1-q)⁻¹
  have hK : 0<K := by positivity [sub_pos.mpr hq₁]
  refine ⟨K,q,hK,hq,hq₁,?_⟩
  intro l hL a ha s t v m B ε hB hε hv hSlow i
  let A := crossoverFlatResponse (l:=l) a s t
  let S := (Finset.univ : Finset (Fin (l+1))).filter (fun j ↦ m<cyclicBlockDistance i j)
  have hA (j : Fin (l+1)) : ‖A i j‖≤C*(q^2)^(cyclicBlockDistance i j) := by
    rw [hq₂]
    exact H l hL a ha s t i j
  have hRows : (∑ j,‖A i j‖)≤K := by
    calc
      _ ≤ ∑ j,C*q^(cyclicBlockDistance i j) := by
        refine Finset.sum_le_sum fun j _ ↦ (hA j).trans ?_
        rw [pow_two,mul_pow,← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hC.le (pow_nonneg hq.le _))
          (pow_le_one₀ hq.le hq₁.le)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (sum_pow_cyclicBlockDistance_le i hq.le hq₁) hC.le).trans_eq
          (by unfold K; ring)
  have hTail : (∑ j∈S,‖A i j‖)≤K*q^m := by
    calc
      _ ≤ ∑ j∈S,(C*q^m)*q^(cyclicBlockDistance i j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hm := le_of_lt (Finset.mem_filter.mp hj).2
        refine (hA j).trans ?_
        rw [pow_two,mul_pow,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hq.le hq₁.le hm) hC.le) (pow_nonneg hq.le _)
      _ ≤ (C*q^m)*(2*(1-q)⁻¹) := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun _ _ _ ↦ pow_nonneg hq.le _)).trans (sum_pow_cyclicBlockDistance_le i hq.le hq₁)
      _ = _ := by unfold K; ring
  have hSum : (∑ j,A i j)=crossoverFlatResponseScalar a s t :=
    ginibreFlatAugmentedSiteEdge_inverse_row_sum a hδ ha s t i
  change ‖(A*ᵥv) i-crossoverFlatResponseScalar a s t*v i‖≤_
  rw [← hSum,Matrix.mulVec,dotProduct,Finset.sum_mul,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  calc
    _ ≤ ∑ j,‖A i j‖*‖v j-v i‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul _ _).le)
    _ ≤ ∑ j, (‖A i j‖*ε+(↑S : Set (Fin (l+1))).indicator (fun j ↦ 2*B*‖A i j‖) j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases h : j∈S
      · rw [Set.indicator_of_mem h]
        have hv' : ‖v j-v i‖≤2*B :=
          (norm_sub_le _ _).trans (by simpa only [two_mul] using add_le_add (hv j) (hv i))
        exact ((mul_le_mul_of_nonneg_left hv' (norm_nonneg _)).trans_eq (mul_comm _ _)).trans
          (le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hε))
      · have hm : cyclicBlockDistance i j≤m :=
          le_of_not_gt fun hm ↦ h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm⟩)
        rw [Set.indicator_of_notMem h,add_zero]
        exact mul_le_mul_of_nonneg_left (hSlow i j hm) (norm_nonneg _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_indicator_subset _ (Finset.subset_univ S),
        ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_right hRows hε)
        (mul_le_mul_of_nonneg_left hTail (by positivity))).trans_eq (by ring)

end NHBandPoisson
