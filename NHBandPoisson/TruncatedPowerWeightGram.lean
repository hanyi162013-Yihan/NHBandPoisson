module

public import NHBandPoisson.TruncatedParticipationWeightError

/-! Removing a small total weight changes both the normalized readout
and the overlap of any pair of normalized weight rows by a small amount. -/

@[expose] public section

noncomputable section

namespace NHBandPoisson

theorem abs_normalizedWeightGram_sub_finset_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (S : Finset ι) {η ρa ρb : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (haSum : (∑ i, a i) ≤ 1) (hbSum : (∑ i, b i) ≤ 1)
    (haTail : ∑ i ∈ Finset.univ \ S, a i ≤ η) (hbTail : ∑ i ∈ Finset.univ \ S, b i ≤ η)
    (hρa : 0 < ρa) (hρb : 0 < ρb)
    (haLower : ρa ≤ Real.sqrt (∑ i ∈ S, a i ^ 2)) (hbLower : ρb ≤ Real.sqrt (∑ i ∈ S, b i ^ 2)) :
    |(∑ i, (a i / Real.sqrt (∑ j, a j ^ 2)) * (b i / Real.sqrt (∑ j, b j ^ 2))) -
      (∑ i ∈ S, (a i / Real.sqrt (∑ j ∈ S, a j ^ 2)) * (b i / Real.sqrt (∑ j ∈ S, b j ^ 2)))| ≤
      η * ((1 / ρa + 1 / ρa ^ 2) + (1 / ρb + 1 / ρb ^ 2)) := by
  let Ra := Real.sqrt (∑ j, a j ^ 2)
  let Rb := Real.sqrt (∑ j, b j ^ 2)
  let ra := Real.sqrt (∑ j ∈ S, a j ^ 2)
  let rb := Real.sqrt (∑ j ∈ S, b j ^ 2)
  let F := ∑ i, (a i / Ra) * (b i / Rb)
  let T := ∑ i ∈ S, (a i / ra) * (b i / Rb)
  let U := ∑ i ∈ S, (a i / ra) * (b i / rb)
  let v i := b i / Rb
  let w i := if i ∈ S then a i / ra else 0
  have hRb : 0 < Rb := (hρb.trans_le hbLower).trans_le (Real.sqrt_le_sqrt
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun j _ _ ↦ sq_nonneg (b j)))
  have hv i : |v i| ≤ 1 := by
    have hbi : b i ≤ Rb := by
      calc
        _ = Real.sqrt (b i ^ 2) := (Real.sqrt_sq (hb i)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (b j)) (Finset.mem_univ i))
    rw [show v i = b i / Rb from rfl, abs_of_nonneg (div_nonneg (hb i) hRb.le), div_le_one hRb]
    exact hbi
  have hw i : |w i| ≤ 1 := by
    by_cases hi : i ∈ S
    · have hrai : 0 < ra := hρa.trans_le haLower
      have hai : a i ≤ ra := by
        calc
          _ = Real.sqrt (a i ^ 2) := (Real.sqrt_sq (ha i)).symm
          _ ≤ _ := Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) hi)
      simpa only [w, ite_eq_left hi, abs_of_nonneg (div_nonneg (ha i) hrai.le), div_le_one hrai] using hai
    · simp [w, hi]
  have hFirst : |F - T| ≤ η * (1 / ρa + 1 / ρa ^ 2) := by
    have h := abs_normalizedWeightedSum_sub_finset_le a v S ha haSum hv zero_le_one haTail hρa haLower
    simpa only [F, T, v, div_mul_eq_mul_div, ← Finset.sum_div, one_mul] using h
  have hT : T = (∑ i, b i * w i) / Rb := by
    rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [w, hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [w, ite_eq_left hi]
    ring
  have hU : U = (∑ i ∈ S, b i * w i) / rb := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [w, ite_eq_left hi]
    ring
  have hSecond : |T - U| ≤ η * (1 / ρb + 1 / ρb ^ 2) := by
    rw [hT, hU]
    simpa only [one_mul] using
      abs_normalizedWeightedSum_sub_finset_le b w S hb hbSum hw zero_le_one hbTail hρb hbLower
  change |F - U| ≤ _
  exact (abs_sub_le F T U).trans ((add_le_add hFirst hSecond).trans_eq (by ring))

end NHBandPoisson
