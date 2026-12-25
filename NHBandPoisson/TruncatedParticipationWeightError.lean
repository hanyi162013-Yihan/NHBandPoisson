module

public import NHBandPoisson.WeightedSiteParticipationCLT

/-! Deterministic stability of a normalized participation sum when
blocks with small total mass are omitted. -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace NHBandPoisson

theorem abs_normalizedWeightedSum_sub_finset_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a z : ι → ℝ) (S : Finset ι) {M η ρ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (haSum : (∑ i, a i) ≤ 1) (hz : ∀ i, |z i| ≤ M)
    (hM : 0 ≤ M) (hTail : ∑ i ∈ Finset.univ \ S, a i ≤ η)
    (hρ : 0 < ρ) (hR : ρ ≤ Real.sqrt (∑ i ∈ S, a i ^ 2)) :
    |(∑ i, a i * z i) / Real.sqrt (∑ i, a i ^ 2) -
      (∑ i ∈ S, a i * z i) / Real.sqrt (∑ i ∈ S, a i ^ 2)| ≤
        M * η * (1 / ρ + 1 / ρ ^ 2) := by
  let T := Finset.univ \ S
  let R := Real.sqrt (∑ i, a i ^ 2)
  let r := Real.sqrt (∑ i ∈ S, a i ^ 2)
  let d := ∑ i ∈ T, a i
  let X := ∑ i ∈ S, a i * z i
  let Y := ∑ i ∈ T, a i * z i
  have h2 (i : ι) : 0 ≤ a i ^ 2 := sq_nonneg _
  have hd : 0 ≤ d := Finset.sum_nonneg fun i _ ↦ ha i
  have hdη : d ≤ η := hTail
  have hη : 0 ≤ η := hd.trans hdη
  have hr : 0 < r := hρ.trans_le hR
  have hRR : r ≤ R := Real.sqrt_le_sqrt
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ h2 i)
  have hRad : R - r ≤ d := by
    have hSquare : ∑ i ∈ T, a i ^ 2 ≤ d ^ 2 := by
      exact Finset.sum_sq_le_sq_sum_of_nonneg (s := T) (f := a) fun i _ ↦ ha i
    have hs (s : Finset ι) : 0 ≤ ∑ i ∈ s, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ h2 i
    have hSplit : (∑ i ∈ T, a i ^ 2) + ∑ i ∈ S, a i ^ 2 = ∑ i, a i ^ 2 :=
      Finset.sum_sdiff (Finset.subset_univ S)
    have hR2 : R ^ 2 = ∑ i, a i ^ 2 := Real.sq_sqrt (hs Finset.univ)
    have hr2 : r ^ 2 = ∑ i ∈ S, a i ^ 2 := Real.sq_sqrt (hs S)
    have hP : R ^ 2 ≤ (r + d) ^ 2 := by nlinarith [mul_nonneg hr.le hd]
    have := (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg hr.le hd)).mp hP
    linarith
  have hNumerator (s : Finset ι) : |∑ i ∈ s, a i * z i| ≤ M * ∑ i ∈ s, a i := by
    calc
      _ ≤ ∑ i ∈ s, |a i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, M * a i := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul, abs_of_nonneg (ha i), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hz i) (ha i)
      _ = _ := by rw [Finset.mul_sum]
  have hX : |X| ≤ M := (hNumerator S).trans (by
    nth_rw 2 [← mul_one M]
    apply mul_le_mul_of_nonneg_left _ hM
    calc
      _ ≤ ∑ i, a i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ ha i
      _ ≤ 1 := haSum)
  have hY : |Y| ≤ M * η := (hNumerator T).trans (mul_le_mul_of_nonneg_left hdη hM)
  have hRpos := hr.trans_le hRR
  have hSplit : Y + X = ∑ i, a i * z i := Finset.sum_sdiff (Finset.subset_univ S)
  change |(∑ i, a i * z i) / R - X / r| ≤ _
  rw [← hSplit, show (Y + X) / R - X / r = Y / R - X * ((R - r) / (R * r)) by
    field_simp; ring]
  have hInv : (R - r) / (R * r) ≤ η / ρ ^ 2 := by
    apply div_le_div₀ hη (hRad.trans hdη) (by positivity)
    rw [pow_two]
    exact mul_le_mul hR (hR.trans hRR) hρ.le hr.le |>.trans (le_of_eq (mul_comm r R))
  calc
    _ ≤ |Y / R| + |X * ((R - r) / (R * r))| := abs_sub _ _
    _ ≤ M * η / ρ + M * (η / ρ ^ 2) := by
      apply add_le_add
      · rw [abs_div, abs_of_pos hRpos]
        exact div_le_div₀ (mul_nonneg hM hη) hY hρ (hR.trans hRR)
      · rw [abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hRR) (by positivity))]
        exact mul_le_mul hX hInv (by positivity) hM
    _ = _ := by ring

theorem abs_normalizedParticipation_sub_finset_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a z : ι → ℝ) (S : Finset ι) {M η ρ : ℝ}
    (ha : ∀ i, 0 ≤ a i) (haSum : ∑ i, a i = 1) (hz : ∀ i, |z i| ≤ M)
    (hM : 0 ≤ M) (hTail : ∑ i ∈ Finset.univ \ S, a i ≤ η)
    (hρ : 0 < ρ) (hR : ρ ≤ Real.sqrt (∑ i ∈ S, a i ^ 4)) :
    |(∑ i, a i ^ 2 * z i) / Real.sqrt (∑ i, a i ^ 4) -
      (∑ i ∈ S, a i ^ 2 * z i) / Real.sqrt (∑ i ∈ S, a i ^ 4)| ≤
        M * η * (1 / ρ + 1 / ρ ^ 2) := by
  have h2 (i : ι) : a i ^ 2 ≤ a i := by
    have hOne : a i ≤ 1 := by
      rw [← haSum]
      exact Finset.single_le_sum (fun j _ ↦ ha j) (Finset.mem_univ i)
    nlinarith [mul_nonneg (ha i) (sub_nonneg.mpr hOne)]
  have hSum : (∑ i, a i ^ 2) ≤ 1 := (Finset.sum_le_sum fun i _ ↦ h2 i).trans haSum.le
  have hOmitted : (∑ i ∈ Finset.univ \ S, a i ^ 2) ≤ η :=
    (Finset.sum_le_sum fun i _ ↦ h2 i).trans hTail
  have hPower (i : ι) : (a i ^ 2) ^ 2 = a i ^ 4 := by ring
  have hLower : ρ ≤ Real.sqrt (∑ i ∈ S, (a i ^ 2) ^ 2) := by simpa only [hPower] using hR
  simpa only [hPower] using
    abs_normalizedWeightedSum_sub_finset_le (fun i ↦ a i ^ 2) z S (fun _ ↦ sq_nonneg _)
      hSum hz hM hOmitted hρ hLower

end NHBandPoisson
