module

public import EllipticLaw.Section4.WeightedPairCycleBound

/-! # The weighted cycle estimate only needs diffusion of the actual alternating row kernel, not small off-diagonal entries of a separately diagonalized profile -/

@[expose] public section
noncomputable section
open EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem alternating_cycle_activity_kernel_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hRow : ∀ i, (∑ j, T i j) ≤ 1) (hCol : ∀ j, (∑ i, T i j) ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hKernel : ∀ i j, alternatingRowKernel T i j ≤ ε) (k : ℕ) :
    (∑ c ∈ cyclesOfLength k, permutationActivity (alternatingRowKernel T) c.support c) ≤
      Fintype.card ι * ε * 2 ^ k := by
  by_cases hk : k = 0
  · subst k
    rw [cyclesOfLength_zero, Finset.sum_empty]
    positivity
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    apply (sum_filtered_cycle_activity_le_trace _ (alternatingRowKernel_nonneg T hT) (by omega)).trans
    have h := trace_pow_le_bounded_row (alternatingRowKernel T) (alternatingRowKernel_nonneg T hT)
      (by norm_num : (0 : ℝ) ≤ 2) hε (alternatingRowKernel_row_sum_le_two T hT hRow hCol) hKernel j
    apply h.trans
    rw [pow_succ]
    have h0 : (0 : ℝ) ≤ Fintype.card ι * ε * 2 ^ j := by positivity
    nlinarith

theorem short_cycle_activity_kernel_bound (T : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hRow : ∀ i, (∑ j, T i j) ≤ 1) (hCol : ∀ j, (∑ i, T i j) ≤ 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hKernel : ∀ i j, alternatingRowKernel T i j ≤ ε) (L : ℕ) :
    (∑ c ∈ shortCycles L, permutationActivity (alternatingRowKernel T) c.support c) ≤
      Fintype.card ι * ε * 2 ^ L := by
  have h := short_cycle_activity_by_length (alternatingRowKernel T) (fun _ => (1 : ℝ)) L
  simp only [one_mul] at h
  rw [h]
  calc
    _ ≤ ∑ j ∈ Finset.range L, (Fintype.card ι : ℝ) * ε * 2 ^ j :=
      Finset.sum_le_sum (fun j _ => alternating_cycle_activity_kernel_bound T hT hRow hCol hε hKernel j)
    _ = (Fintype.card ι : ℝ) * ε * ∑ j ∈ Finset.range L, (2 : ℝ) ^ j :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_two_powers_le L) (by positivity)

theorem weighted_pair_cycle_normalized_kernel_bound (T k : Profile ι) (hT : ∀ i j, 0 ≤ T i j)
    (hN : 0 < Fintype.card ι) (hZ : 0 < Matrix.permanent T)
    (hRow : ∀ i, (∑ j, T i j) ≤ 1) (hCol : ∀ j, (∑ i, T i j) ≤ 2)
    (hk : ∀ i j, 1 ≤ k i j) {K C₀ ε : ℝ} (hK : 3 ≤ K) (hkK : ∀ i j, k i j ≤ K)
    (hε : 0 ≤ ε) (hKernel : ∀ i j, alternatingRowKernel T i j ≤ ε)
    (hShared : (∑ i, ∑ j, (k i j - 1) * T i j ^ 2) ≤ C₀ * Fintype.card ι * ε)
    {L m : ℕ} (hL : 0 < L) (hm : 0 < m) :
    0 ≤ Real.log (pairCycleExpectation T hT hZ k) / Fintype.card ι ∧
    Real.log (pairCycleExpectation T hT hZ k) / Fintype.card ι ≤
      Real.log 3 / (L : ℝ) + (-2 * Real.log (Matrix.permanent T) / Fintype.card ι) / m +
        K ^ m * (C₀ + 2 ^ L) * ε / m := by
  have hNr : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hN
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨div_nonneg (Real.log_nonneg (pairCycleExpectation_one_le T k hT hZ hk)) hNr.le, ?_⟩
  have h := weighted_pair_cycle_log_bound T k hT hZ hRow hk hK hkK hL hm
  have hCycles := short_cycle_activity_kernel_bound T hT hRow hCol hε hKernel L
  have hAct := add_le_add hShared hCycles
  have hScaled := mul_le_mul_of_nonneg_left hAct (pow_nonneg (show 0 ≤ K by linarith) m)
  have hUpper := h.trans (add_le_add (le_refl ((Fintype.card ι : ℝ) * Real.log 3 / (L : ℝ)))
    (div_le_div_of_nonneg_right (add_le_add (le_refl (-2 * Real.log (Matrix.permanent T))) hScaled) hmr.le))
  have hDiv := div_le_div_of_nonneg_right hUpper hNr.le
  convert hDiv using 1 <;> field_simp <;> ring

end PeriodicBands
