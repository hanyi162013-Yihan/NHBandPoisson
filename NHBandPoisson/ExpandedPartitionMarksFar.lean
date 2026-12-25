module

public import NHBandPoisson.PoissonMarkTransfer
public import NHBandPoisson.ExpandedPartitionThreshold

/-! Section 7.3, Step 5. On paths of arbitrary length each individual
mark is at most the sum Γ. The derivative test at the absolute scale
`c` thus discards at most `c² Γ` of the conditional mass. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {W l : ℕ}

theorem poissonDerivativeShare_mono (p : OpenSpectralSample W l) {b b' : ℝ} (hb : b ≤ b') :
    poissonDerivativeShare p b ≤ poissonDerivativeShare p b' := by
  have hf (i : Site W l) : 0 ≤ poissonSampleMark p i := poissonOpenMark_nonneg _ _ _
  have hΓ := Finset.sum_nonneg (s:=Finset.univ) (fun i _ ↦ hf i)
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hΓ)
  unfold poissonDerivativeWeight
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (h.trans_le (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg W)))).elim
  · exact hf i
  · exact le_rfl

/-- Pointwise derivative loss for the long-path regime, including zero marks. -/
theorem expanded_partition_derivative_share_far (hw : 1 ≤ W) (p : OpenSpectralSample W l)
    (c : ℝ) :
    poissonDerivativeShare p (c / W) ≤ ENNReal.ofReal (c^2) * openSpectralAggregateRowMark p := by
  let f := poissonSampleMark p
  let Γ := ∑ i, f i
  have hf (i : Site W l) : 0 ≤ f i := poissonOpenMark_nonneg _ _ _
  have hΓ : 0 ≤ Γ := Finset.sum_nonneg fun i _ ↦ hf i
  rw [← poissonSampleMark_sum, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change poissonDerivativeWeight p (c / W) / Γ ≤ c^2 * Γ
  rcases hΓ.eq_or_lt with h|h
  · simp [← h]
  rw [div_le_iff₀ h]
  change (∑ i, if (Real.sqrt (f i))⁻¹ < c / W * W then f i else 0) ≤ c^2 * Γ * ∑ i, f i
  rw [div_mul_cancel₀ _ (by positivity : (W:ℝ) ≠ 0), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := hf i
  split_ifs with ht
  · rcases hi.eq_or_lt with hzero|hpos
    · simp [← hzero]
    have hs := Real.sqrt_pos_of_pos hpos
    rw [← one_div, div_lt_iff₀ hs] at ht
    have hk := pow_le_pow_left₀ zero_le_one ht.le 2
    rw [one_pow, mul_pow, Real.sq_sqrt hi] at hk
    have hle : f i ≤ Γ := Finset.single_le_sum (fun j _ ↦ hf j) (Finset.mem_univ i)
    exact le_mul_of_one_le_left hi (hk.trans (mul_le_mul_of_nonneg_left hle (sq_nonneg c)))
  · exact mul_nonneg (mul_nonneg (sq_nonneg _) h.le) hi

/-- The far derivative tail costs at most `c² / π` per site and unit area.
There is no lower bound on the width other than positivity. -/
theorem expanded_partition_derivative_disk_far (hw : 1 ≤ W) (l : ℕ) (z : ℂ) (r c : ℝ) :
    (∫⁻ p in openSpectralDiskEvent z r, poissonDerivativeShare p (c / W)
      ∂openSpectralCountingLaw W l) ≤
      ENNReal.ofReal (c^2 / Real.pi * ((W*l:ℕ):ℝ)) * volume (ball z r) := by
  have h := lintegral_poissonRimMark_le (l:=l) hw Finset.univ z r
  simp only [poissonSampleMark_sum, Finset.card_univ, card_site] at h
  refine (lintegral_mono (fun p ↦ expanded_partition_derivative_share_far hw p c)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left h bot_le).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    show c^2 / Real.pi = c^2 * (1/Real.pi) by ring, ENNReal.ofReal_mul (sq_nonneg _)]
  ac_rfl

end NHBandPoisson
