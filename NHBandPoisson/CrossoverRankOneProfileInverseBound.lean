module

public import NHBandPoisson.CriticalRingMassReadout
public import NHBandPoisson.RingIncrementPathCell

/-! The reciprocal profile factor in (16.3) is bounded by the
exponential of the total variation of the log increments. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem abs_sub_prefixBonds_sum_le {ℓ : ℕ} (b : Fin ℓ → ℝ) (i j : Fin ℓ) :
    |(∑ k ∈ prefixBonds i, b k)-(∑ k ∈ prefixBonds j, b k)| ≤ ∑ k, |b k| := by
  have hBound (s t : Finset (Fin ℓ)) (hst : s ⊆ t) :
      |(∑ k ∈ t, b k)-(∑ k ∈ s, b k)| ≤ ∑ k, |b k| := by
    have hDiff : (∑ k ∈ t \ s, b k) + (∑ k ∈ s, b k) = ∑ k ∈ t, b k :=
      Finset.sum_sdiff hst
    rw [← hDiff,add_sub_cancel_right]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ abs_nonneg _))
  have hMono : Monotone (prefixBonds (ℓ := ℓ)) := by
    intro s t hst k hk
    simp only [prefixBonds,Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact hk.trans_le hst
  rcases le_total i j with h | h
  · rw [abs_sub_comm]
    exact hBound _ _ (hMono h)
  · exact hBound _ _ (hMono h)

theorem inv_crossoverRankOneProfile_site_le {ℓ : ℕ} (hℓ : 0 < ℓ)
    (b : RingIncrements ℓ) (i : Fin ℓ) :
    let f := ringScaledBlockMassPath ℓ 1 (ringIncrementPathReadout ℓ 1 b)
    (f (quadraticRingSiteTime i))⁻¹ ≤ Real.exp (∑ k, |b.val k|) := by
  intro f
  let s (j : Fin ℓ) := ∑ k ∈ prefixBonds j, b.val k
  have hSite (j : Fin ℓ) :
      exponentialPath 1 (ringIncrementPathReadout ℓ 1 b) (quadraticRingSiteTime j) =
        Real.exp (s j) := by
    simp only [exponentialPath_apply,ringIncrementPathReadout_at_site,one_mul,s]
  have hInv :
      (f (quadraticRingSiteTime i))⁻¹ = (∑ j : Fin ℓ, Real.exp (s j-s i))/(ℓ:ℝ) := by
    simp only [f,ringScaledBlockMassPath,ContinuousMap.smul_apply,smul_eq_mul,mul_inv,inv_inv,hSite,
      ← Real.exp_neg,ringPathSiteMean_apply]
    rw [div_mul_eq_mul_div,Finset.sum_mul]
    simp only [← Real.exp_add,sub_eq_add_neg]
  rw [hInv]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hℓ)).mpr
  calc
    _ ≤ ∑ _ : Fin ℓ, Real.exp (∑ k, |b.val k|) := Finset.sum_le_sum fun j _ ↦
      Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_sub_prefixBonds_sum_le _ j i))
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

theorem crossoverRankOneProfile_inverse_mean_le {ℓ : ℕ} (hℓ : 0 < ℓ)
    (b : RingIncrements ℓ) :
    let f := ringScaledBlockMassPath ℓ 1 (ringIncrementPathReadout ℓ 1 b)
    (∑ j : Fin ℓ, (f (quadraticRingSiteTime j))⁻¹)/(ℓ:ℝ) ≤
      Real.exp (∑ k, |b.val k|) := by
  intro f
  apply (div_le_iff₀ (Nat.cast_pos.mpr hℓ)).mpr
  calc
    _ ≤ ∑ _ : Fin ℓ, Real.exp (∑ k, |b.val k|) := Finset.sum_le_sum fun j _ ↦
      inv_crossoverRankOneProfile_site_le hℓ b j
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]

end NHBandPoisson
