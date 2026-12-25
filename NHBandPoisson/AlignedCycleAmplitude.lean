module

public import NHBandPoisson.AlignedBondComparison

/-! The two-sided comparison of the actual normalized amplitude moment and its reference. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

/-- The reference minor sum for a fixed amplitude row selection. -/
noncomputable def alignedCycleAmplitudeReference (a : Fin W) (μ : Fin (n + 1) → ℝ)
    (s : Finset (Site W (n + 1))) (z : ℂ) (block : Fin (n + 1) → Fin (n + 1)) : ℝ :=
  cycleAmplitudeReference (fun i ↦ alignedSpectralWeight a μ s (block i))
    (fun i ↦ normalizedAlignedBondMoment a μ s z (block i))

/-- The normalized site moment is the positive spectral part plus the
positive semidefinite remainder. -/
theorem normalizedAlignedAmplitudeMoment_posSemidef
    (b : Fin (n + 1)) (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1) (μ : Fin (n + 1) → ℝ)
    (hμ : ∀ j, 0 < μ j) {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a)
    (k : Fin (n + 1)) : (normalizedAlignedAmplitudeMoment b a z μ s k).PosSemidef := by
  let A := normalizedAlignedAmplitudeMoment b a z μ s k
  let c := alignedSpectralWeight a μ s k / (4 * (W : ℝ))
  have hc : 0 ≤ c := div_nonneg (alignedSpectralWeight_nonneg a μ hμ hs k) (by positivity)
  let v : Fin (n + 1) → ℂ := Pi.single b 1
  have hco : coordinateMoment b (c : ℂ) = c • Matrix.vecMulVec v (star v) := by
    ext i j
    by_cases hi : i = b <;> by_cases hj : j = b <;>
      simp [coordinateMoment, Matrix.vecMulVec_apply, Complex.real_smul, v, hi, hj]
  have hC : (coordinateMoment b (c : ℂ)).PosSemidef := by
    rw [hco]
    exact (Matrix.posSemidef_vecMulVec_self_star v).smul hc
  have h := normalizedAlignedAmplitudeMoment_sub_spectral_posSemidef b a z hz μ hμ hs k
  change (A - coordinateMoment b (c : ℂ)).PosSemidef at h
  simpa only [sub_add_cancel] using h.add hC

theorem alignedCycleAmplitudeReference_nonneg (hn : 3 ≤ n + 1) (a : Fin W)
    (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ)
    (block : Fin (n + 1) → Fin (n + 1)) :
    0 ≤ alignedCycleAmplitudeReference a μ s z block := by
  unfold alignedCycleAmplitudeReference cycleAmplitudeReference
  apply Finset.sum_nonneg
  intro r _
  apply mul_nonneg (alignedSpectralWeight_nonneg a μ hμ hs (block r))
  apply Finset.sum_nonneg
  intro e _
  apply determinantMoment_nonneg
  intro i
  exact (normalizedAlignedBondMoment_posSemidef hn a μ hμ hs z (block (r.succAbove i))).submatrix _

/-- Appendix C.1 for the actual amplitude row selection at any pinned profile. -/
theorem determinantMoment_le_alignedCycleAmplitudeReference (hn : 3 ≤ n + 1)
    (a : Fin W) (μ : Fin (n + 1) → ℝ) (hμ : ∀ j, 0 < μ j)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (block : Fin (n + 1) → Fin (n + 1)) :
    (determinantMoment (fun i ↦ normalizedAlignedAmplitudeMoment 0 a z μ s (block i))).re ≤
      (n + 1 : ℝ) ^ 2 * alignedCycleAmplitudeReference a μ s z block := by
  apply determinantMoment_le_cycleAmplitudeReference _ _
    (fun i ↦ normalizedAlignedAmplitudeMoment_posSemidef 0 a z hz μ hμ hs (block i))
    (fun i ↦ normalizedAlignedBondMoment_posSemidef hn a μ hμ hs z (block i)) 0 _
    (fun i ↦ alignedSpectralWeight_nonneg a μ hμ hs (block i))
  · intro i
    simp [normalizedAlignedAmplitudeMoment, alignedSpectralWeight]
  · intro r
    funext i
    simpa only [minorRowMoments, transformEdgeMoments, Function.comp_apply, Fin.succAbove_zero] using
      normalizedAlignedAmplitudeMoment_submatrix_eq_bonds hn a z μ hμ s (block (r.succAbove i))

/-- Appendix C.3 for the actual amplitude row selection on an increment cube. -/
theorem alignedCycleAmplitudeReference_le_determinantMoment (hn : 3 ≤ n + 1)
    (a : Fin W) (x : Fin n → ℝ)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a) (z : ℂ) (hz : ‖z‖ ≤ 1)
    {η : ℝ} (hy : ∀ e, |(pinnedIncrementEquiv n x).val e| ≤ η)
    (block : Fin (n + 1) → Fin (n + 1)) :
    alignedCycleAmplitudeReference a (pinnedProfileMass x) s z block ≤
      (n + 1 : ℝ) * ((1 + 3 * (W : ℝ)) / ringShareFloor η ^ 2) ^ 4 * (4 * (W : ℝ)) *
        (determinantMoment (fun i ↦ normalizedAlignedAmplitudeMoment 0 a z (pinnedProfileMass x) s (block i))).re := by
  let μ := pinnedProfileMass x
  have hμ := pinnedProfileMass_pos x
  have hW : 0 < (W : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  apply cycleAmplitudeReference_le_determinantMoment _ _ 0 _
    (fun i ↦ alignedSpectralWeight_nonneg a μ hμ hs (block i))
    (by positivity) (by positivity)
  · intro i
    exact normalizedAlignedAmplitudeMoment_sub_spectral_posSemidef 0 a z hz μ hμ hs (block i)
  · intro r
    funext i
    simpa only [minorRowMoments, transformEdgeMoments, Function.comp_apply, Fin.succAbove_zero] using
      normalizedAlignedAmplitudeMoment_submatrix_eq_bonds hn a z μ hμ s (block (r.succAbove i))
  · intro r e
    exact determinantMoment_normalizedAlignedBond_deleted_le hn a x hs z hz hy (block ∘ r.succAbove) e

end NHBandPoisson
