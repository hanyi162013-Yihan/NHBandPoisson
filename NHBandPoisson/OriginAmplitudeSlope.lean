module

public import NHBandPoisson.PositiveAmplitudeForms
public import NHBandPoisson.RingAmplitudeShares
public import NHBandPoisson.AlignedCycleAmplitude

/-! Positive semidefinite comparison of the amplitude rows at zero energy. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

/-- The two increments determining the neighborhood shares at one site. -/
noncomputable def ringLocalIncrementDistance {ℓ : ℕ} (y y' : RingIncrements ℓ)
    (k : Fin ℓ) : ℝ :=
  |y.val ((finRotate ℓ).symm k) - y'.val ((finRotate ℓ).symm k)| +
    |y.val k - y'.val k|

theorem ringLocalIncrementDistance_nonneg {ℓ : ℕ} (y y' : RingIncrements ℓ) (k : Fin ℓ) :
    0 ≤ ringLocalIncrementDistance y y' k := by
  unfold ringLocalIncrementDistance
  positivity

theorem sum_ringLocalIncrementDistance {ℓ : ℕ} (y y' : RingIncrements ℓ) :
    (∑ k, ringLocalIncrementDistance y y' k) = 2 * ∑ i, |y.val i - y'.val i| := by
  simp only [ringLocalIncrementDistance, Finset.sum_add_distrib,
    Equiv.sum_comp (finRotate ℓ).symm (fun i ↦ |y.val i - y'.val i|), two_mul]

variable {W n : ℕ}

theorem alignedRowShare_pinned_le (hn : 3 ≤ n + 1) (a : Fin W)
    (x x' : Fin n → ℝ) (k j : Fin (n + 1)) :
    alignedRowShare a (pinnedProfileMass x) (k, a) j ≤
      Real.exp (2 * ringLocalIncrementDistance (pinnedIncrementEquiv n x)
        (pinnedIncrementEquiv n x') k) *
        alignedRowShare a (pinnedProfileMass x') (k, a) j := by
  by_cases hj : Adjacent k j
  · rw [adjacent_iff_rotate] at hj
    have h (i : Fin 3) :
        alignedRowShare a (pinnedProfileMass x) (k, a) (cycleNeighbor k i) ≤
          Real.exp (2 * ringLocalIncrementDistance (pinnedIncrementEquiv n x)
            (pinnedIncrementEquiv n x') k) *
            alignedRowShare a (pinnedProfileMass x') (k, a) (cycleNeighbor k i) := by
      rw [alignedRowShare_eq_localShare hn a x k i, alignedRowShare_eq_localShare hn a x' k i]
      exact localShare_le _ _ _ _ i
    obtain rfl | rfl | rfl := hj
    · exact h 0
    · exact h 1
    · exact h 2
  · simp [alignedRowShare, hj]

theorem alignedAmplitudeScale_div_mass_pinned_le (hn : 3 ≤ n + 1) (a : Fin W)
    (x x' : Fin n → ℝ) (k : Fin (n + 1)) :
    alignedAmplitudeScale a (pinnedProfileMass x) k / pinnedProfileMass x k ≤
      Real.exp (ringLocalIncrementDistance (pinnedIncrementEquiv n x)
        (pinnedIncrementEquiv n x') k) *
        (alignedAmplitudeScale a (pinnedProfileMass x') k / pinnedProfileMass x' k) := by
  let y := pinnedIncrementEquiv n x
  let y' := pinnedIncrementEquiv n x'
  let r := (finRotate (n + 1)).symm k
  have h (u : Fin n → ℝ) :
      alignedAmplitudeScale a (pinnedProfileMass u) k / pinnedProfileMass u k =
        entryVariance W * ∑ j : Fin 3,
          shareNumerator ((pinnedIncrementEquiv n u).val r) ((pinnedIncrementEquiv n u).val k) j := by
    rw [alignedAmplitudeScale, alignedRowMass_eq_supportedMass a _ (fun j ↦ (pinnedProfileMass_pos u j).le),
      sum_if_adjacent_eq_neighbors hn]
    simp_rw [pinnedProfileMass_eq_neighbor_numerator u k, ← Finset.mul_sum]
    rw [mul_left_comm, mul_div_cancel_left₀ _ (pinnedProfileMass_pos u k).ne']
  rw [h, h, mul_left_comm _ (entryVariance W)]
  apply mul_le_mul_of_nonneg_left _ (entryVariance_nonneg W)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ shareNumerator_le (y.val r) (y.val k) (y'.val r) (y'.val k) j

theorem posSemidef_scaled_gram_sum_sub {I J : Type*} [Fintype I] [Fintype J]
    (w w' : J → ℝ) (v : J → I → ℂ) {C : ℝ} (hw : ∀ j, w j ≤ C * w' j) :
    (C • (∑ j, w' j • Matrix.vecMulVec (v j) (star (v j))) -
      ∑ j, w j • Matrix.vecMulVec (v j) (star (v j))).PosSemidef := by
  simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul]
  exact Matrix.posSemidef_sum _ fun j _ ↦
    (Matrix.posSemidef_vecMulVec_self_star (v j)).smul (sub_nonneg.mpr (hw j))

/-- Each origin row has a relative Loewner bound uniform in the width and ring length. -/
theorem normalizedAlignedAmplitudeMoment_zero_scaled_sub_posSemidef
    (hn : 3 ≤ n + 1) (a : Fin W) (x x' : Fin n → ℝ)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a) (b k : Fin (n + 1)) :
    (Real.exp (4 * ringLocalIncrementDistance (pinnedIncrementEquiv n x)
        (pinnedIncrementEquiv n x') k) • normalizedAlignedAmplitudeMoment b a 0
          (pinnedProfileMass x') s k -
      normalizedAlignedAmplitudeMoment b a 0 (pinnedProfileMass x) s k).PosSemidef := by
  let d := ringLocalIncrementDistance (pinnedIncrementEquiv n x) (pinnedIncrementEquiv n x') k
  let p := alignedRowShare a (pinnedProfileMass x) (k, a)
  let p' := alignedRowShare a (pinnedProfileMass x') (k, a)
  let ν := alignedAmplitudeMultiplier s k
  let u := pinnedAmplitudeSiteBasis b
  let v : Fin (n + 1) → ℂ := -Pi.single b 1
  have hν : 0 ≤ ν := (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_alignedAmplitudeMultiplier a hs k)
  have hp := alignedRowShare_nonneg a _ (pinnedProfileMass_pos x) (k, a)
  have hp' := alignedRowShare_nonneg a _ (pinnedProfileMass_pos x') (k, a)
  have hslope : ∀ j, p j ≤ Real.exp (2 * d) * p' j := alignedRowShare_pinned_le hn a x x' k
  have hw (j l : Fin (n + 1)) :
      (1 / 2 : ℝ) * p j * p l ≤ Real.exp (4 * d) * ((1 / 2 : ℝ) * p' j * p' l) := by
    have h := mul_le_mul (hslope j) (hslope l) (hp l) (mul_nonneg (Real.exp_pos _).le (hp' j))
    calc
      _ = (1 / 2 : ℝ) * (p j * p l) := by ring
      _ ≤ (1 / 2 : ℝ) * ((Real.exp (2 * d) * p' j) * (Real.exp (2 * d) * p' l)) :=
        mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by
        rw [show 4 * d = 2 * d + 2 * d by ring, Real.exp_add]
        ring
  have hd : 0 ≤ d := ringLocalIncrementDistance_nonneg _ _ _
  have hβ : ν * p k ≤ Real.exp (4 * d) * (ν * p' k) := by
    calc
      _ ≤ ν * (Real.exp (2 * d) * p' k) := mul_le_mul_of_nonneg_left (hslope k) hν
      _ = Real.exp (2 * d) * (ν * p' k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by linarith only [hd])) (mul_nonneg hν (hp' k))
  unfold normalizedAlignedAmplitudeMoment
  rw [amplitudeSiteMoment_zero_eq_gram _ _ _ (sum_alignedRowShare a _ (pinnedProfileMass_pos x') _),
    amplitudeSiteMoment_zero_eq_gram _ _ _ (sum_alignedRowShare a _ (pinnedProfileMass_pos x) _)]
  change (Real.exp (4 * d) • (_ + (ν * p' k) • Matrix.vecMulVec v (star v)) -
    (_ + (ν * p k) • Matrix.vecMulVec v (star v))).PosSemidef
  rw [smul_add, add_sub_add_comm, smul_smul, ← sub_smul]
  refine Matrix.PosSemidef.add ?_ ((Matrix.posSemidef_vecMulVec_self_star v).smul (sub_nonneg.mpr hβ))
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Matrix.posSemidef_sum _ fun j _ ↦
    posSemidef_scaled_gram_sum_sub _ _ (fun l ↦ u j - u l) (hw j)

end NHBandPoisson
