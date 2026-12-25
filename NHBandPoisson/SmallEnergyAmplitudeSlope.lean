module

public import NHBandPoisson.OriginAmplitudeSlope

/-! The positive Gram representation gives uniform slopes when the width
times the squared spectral radius stays bounded. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace NHBandPoisson

variable {W n : ℕ}

/-- At bounded scaled energy, a fixed number of draws suffices to make
the varying-mean moment a sum of Gram forms with positive coefficients. -/
theorem normalizedAlignedAmplitudeMoment_scaled_sub_posSemidef_of_smallEnergy
    (hn : 3 ≤ n + 1) (a : Fin W) (x x' : Fin n → ℝ)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a) (b k : Fin (n + 1))
    (z : ℂ) {N : ℕ} (hN : 0 < N) (hz : 3 * (W : ℝ) * ‖z‖ ^ 2 ≤ N) :
    (Real.exp ((2 * (N : ℝ) + 4) * ringLocalIncrementDistance (pinnedIncrementEquiv n x)
        (pinnedIncrementEquiv n x') k) • normalizedAlignedAmplitudeMoment b a z
          (pinnedProfileMass x') s k -
      normalizedAlignedAmplitudeMoment b a z (pinnedProfileMass x) s k).PosSemidef := by
  let d := ringLocalIncrementDistance (pinnedIncrementEquiv n x) (pinnedIncrementEquiv n x') k
  let p := alignedRowShare a (pinnedProfileMass x) (k, a)
  let p' := alignedRowShare a (pinnedProfileMass x') (k, a)
  let ν := alignedAmplitudeMultiplier s k
  let w := 1 - ν * ‖z‖ ^ 2 / (N : ℝ)
  let C (q : Fin (n + 1) → ℝ) := (∑ j ∈ Finset.univ.erase k, q j) + w * q k
  let u := pinnedAmplitudeSiteBasis b
  let v := amplitudeDrawVector b k z
  let E := (2 * (N : ℝ) + 4) * d
  have hd : 0 ≤ d := ringLocalIncrementDistance_nonneg _ _ _
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hν : 0 ≤ ν :=
    (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_alignedAmplitudeMultiplier a hs k)
  have hw : 0 ≤ w := by
    have hs₁ : (1 : ℝ) ≤ (survivingBlockRows s k).card := by
      exact_mod_cast survivingBlockRows_card_pos a hs k
    have hνW : ν ≤ 3 * (W : ℝ) := div_le_self (by positivity) hs₁
    unfold w
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      ((mul_le_mul_of_nonneg_right hνW (sq_nonneg _)).trans hz))
  have hp := alignedRowShare_nonneg a _ (pinnedProfileMass_pos x) (k, a)
  have hp' := alignedRowShare_nonneg a _ (pinnedProfileMass_pos x') (k, a)
  have hslope : ∀ j, p j ≤ Real.exp (2 * d) * p' j := alignedRowShare_pinned_le hn a x x' k
  have hC (q : Fin (n + 1) → ℝ) (hq : ∀ j, 0 ≤ q j) : 0 ≤ C q :=
    add_nonneg (Finset.sum_nonneg fun j _ ↦ hq j) (mul_nonneg hw (hq k))
  have hCratio : C p ≤ Real.exp (2 * d) * C p' := by
    unfold C
    rw [mul_add, Finset.mul_sum, mul_left_comm _ w]
    exact add_le_add (Finset.sum_le_sum fun j _ ↦ hslope j)
      (mul_le_mul_of_nonneg_left (hslope k) hw)
  have hcov (j l : Fin (n + 1)) :
      C p * ((1 / 2 : ℝ) * p j * p l) ≤
        Real.exp E * (C p' * ((1 / 2 : ℝ) * p' j * p' l)) := by
    have h₁ := mul_le_mul hCratio (hslope j) (hp j)
      (mul_nonneg (Real.exp_pos _).le (hC p' hp'))
    have h₂ := mul_le_mul h₁ (hslope l) (hp l)
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hC p' hp'))
        (mul_nonneg (Real.exp_pos _).le (hp' j)))
    calc
      _ = (1 / 2 : ℝ) * (C p * p j * p l) := by ring
      _ ≤ (1 / 2 : ℝ) * ((Real.exp (2 * d) * C p' * (Real.exp (2 * d) * p' j)) *
          (Real.exp (2 * d) * p' l)) := mul_le_mul_of_nonneg_left h₂ (by norm_num)
      _ = Real.exp (6 * d) * (C p' * ((1 / 2 : ℝ) * p' j * p' l)) := by
        rw [show 6 * d = 2 * d + 2 * d + 2 * d by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [E]; nlinarith only [hN₁, hd]))
        (mul_nonneg (hC p' hp') (by positivity [hp' j, hp' l]))
  have hdraw (f : Fin N → Fin (n + 1)) :
      (ν * p k) * drawProductWeight p f ≤ Real.exp E * ((ν * p' k) * drawProductWeight p' f) := by
    have hP : drawProductWeight p f ≤ Real.exp ((N : ℝ) * (2 * d)) * drawProductWeight p' f := by
      unfold drawProductWeight
      calc
        _ ≤ ∏ j, Real.exp (2 * d) * p' (f j) :=
          Finset.prod_le_prod₀ (fun j _ ↦ hp (f j)) (fun j _ ↦ hslope (f j))
        _ = _ := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          simp [nsmul_eq_mul]
    have hβ : ν * p k ≤ Real.exp (2 * d) * (ν * p' k) := by
      have h := mul_le_mul_of_nonneg_left (hslope k) hν
      simpa only [mul_left_comm] using h
    calc
      _ ≤ (Real.exp (2 * d) * (ν * p' k)) * (Real.exp ((N : ℝ) * (2 * d)) * drawProductWeight p' f) :=
        mul_le_mul hβ hP (Finset.prod_nonneg fun j _ ↦ hp (f j))
          (mul_nonneg (Real.exp_pos _).le (mul_nonneg hν (hp' k)))
      _ = Real.exp (2 * d + (N : ℝ) * (2 * d)) * ((ν * p' k) * drawProductWeight p' f) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by dsimp [E]; nlinarith only [hd]))
        (mul_nonneg (mul_nonneg hν (hp' k)) (Finset.prod_nonneg fun j _ ↦ hp' (f j)))
  unfold normalizedAlignedAmplitudeMoment
  rw [amplitudeSiteMoment_eq_positive_gram_sums b k _ (sum_alignedRowShare a _ (pinnedProfileMass_pos x') _) ν z hN,
    amplitudeSiteMoment_eq_positive_gram_sums b k _ (sum_alignedRowShare a _ (pinnedProfileMass_pos x) _) ν z hN]
  change (Real.exp E •
      (C p' • (∑ j, ∑ l, ((1 / 2 : ℝ) * p' j * p' l) • Matrix.vecMulVec (u j - u l) (star (u j - u l))) +
        (ν * p' k) • (∑ f : Fin N → Fin (n + 1), drawProductWeight p' f •
          Matrix.vecMulVec (drawVectorAverage v f) (star (drawVectorAverage v f)))) -
      (C p • (∑ j, ∑ l, ((1 / 2 : ℝ) * p j * p l) • Matrix.vecMulVec (u j - u l) (star (u j - u l))) +
        (ν * p k) • (∑ f : Fin N → Fin (n + 1), drawProductWeight p f •
          Matrix.vecMulVec (drawVectorAverage v f) (star (drawVectorAverage v f))))).PosSemidef
  rw [smul_add, add_sub_add_comm]
  simp only [Finset.smul_sum, smul_smul]
  refine Matrix.PosSemidef.add ?_ ?_
  · rw [← Finset.sum_sub_distrib]
    apply Matrix.posSemidef_sum
    intro j _
    simpa only [Finset.smul_sum, smul_smul] using
      posSemidef_scaled_gram_sum_sub _ _ (fun l ↦ u j - u l) (hcov j)
  · simpa only [Finset.smul_sum, smul_smul] using
      posSemidef_scaled_gram_sum_sub _ _ (drawVectorAverage v) hdraw

end NHBandPoisson
