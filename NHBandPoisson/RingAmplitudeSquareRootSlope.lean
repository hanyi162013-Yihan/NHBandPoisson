module

public import NHBandPoisson.AmplitudeFormPerturbation
public import NHBandPoisson.OriginJacobianSlope

/-! Comparing the exact amplitude forms bounds the true Jacobian's log
slope by a constant plus the square root of the scaled energy. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

theorem normalizedAlignedAmplitudeMoment_scaled_sub_posSemidef_of_sqrtEnergy {W n : ℕ}
    (hn : 3 ≤ n + 1) (a : Fin W) (x x' : Fin n → ℝ)
    {s : Finset (Site W (n + 1))} (hs : s ∈ transverseDiagonalSubsets a) (b k : Fin (n + 1))
    (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (Real.exp ((6 + 4 * Real.sqrt (3 * (W : ℝ)) * ‖z‖) *
        ringLocalIncrementDistance (pinnedIncrementEquiv n x) (pinnedIncrementEquiv n x') k) •
      normalizedAlignedAmplitudeMoment b a z (pinnedProfileMass x') s k -
      normalizedAlignedAmplitudeMoment b a z (pinnedProfileMass x) s k).PosSemidef := by
  let d := ringLocalIncrementDistance (pinnedIncrementEquiv n x) (pinnedIncrementEquiv n x') k
  let p := alignedRowShare a (pinnedProfileMass x) (k, a)
  let q := alignedRowShare a (pinnedProfileMass x') (k, a)
  let ν := alignedAmplitudeMultiplier s k
  let C := 6 + 4 * Real.sqrt (3 * (W : ℝ)) * ‖z‖
  have hd : 0 ≤ d := ringLocalIncrementDistance_nonneg _ _ _
  have hν : 0 ≤ ν :=
    (by norm_num : (0 : ℝ) ≤ 3).trans (three_le_alignedAmplitudeMultiplier a hs k)
  have hνW : ν ≤ 3 * (W : ℝ) := by
    have hs₁ : (1 : ℝ) ≤ (survivingBlockRows s k).card := by
      exact_mod_cast survivingBlockRows_card_pos a hs k
    exact div_le_self (by positivity) hs₁
  have hQ : ∀ j, 0 ≤ q j := alignedRowShare_nonneg a _ (pinnedProfileMass_pos x') (k, a)
  have hp : ∑ j, p j = 1 := sum_alignedRowShare a _ (pinnedProfileMass_pos x) (k, a)
  have hq : ∑ j, q j = 1 := sum_alignedRowShare a _ (pinnedProfileMass_pos x') (k, a)
  have hpq : ∀ j, p j ≤ Real.exp (2 * d) * q j := alignedRowShare_pinned_le hn a x x' k
  have hqp : ∀ j, q j ≤ Real.exp (2 * d) * p j := by
    intro j
    have h := alignedRowShare_pinned_le hn a x' x k j
    simpa only [d, ringLocalIncrementDistance, abs_sub_comm] using h
  have hP := normalizedAlignedAmplitudeMoment_posSemidef b a z hz _ (pinnedProfileMass_pos x) hs k
  have hQ' := normalizedAlignedAmplitudeMoment_posSemidef b a z hz _ (pinnedProfileMass_pos x') hs k
  change (Real.exp (C * d) • normalizedAlignedAmplitudeMoment b a z (pinnedProfileMass x') s k -
    normalizedAlignedAmplitudeMoment b a z (pinnedProfileMass x) s k).PosSemidef
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((hQ'.smul (Real.exp_pos _).le).isHermitian.sub hP.isHermitian) ?_
  intro v
  let f (j : Fin (n + 1)) := if j = b then 0 else conj (v j)
  let F (j : Fin (n + 1)) := f j - f k
  let ξ := conj (v b)
  unfold normalizedAlignedAmplitudeMoment
  change 0 ≤ star v ⬝ᵥ
    ((Real.exp (C * d) • amplitudeSiteMoment b k q (ν * q k) z -
      amplitudeSiteMoment b k p (ν * p k) z) *ᵥ v)
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    quadratic_amplitudeSiteMoment b k q _ z hq, quadratic_amplitudeSiteMoment b k p _ z hp,
    Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
  apply Complex.zero_le_real.mpr
  apply sub_nonneg.mpr
  change amplitudeForm p F ν k z ξ ≤ Real.exp (C * d) * amplitudeForm q F ν k z ξ
  have hForm : 0 ≤ amplitudeForm q F ν k z ξ :=
    add_nonneg (amplitudeVariance_nonneg q F hQ hq) (mul_nonneg (mul_nonneg hν (hQ k)) (sq_nonneg _))
  refine (amplitudeForm_le_of_relative_share_bounds F hQ hp hq (by positivity) hν hpq hqp k z ξ).trans ?_
  apply mul_le_mul_of_nonneg_right _ hForm
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hνW) (norm_nonneg z)
  have h₁ := mul_le_mul_of_nonneg_right h hd
  unfold C
  nlinarith only [h₁]

theorem log_ringJacobianPrefactor_sub_le_of_sqrtEnergy (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (y y' : RingIncrements (n + 1)) :
    Real.log (ringJacobianPrefactor m n z y).toReal - Real.log (ringJacobianPrefactor m n z y').toReal ≤
      (44 + 24 * Real.sqrt (3 * ((m + 2 : ℕ) : ℝ)) * ‖z‖) * ∑ i, |y.val i - y'.val i| := by
  let C := 6 + 4 * Real.sqrt (3 * ((m + 2 : ℕ) : ℝ)) * ‖z‖
  have hC : 0 ≤ C := by unfold C; positivity
  have h := log_ringJacobianPrefactor_sub_le_of_row_slope m n hn z hz hC y y'
    (fun s hs j ↦ by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        normalizedAlignedAmplitudeMoment_scaled_sub_posSemidef_of_sqrtEnergy hn (0 : Fin (m + 2))
          ((pinnedIncrementEquiv n).symm y) ((pinnedIncrementEquiv n).symm y') hs 0 j z hz)
  refine h.trans_eq ?_
  unfold C
  ring

end NHBandPoisson
