module

public import NHBandPoisson.OriginJacobianSlope
public import NHBandPoisson.SmallEnergyAmplitudeSlope

/-! The varying spectral energy can be included in the log tilt at the origin. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

theorem log_ringJacobianPrefactor_sub_le_of_smallEnergy (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {N : ℕ} (hN : 0 < N) (hSmall : 3 * ((m + 2 : ℕ) : ℝ) * ‖z‖ ^ 2 ≤ N)
    (y y' : RingIncrements (n + 1)) :
    Real.log (ringJacobianPrefactor m n z y).toReal - Real.log (ringJacobianPrefactor m n z y').toReal ≤
      (8 + 6 * (2 * (N : ℝ) + 4)) * ∑ i, |y.val i - y'.val i| := by
  apply log_ringJacobianPrefactor_sub_le_of_row_slope m n hn z hz (by positivity)
  dsimp only
  intro s hs j
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    normalizedAlignedAmplitudeMoment_scaled_sub_posSemidef_of_smallEnergy hn (0 : Fin (m + 2))
      ((pinnedIncrementEquiv n).symm y) ((pinnedIncrementEquiv n).symm y') hs 0 j z hN hSmall

private theorem localShare_sub_le (u v u' v' : ℝ) (j : Fin 3) :
    localShare u v j - localShare u' v' j ≤ 2 * (|u - u'| + |v - v'|) := by
  let d := 2 * (|u - u'| + |v - v'|)
  let p := localShare u v j
  let p' := localShare u' v' j
  have hp := localShare_pos u v j
  have hp₁ : p ≤ 1 := by
    rw [← sum_localShare u v]
    exact Finset.single_le_sum (fun i _ ↦ (localShare_pos u v i).le) (Finset.mem_univ j)
  have hd : 0 ≤ d := by unfold d; positivity
  have h := localShare_le u v u' v' j
  change p ≤ Real.exp d * p' at h
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-d)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  have he : 0 ≤ 1 - Real.exp (-d) := sub_nonneg.mpr ((Real.exp_le_one_iff).mpr (neg_nonpos.mpr hd))
  have hle := Real.add_one_le_exp (-d)
  change p - p' ≤ d
  calc
    _ ≤ (1 - Real.exp (-d)) * p := by linarith only [hmul]
    _ ≤ (1 - Real.exp (-d)) * 1 := mul_le_mul_of_nonneg_left hp₁ he
    _ ≤ _ := by linarith only [hle]

private theorem localShare_self_eq_inv_neighborhoodRatio (u v : ℝ) :
    localShare u v 1 = (neighborhoodRatio u v)⁻¹ := by
  rw [localShare, Fin.sum_univ_three]
  norm_num [shareNumerator, neighborhoodRatio, add_comm]

/-- Changing the spectral parameter from zero adds a global Lipschitz term
whose constant is at most twelve times the width times the squared radius. -/
theorem periodicEnergy_correction_sub_le {ℓ : ℕ} (q : ℝ) (hq : 0 ≤ q) (y y' : RingIncrements ℓ) :
    (periodicEnergy 0 y.val - periodicEnergy q y.val) -
      (periodicEnergy 0 y'.val - periodicEnergy q y'.val) ≤
        (12 * q) * ∑ i, |y.val i - y'.val i| := by
  let p (x : RingIncrements ℓ) (j : Fin ℓ) := localShare (x.val ((finRotate ℓ).symm j)) (x.val j) 1
  have hgap (x : RingIncrements ℓ) :
      periodicEnergy 0 x.val - periodicEnergy q x.val = -(3 * q) * (∑ j, p x j) + q * (ℓ : ℝ) := by
    unfold periodicEnergy localEnergy ratioEnergy
    simp only [zero_mul, add_zero, Finset.sum_add_distrib, sub_add_cancel_left, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, p,
      localShare_self_eq_inv_neighborhoodRatio, div_eq_mul_inv, ← Finset.mul_sum]
    ring
  rw [hgap, hgap]
  let d := ringLocalIncrementDistance y y'
  have h (j : Fin ℓ) : p y' j - p y j ≤ 2 * d j := by
    have h := localShare_sub_le (y'.val ((finRotate ℓ).symm j)) (y'.val j)
      (y.val ((finRotate ℓ).symm j)) (y.val j) 1
    simpa only [p, d, ringLocalIncrementDistance, abs_sub_comm] using h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ h j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ringLocalIncrementDistance] at hs
  have hm := mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hq)
  linarith only [hm]

/-- Recenter the finite-energy Gibbs law at the zero-energy periodic potential. -/
def smallEnergyRingLogPrefactor (m n : ℕ) (z : ℂ) (y : RingIncrements (n + 1)) : ℝ :=
  Real.log (ringJacobianPrefactor m n z y).toReal +
    ((m + 2 : ℕ) : ℝ) * (periodicEnergy 0 y.val - periodicEnergy (‖z‖ ^ 2) y.val)

theorem measurable_smallEnergyRingLogPrefactor (m n : ℕ) (z : ℂ) :
    Measurable (smallEnergyRingLogPrefactor m n z) := by
  have h (q : ℝ) : Measurable (fun y : RingIncrements (n + 1) ↦ periodicEnergy q y.val) :=
    (continuous_periodicEnergy _ _).measurable.comp measurable_subtype_coe
  exact (Real.measurable_log.comp (ENNReal.measurable_toReal.comp (measurable_ringJacobianPrefactor m n z))).add
    (((h 0).sub (h (‖z‖ ^ 2))).const_mul _)

theorem smallEnergyRingLogPrefactor_sub_le (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {N : ℕ} (hN : 0 < N) (hSmall : 3 * ((m + 2 : ℕ) : ℝ) * ‖z‖ ^ 2 ≤ N)
    (y y' : RingIncrements (n + 1)) :
    smallEnergyRingLogPrefactor m n z y - smallEnergyRingLogPrefactor m n z y' ≤
      (32 + 16 * (N : ℝ)) * ∑ i, |y.val i - y'.val i| := by
  let W : ℝ := (m + 2 : ℕ)
  let q := ‖z‖ ^ 2
  let D := ∑ i, |y.val i - y'.val i|
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hW : 0 ≤ W := by unfold W; positivity
  have h := mul_le_mul_of_nonneg_left (periodicEnergy_correction_sub_le q (sq_nonneg _) y y') hW
  have hslope := log_ringJacobianPrefactor_sub_le_of_smallEnergy m n hn z hz hN hSmall y y'
  have hN' : W * (12 * q) ≤ 4 * (N : ℝ) := by
    change 3 * W * q ≤ N at hSmall
    linarith only [hSmall]
  have he : W * ((periodicEnergy 0 y.val - periodicEnergy q y.val) -
      (periodicEnergy 0 y'.val - periodicEnergy q y'.val)) ≤ 4 * (N : ℝ) * D := by
    refine h.trans ?_
    change W * (12 * q * D) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hN' hD
  change _ ≤ (32 + 16 * (N : ℝ)) * D
  unfold smallEnergyRingLogPrefactor
  change _ ≤ (8 + 6 * (2 * (N : ℝ) + 4)) * D at hslope
  linarith only [hslope, he]

theorem ringProfileWeight_eq_smallEnergyGibbsWeight (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (y : RingIncrements (n + 1)) :
    ringProfileWeight m n z y = gibbsWeight 0 (m + 2 : ℕ) (smallEnergyRingLogPrefactor m n z) y := by
  obtain ⟨hp, hf⟩ := ringJacobianPrefactor_pos_ne_top m n hn z hz y
  have hpos := ENNReal.toReal_pos hp.ne' hf
  unfold ringProfileWeight gibbsWeight smallEnergyRingLogPrefactor
  rw [show -((m + 2 : ℕ) : ℝ) * periodicEnergy 0 y.val +
      (Real.log (ringJacobianPrefactor m n z y).toReal +
        ((m + 2 : ℕ) : ℝ) * (periodicEnergy 0 y.val - periodicEnergy (‖z‖ ^ 2) y.val)) =
      -((m + 2 : ℕ) : ℝ) * periodicEnergy (‖z‖ ^ 2) y.val +
        Real.log (ringJacobianPrefactor m n z y).toReal by ring,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_log hpos, ENNReal.ofReal_toReal hf]

end NHBandPoisson
