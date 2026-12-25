module

public import NHBandPoisson.OriginAmplitudeMatching
public import NHBandPoisson.InvariantJacobianRegularity
public import NHBandPoisson.PrefactorComparisonReduction

/-! A uniform global log-slope bound for the true Jacobian at zero energy. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ENNReal

namespace NHBandPoisson

variable {n W : ℕ}

private theorem re_determinantMoment_real_smul (d : Fin (n + 1) → ℝ)
    (B : Fin (n + 1) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (determinantMoment (fun i ↦ d i • B i)).re = (∏ i, d i) * (determinantMoment B).re := by
  simp only [← Complex.coe_smul, determinantMoment_scaleRows, ← Complex.ofReal_prod, Complex.re_ofReal_mul]

/-- The actual contribution from one row selection after restoring the log-mass coordinates. -/
noncomputable def alignedAmplitudePrefactorTerm (a : Fin W) (c : AlignedMinorChoice a n) (z : ℂ) (x : Fin n → ℝ) : ℝ :=
  amplitudeChoiceScale a c (pinnedProfileMass x) *
    (determinantMoment (fun i ↦ normalizedAlignedAmplitudeMoment 0 a z (pinnedProfileMass x) c.1.val
      (amplitudeChoiceBlock a c i))).re / (∏ j, pinnedProfileMass x j)

theorem alignedAmplitudePrefactorTerm_le (hn : 3 ≤ n + 1) (a : Fin W) (c : AlignedMinorChoice a n)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C) (x x' : Fin n → ℝ)
    (hrow : ∀ j,
      (Real.exp (C * ringLocalIncrementDistance (pinnedIncrementEquiv n x) (pinnedIncrementEquiv n x') j) •
          normalizedAlignedAmplitudeMoment 0 a z (pinnedProfileMass x') c.1.val j -
        normalizedAlignedAmplitudeMoment 0 a z (pinnedProfileMass x) c.1.val j).PosSemidef) :
    alignedAmplitudePrefactorTerm a c z x ≤
      Real.exp ((8 + 6 * C) * ∑ i, |(pinnedIncrementEquiv n x).val i - (pinnedIncrementEquiv n x').val i|) *
        alignedAmplitudePrefactorTerm a c z x' := by
  let b := amplitudeChoiceBlock a c
  let y := pinnedIncrementEquiv n x
  let y' := pinnedIncrementEquiv n x'
  let D := ∑ i, |y.val i - y'.val i|
  let d := ringLocalIncrementDistance y y'
  let S (u : Fin n → ℝ) (k : Fin (n + 1)) :=
    alignedAmplitudeScale a (pinnedProfileMass u) k / pinnedProfileMass u k
  let B (u : Fin n → ℝ) (i : Fin (n + 1)) :=
    normalizedAlignedAmplitudeMoment 0 a z (pinnedProfileMass u) c.1.val (b i)
  let M (u : Fin n → ℝ) := (determinantMoment (B u)).re
  have hS (u : Fin n → ℝ) (k : Fin (n + 1)) : 0 ≤ S u k :=
    div_nonneg (alignedAmplitudeScale_pos a _ (pinnedProfileMass_pos u) k).le (pinnedProfileMass_pos u k).le
  have hB (u : Fin n → ℝ) (i : Fin (n + 1)) : (B u i).PosSemidef :=
    normalizedAlignedAmplitudeMoment_posSemidef 0 a z hz _ (pinnedProfileMass_pos u) c.1.property (b i)
  have hM (u : Fin n → ℝ) : 0 ≤ M u := determinantMoment_nonneg _ (hB u)
  have hterm (u : Fin n → ℝ) :
      alignedAmplitudePrefactorTerm a c z u = Real.exp (amplitudeMassLog u b) * (∏ i, S u (b i)) * M u := by
    have hsc (i : Fin (n + 1)) :
        alignedAmplitudeScale a (pinnedProfileMass u) (b i) =
          pinnedProfileMass u (b i) * S u (b i) := by
      dsimp only [S]
      rw [← mul_div_assoc, mul_comm (pinnedProfileMass u (b i)),
        mul_div_cancel_right₀ _ (pinnedProfileMass_pos u (b i)).ne']
    change (∏ i, alignedAmplitudeScale a (pinnedProfileMass u) (b i)) * M u /
      (∏ j, pinnedProfileMass u j) = _
    simp only [hsc, Finset.prod_mul_distrib, exp_amplitudeMassLog]
    change (∏ i, pinnedProfileMass u (b i)) * (∏ i, S u (b i)) * M u /
      (∏ j, pinnedProfileMass u j) = _
    ring
  rw [hterm, hterm]
  by_cases h : 0 < M x
  · obtain ⟨r, e, σ, hσ⟩ := exists_deletedBondMatching_of_amplitudeMoment_pos hn a _
      (pinnedProfileMass_pos x) c.1.property z hz b h
    have hsum : (∑ i, d (b i)) ≤ 6 * D := by
      have h := sum_weight_le_of_deletedBondMatching b r e σ hσ d (ringLocalIncrementDistance_nonneg y y')
      change _ ≤ 3 * ∑ j, ringLocalIncrementDistance y y' j at h
      rw [sum_ringLocalIncrementDistance] at h
      change _ ≤ 3 * (2 * D) at h
      linarith only [h]
    have hmass : Real.exp (amplitudeMassLog x b) ≤
        Real.exp (2 * D) * Real.exp (amplitudeMassLog x' b) := by
      rw [← Real.exp_add]
      have hm := amplitudeMassLog_sub_le_of_deletedBondMatching x x' b r e σ hσ
      change _ ≤ 2 * D at hm
      exact Real.exp_le_exp.mpr (by linarith only [hm])
    have hscale : (∏ i, S x (b i)) ≤ Real.exp (6 * D) * ∏ i, S x' (b i) := by
      calc
        _ ≤ ∏ i, Real.exp (d (b i)) * S x' (b i) :=
          Finset.prod_le_prod₀ (fun i _ ↦ hS x (b i))
            (fun i _ ↦ alignedAmplitudeScale_div_mass_pinned_le hn a x x' (b i))
        _ = Real.exp (∑ i, d (b i)) * ∏ i, S x' (b i) := by
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum)
          (Finset.prod_nonneg fun i _ ↦ hS x' (b i))
    have hmoment : M x ≤ Real.exp (C * (6 * D)) * M x' := by
      calc
        _ ≤ (determinantMoment (fun i ↦ Real.exp (C * d (b i)) • B x' i)).re :=
          determinantMoment_mono (hB x) (fun i ↦ hrow (b i))
        _ = Real.exp (C * ∑ i, d (b i)) * M x' := by
          rw [re_determinantMoment_real_smul, ← Real.exp_sum, ← Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum hC)) (hM x')
    calc
      _ ≤ (Real.exp (2 * D) * Real.exp (amplitudeMassLog x' b)) *
          (Real.exp (6 * D) * ∏ i, S x' (b i)) * (Real.exp (C * (6 * D)) * M x') := by
        exact mul_le_mul
          (mul_le_mul hmass hscale (Finset.prod_nonneg fun i _ ↦ hS x (b i))
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
          hmoment (hM x)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦ hS x' (b i))))
      _ = _ := by
        change _ = Real.exp ((8 + 6 * C) * D) * _
        rw [show (8 + 6 * C) * D = 2 * D + 6 * D + C * (6 * D) by ring, Real.exp_add, Real.exp_add]
        ring
  · rw [le_antisymm (le_of_not_gt h) (hM x), mul_zero]
    exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun i _ ↦ hS x' (b i))) (hM x'))

private theorem profileJacobian_real_eq_sum (m n : ℕ) (hn : 3 ≤ n + 1) (z : ℂ)
    (hz : ‖z‖ ≤ 1) (x : Fin n → ℝ) :
    (profileJacobian m n (z, x)).toReal =
      ∑ c : AlignedMinorChoice (0 : Fin (m + 2)) n,
        alignedChoiceWeight (0 : Fin (m + 2)) c z * alignedAmplitudePrefactorTerm 0 c z x := by
  let a : Fin (m + 2) := 0
  rw [profileJacobian_eq_alignedMinorExpansion, ENNReal.toReal_ofReal
    (div_nonneg (re_alignedMinorExpansion_pos hn a z hz x).le
      (Finset.prod_nonneg fun i _ ↦ (pinnedProfileMass_pos x i).le))]
  rw [re_alignedMinorExpansion_eq_sum_choices _ _ _ _ (pinnedProfileMass_pos x) rfl, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [alignedAmplitudePrefactorTerm]
  ring

theorem ringJacobianPrefactor_pos_ne_top (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (y : RingIncrements (n + 1)) :
    0 < ringJacobianPrefactor m n z y ∧ ringJacobianPrefactor m n z y ≠ ⊤ := by
  let x := (pinnedIncrementEquiv n).symm y
  change 0 < profileJacobian m n (z, x) ∧ profileJacobian m n (z, x) ≠ ⊤
  rw [profileJacobian_eq_alignedMinorExpansion]
  exact ⟨ENNReal.ofReal_pos.mpr (div_pos (re_alignedMinorExpansion_pos hn _ z hz x)
    (Finset.prod_pos fun i _ ↦ pinnedProfileMass_pos x i)), ENNReal.ofReal_ne_top⟩

/-- A relative Loewner bound on every neighborhood moment controls the exact
Jacobian after summation over feasible row choices. -/
theorem log_ringJacobianPrefactor_sub_le_of_row_slope (m n : ℕ) (hn : 3 ≤ n + 1)
    (z : ℂ) (hz : ‖z‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C) (y y' : RingIncrements (n + 1))
    (hrow : let a : Fin (m + 2) := 0
      let x := (pinnedIncrementEquiv n).symm y
      let x' := (pinnedIncrementEquiv n).symm y'
      ∀ s ∈ transverseDiagonalSubsets a, ∀ j,
        (Real.exp (C * ringLocalIncrementDistance y y' j) •
            normalizedAlignedAmplitudeMoment 0 a z (pinnedProfileMass x') s j -
          normalizedAlignedAmplitudeMoment 0 a z (pinnedProfileMass x) s j).PosSemidef) :
    Real.log (ringJacobianPrefactor m n z y).toReal - Real.log (ringJacobianPrefactor m n z y').toReal ≤
      (8 + 6 * C) * ∑ i, |y.val i - y'.val i| := by
  let x := (pinnedIncrementEquiv n).symm y
  let x' := (pinnedIncrementEquiv n).symm y'
  let E := (8 + 6 * C) * ∑ i, |y.val i - y'.val i|
  let F := ringJacobianPrefactor m n z
  have hle : (F y).toReal ≤ Real.exp E * (F y').toReal := by
    change (profileJacobian m n (z, x)).toReal ≤ Real.exp E * (profileJacobian m n (z, x')).toReal
    rw [profileJacobian_real_eq_sum m n hn z hz, profileJacobian_real_eq_sum m n hn z hz, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have hc := alignedAmplitudePrefactorTerm_le hn (0 : Fin (m + 2)) c z hz hC x x' (fun j ↦ by
      simpa only [x, x', ContinuousLinearEquiv.apply_symm_apply] using hrow c.1.val c.1.property j)
    simp only [x, x', ContinuousLinearEquiv.apply_symm_apply] at hc
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (alignedChoiceWeight_nonneg _ _ _)
  have hpos (w : RingIncrements (n + 1)) : 0 < (F w).toReal :=
    ENNReal.toReal_pos (ne_of_gt (ringJacobianPrefactor_pos_ne_top m n hn z hz w).1)
      (ringJacobianPrefactor_pos_ne_top m n hn z hz w).2
  have hlog := Real.log_le_log (hpos y) hle
  rw [Real.log_mul (Real.exp_ne_zero _) (hpos y').ne', Real.log_exp] at hlog
  change Real.log (F y).toReal - Real.log (F y').toReal ≤ E
  linarith only [hlog]

/-- The origin Jacobian has global log slopes bounded by 32 in the total
absolute increment distance, for every width and ring size. -/
theorem log_ringJacobianPrefactor_zero_sub_le (m n : ℕ) (hn : 3 ≤ n + 1)
    (y y' : RingIncrements (n + 1)) :
    Real.log (ringJacobianPrefactor m n 0 y).toReal - Real.log (ringJacobianPrefactor m n 0 y').toReal ≤
      32 * ∑ i, |y.val i - y'.val i| := by
  have h := log_ringJacobianPrefactor_sub_le_of_row_slope m n hn 0 (by simp) (C := 4) (by norm_num)
    y y' (fun s hs j ↦ by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        normalizedAlignedAmplitudeMoment_zero_scaled_sub_posSemidef hn (0 : Fin (m + 2))
          ((pinnedIncrementEquiv n).symm y) ((pinnedIncrementEquiv n).symm y') hs 0 j)
  norm_num at h
  linarith only [h]

end NHBandPoisson
