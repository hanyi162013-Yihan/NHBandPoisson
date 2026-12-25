module

public import NHBandPoisson.AlignedMassNumerator
public import NHBandPoisson.PositiveRingReference
public import NHBandPoisson.DirectionalGaussianEnvelope

/-! The actual log-profile density has the directional curvature bound of Lemma 2.2. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {W n : ℕ}

/-- The actual density with the factor depending only on the spectral point removed. -/
noncomputable def alignedProfileDensity (a : Fin W) (z : ℂ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(W : ℝ) * periodicEnergy (‖z‖ ^ 2) (pinnedIncrementEquiv n x).val) *
    (alignedMinorExpansion 0 a z (pinnedProfileMass x)).re / ∏ j, pinnedProfileMass x j

/-- The negative logarithm of the profile density. -/
noncomputable def alignedProfilePotential (a : Fin W) (z : ℂ) (x : Fin n → ℝ) : ℝ :=
  -Real.log (alignedProfileDensity a z x)

theorem re_alignedMinorExpansion_pos (hn : 3 ≤ n + 1) (a : Fin W)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (x : Fin n → ℝ) :
    0 < (alignedMinorExpansion 0 a z (pinnedProfileMass x)).re := by
  let μ := pinnedProfileMass x
  let y := pinnedIncrementEquiv n x
  let η := ∑ i, |y.val i|
  have hη (i : Fin (n + 1)) : |y.val i| ≤ η :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (y.val j)) (Finset.mem_univ i)
  have hR : 0 < alignedPrefactorReference a z μ := by
    rw [alignedPrefactorReference_eq_positiveRingReference hn]
    exact positiveRingReference_pos a z y
  have hM : 0 < ∏ j, μ j := Finset.prod_pos fun j _ ↦ pinnedProfileMass_pos x j
  have hS : 0 < alignedPrefactorReferenceSum a z μ := by
    have H := mul_pos hR hM
    simpa only [alignedPrefactorReference, div_mul_cancel₀ _ hM.ne'] using H
  have hmul := hS.trans_le (alignedPrefactorReferenceSum_le_minorExpansion hn a z hz x hη)
  exact pos_of_mul_pos_right hmul (by positivity)

theorem alignedProfileDensity_pos (hn : 3 ≤ n + 1) (a : Fin W)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (x : Fin n → ℝ) :
    0 < alignedProfileDensity a z x :=
  div_pos (mul_pos (Real.exp_pos _) (re_alignedMinorExpansion_pos hn a z hz x))
    (Finset.prod_pos fun j _ ↦ pinnedProfileMass_pos x j)

theorem alignedMinorMassNumerator_pos (hn : 3 ≤ n + 1) (a : Fin W)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (x : Fin n → ℝ) :
    0 < alignedMinorMassNumerator a z x :=
  mul_pos (Finset.prod_pos fun j _ ↦ pow_pos (alignedRowMass_pos a _ (pinnedProfileMass_pos x) (j, a)) _)
    (re_alignedMinorExpansion_pos hn a z hz x)

theorem logProfileWeightWidth_eq_density (m n : ℕ) (z : ℂ) (x : Fin n → ℝ) :
    logProfileWeightWidth m n (z, x) =
      profileSpectralWeightWidth m n z *
        ENNReal.ofReal (alignedProfileDensity (0 : Fin (m + 1)) z x) := by
  unfold logProfileWeightWidth profileGibbsEnergyWidth profileJacobianWidth alignedProfileDensity
  rw [expectedInvariantJacobian_eq_alignedMinorExpansion (0 : Fin (n + 1)) (0 : Fin (m + 1))
    _ _ (pinnedProfileMass_pos x) rfl, mul_assoc,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_div_assoc]
  rfl

set_option maxHeartbeats 500000 in
theorem measurable_alignedProfileDensity (hn : 3 ≤ n + 1) (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Measurable (alignedProfileDensity a z (n := n)) := by
  have hG : Measurable (fun x : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (-(W : ℝ) * periodicEnergy (‖z‖ ^ 2) (pinnedIncrementEquiv n x).val))) := by
    have h := (continuous_periodicEnergy (‖z‖ ^ 2) (n + 1)).comp
      (continuous_subtype_val.comp (pinnedIncrementEquiv n).continuous)
    exact ENNReal.measurable_ofReal.comp ((h.const_mul _).rexp.measurable)
  have hJ : Measurable (fun x : Fin n → ℝ ↦ expectedInvariantJacobian z (alignedVector a (pinnedProfileMass x))) := by
    let g (x : Fin n → ℝ) : ℂ × BandVector W (n + 1) := (z, alignedVector a (pinnedProfileMass x))
    have hg : Measurable g :=
      measurable_const.prodMk ((continuous_alignedVector a).comp continuous_pinnedProfileMass).measurable
    change Measurable ((fun p : ℂ × BandVector W (n + 1) ↦ expectedInvariantJacobian p.1 p.2) ∘ g)
    exact (measurable_expectedInvariantJacobian (W := W) (k := n)).comp hg
  have H : (fun x : Fin n → ℝ ↦ ENNReal.ofReal (alignedProfileDensity a z x)) =
      fun x ↦ ENNReal.ofReal (Real.exp (-(W : ℝ) * periodicEnergy (‖z‖ ^ 2) (pinnedIncrementEquiv n x).val)) *
        expectedInvariantJacobian z (alignedVector a (pinnedProfileMass x)) := by
    funext x
    rw [expectedInvariantJacobian_eq_alignedMinorExpansion (0 : Fin (n + 1)) a z
      _ (pinnedProfileMass_pos x) rfl, ← ENNReal.ofReal_mul (Real.exp_pos _).le, alignedProfileDensity, mul_div_assoc]
  have h : Measurable (fun x : Fin n → ℝ ↦ ENNReal.ofReal (alignedProfileDensity a z x)) := by
    rw [H]
    exact hG.mul hJ
  have h' := ENNReal.measurable_toReal.comp h
  have he : (fun x : Fin n → ℝ ↦ (ENNReal.ofReal (alignedProfileDensity a z x)).toReal) =
      alignedProfileDensity a z := by
    funext x
    exact ENNReal.toReal_ofReal (alignedProfileDensity_pos hn a z hz x).le
  rw [← he]
  exact h'

theorem alignedProfilePotential_eq (hn : 3 ≤ n + 1) (a : Fin W) (z : ℂ) (hz : ‖z‖ ≤ 1)
    (x : Fin n → ℝ) :
    alignedProfilePotential a z x =
      (W : ℝ) * periodicEnergy (‖z‖ ^ 2) (pinnedIncrementEquiv n x).val +
      ∑ j, pinnedRealProfile x j +
      (5 * (W : ℝ)) * ∑ j, Real.log (alignedRowMass a (pinnedProfileMass x) (j, a)) -
      Real.log (alignedMinorMassNumerator a z x) := by
  let μ := pinnedProfileMass x
  let S (j : Fin (n + 1)) := alignedRowMass a μ (j, a)
  let A := (alignedMinorExpansion 0 a z μ).re
  let V := periodicEnergy (‖z‖ ^ 2) (pinnedIncrementEquiv n x).val
  have hA : 0 < A := re_alignedMinorExpansion_pos hn a z hz x
  have hμ : ∀ j, 0 < μ j := pinnedProfileMass_pos x
  have hS (j : Fin (n + 1)) : 0 < S j := alignedRowMass_pos a μ hμ (j, a)
  have hProdS : 0 < ∏ j, S j ^ (5 * W) := Finset.prod_pos fun j _ ↦ pow_pos (hS j) _
  have hProdμ : 0 < ∏ j, μ j := Finset.prod_pos fun j _ ↦ hμ j
  change -Real.log (Real.exp (-(W : ℝ) * V) * A / (∏ j, μ j)) =
    (W : ℝ) * V + ∑ j, pinnedRealProfile x j + (5 * (W : ℝ)) * ∑ j, Real.log (S j) -
      Real.log ((∏ j, S j ^ (5 * W)) * A)
  rw [Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hA.ne') hProdμ.ne',
    Real.log_mul (Real.exp_pos _).ne' hA.ne', Real.log_exp,
    Real.log_mul hProdS.ne' hA.ne', Real.log_prod (fun j _ ↦ (hμ j).ne'),
    Real.log_prod (fun j _ ↦ pow_ne_zero _ (hS j).ne')]
  have hlog (j : Fin (n + 1)) : Real.log (μ j) = pinnedRealProfile x j :=
    by rw [show μ j = _ from pinnedProfileMass_eq_exp x j, Real.log_exp]
  simp only [hlog, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  ring

theorem sum_log_alignedRowMass_eq (hn : 3 ≤ n + 1) (a : Fin W) (x : Fin n → ℝ) :
    (∑ j, Real.log (alignedRowMass a (pinnedProfileMass x) (j, a))) =
      (∑ j, pinnedRealProfile x j) + periodicEnergy 0 (pinnedIncrementEquiv n x).val +
        (n + 1 : ℝ) * Real.log 3 := by
  let μ := pinnedProfileMass x
  let y := (pinnedIncrementEquiv n x).val
  let D (j : Fin (n + 1)) := neighborhoodRatio (y ((finRotate (n + 1)).symm j)) (y j)
  have hS (j : Fin (n + 1)) : alignedRowMass a μ (j, a) = μ j * D j := by
    rw [alignedRowMass_eq_supportedMass a μ (fun k ↦ (pinnedProfileMass_pos x k).le),
      sum_if_adjacent_eq_neighbors hn]
    simp_rw [show ∀ i, μ (cycleNeighbor j i) =
      μ j * shareNumerator (y ((finRotate (n + 1)).symm j)) (y j) i from
        pinnedProfileMass_eq_neighbor_numerator x j]
    rw [← Finset.mul_sum, Fin.sum_univ_three]
    congr 1
    simp [shareNumerator, D, neighborhoodRatio, add_comm, add_left_comm]
  have h (j : Fin (n + 1)) :
      Real.log (alignedRowMass a μ (j, a)) =
        pinnedRealProfile x j + localEnergy 0 (y ((finRotate (n + 1)).symm j)) (y j) + Real.log 3 := by
    rw [hS, Real.log_mul (pinnedProfileMass_pos x j).ne' (neighborhoodRatio_pos _ _).ne',
      pinnedProfileMass_eq_exp, Real.log_exp]
    unfold localEnergy ratioEnergy
    rw [Real.log_div (neighborhoodRatio_pos _ _).ne' (by norm_num)]
    change _ = pinnedRealProfile x j + (Real.log (D j) - Real.log 3 + 0 * _) + _
    ring
  change (∑ j, Real.log (alignedRowMass a μ (j, a))) =
    (∑ j, pinnedRealProfile x j) + periodicEnergy 0 y + (n + 1 : ℝ) * Real.log 3
  simp only [h, Finset.sum_add_distrib, periodicEnergy, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem periodicEnergy_symmetric_upper {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {ℓ : ℕ} (y h : Fin ℓ → ℝ) :
    periodicEnergy q (y + h) + periodicEnergy q (y - h) ≤
      2 * periodicEnergy q y + 14 * ∑ e, h e ^ 2 := by
  have h₁ := periodicEnergy_taylor_upper hq hq' y h
  have h₂ := periodicEnergy_taylor_upper hq hq' y (-h)
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_sq] at h₂
  change periodicEnergy q (y + h) ≤ _ at h₁
  change periodicEnergy q (y - h) ≤ _ at h₂
  linarith only [h₁, h₂]

/-- Symmetric directional curvature of the actual density, with the cost
expressed as a sum of squared bond increments. -/
theorem alignedProfilePotential_symmetric_upper (hn : 3 ≤ n + 1) (a : Fin W)
    (z : ℂ) (hz : ‖z‖ ≤ 1) (x h : Fin n → ℝ) :
    alignedProfilePotential a z (x + h) + alignedProfilePotential a z (x - h) ≤
      2 * alignedProfilePotential a z x +
        (84 * (W : ℝ)) * ∑ e, (pinnedIncrementEquiv n h).val e ^ 2 := by
  let y := (pinnedIncrementEquiv n x).val
  let d := (pinnedIncrementEquiv n h).val
  have hAdd : (pinnedIncrementEquiv n (x + h)).val = y + d :=
    congrArg Subtype.val (map_add (pinnedIncrementEquiv n) x h)
  have hSub : (pinnedIncrementEquiv n (x - h)).val = y - d :=
    congrArg Subtype.val (map_sub (pinnedIncrementEquiv n) x h)
  have hlin (f g : Fin n → ℝ) (j : Fin (n + 1)) :
      pinnedRealProfile (f + g) j = pinnedRealProfile f j + pinnedRealProfile g j := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [pinnedRealProfile]
    · rfl
  have hlin' (j : Fin (n + 1)) :
      pinnedRealProfile (x - h) j = pinnedRealProfile x j - pinnedRealProfile h j := by
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [pinnedRealProfile]
    · rfl
  have hq : ‖z‖ ^ 2 ≤ 1 := by nlinarith only [hz, norm_nonneg z]
  have hV := periodicEnergy_symmetric_upper (sq_nonneg ‖z‖) hq y d
  have h0 := periodicEnergy_symmetric_upper (le_refl (0 : ℝ)) zero_le_one y d
  have hP := (alignedMinorMassNumerator_logConvex a z hz).log_midpoint_le (alignedMinorMassNumerator_pos hn a z hz) x h
  simp only [alignedProfilePotential_eq hn a z hz, sum_log_alignedRowMass_eq hn, hAdd, hSub,
    hlin, hlin', Finset.sum_add_distrib, Finset.sum_sub_distrib]
  nlinarith only [mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (W : ℝ)),
    mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 5 * (W : ℝ)), hP]

end NHBandPoisson
