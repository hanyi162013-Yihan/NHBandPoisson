module

public import NHBandPoisson.PositiveRingReference

/-! Theorem 1.1 for the Gaussian block-band ensemble. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

theorem continuous_log_positiveRingReference {W n : ℕ} (a : Fin W) (z : ℂ) :
    Continuous (fun y : RingIncrements (n + 1) ↦ Real.log (positiveRingReference a z y)) := by
  let H (y : RingIncrements (n + 1)) := Real.log (positiveRingReference a z y)
  let K : ℝ≥0 := 15 * (n + 1 : ℕ)
  have hLip : LipschitzWith K H := by
    apply LipschitzWith.of_dist_le_mul
    intro y y'
    have h₁ := log_positiveRingReference_sub_le a z y y'
    have h₂ := log_positiveRingReference_sub_le a z y' y
    simp_rw [abs_sub_comm (y'.val _) (y.val _)] at h₂
    have habs : |H y - H y'| ≤ 15 * ∑ i, |y.val i - y'.val i| :=
      abs_le.mpr ⟨by linarith only [h₂, show H y - H y' = _ from rfl], h₁⟩
    have hs : (∑ i, |y.val i - y'.val i|) ≤ (n + 1 : ℝ) * dist y y' := by
      calc
        _ ≤ ∑ _i : Fin (n + 1), dist y y' := by
          apply Finset.sum_le_sum
          intro i _
          rw [dist_eq_norm]
          exact norm_le_pi_norm (y.val - y'.val) i
        _ = _ := by simp [nsmul_eq_mul]
    rw [Real.dist_eq]
    calc
      _ ≤ 15 * ∑ i, |y.val i - y'.val i| := habs
      _ ≤ (15 * (n + 1 : ℝ)) * dist y y' := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by simp [K]
  exact hLip.continuous

private theorem comparison_cost_le_power (W ℓ : ℕ) (hW : 4 ≤ W) (hℓ : 1 ≤ ℓ)
    (hlarge : 4 / ringShareFloor 1 ^ 2 ≤ W) :
    ((ℓ : ℝ) ^ 2 ≤ ((W * ℓ : ℕ) : ℝ) ^ (10 : ℕ)) ∧
      ((ℓ : ℝ) * ((1 + 3 * (W : ℝ)) / ringShareFloor 1 ^ 2) ^ 4 * (4 * (W : ℝ)) ≤
        ((W * ℓ : ℕ) : ℝ) ^ (10 : ℕ)) := by
  have HW : (4 : ℝ) ≤ W := by exact_mod_cast hW
  have HL : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hW₁ : (1 : ℝ) ≤ W := by linarith only [HW]
  have hc : 0 < ringShareFloor 1 ^ 2 := sq_pos_of_pos (ringShareFloor_pos 1)
  have hA : (1 + 3 * (W : ℝ)) / ringShareFloor 1 ^ 2 ≤ (W : ℝ) ^ 2 := by
    calc
      _ ≤ (4 * (W : ℝ)) / ringShareFloor 1 ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [hW₁]) hc.le
      _ = (4 / ringShareFloor 1 ^ 2) * (W : ℝ) := by ring
      _ ≤ _ := by
        rw [show (W : ℝ) ^ 2 = (W : ℝ) * (W : ℝ) from pow_two _]
        exact mul_le_mul_of_nonneg_right hlarge (by positivity)
  have hN : (1 : ℝ) ≤ (W : ℝ) * (ℓ : ℝ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hW₁) (sub_nonneg.mpr HL), hW₁, HL]
  constructor
  · rw [Nat.cast_mul]
    calc
      _ ≤ ((W : ℝ) * (ℓ : ℝ)) ^ (2 : ℕ) := pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) hW₁) 2
      _ ≤ _ := pow_le_pow_right₀ hN (by decide)
  · rw [Nat.cast_mul]
    calc
      _ ≤ (ℓ : ℝ) * ((W : ℝ) ^ 2) ^ 4 * ((W : ℝ) ^ 2) := by
        gcongr
        exact (mul_le_mul_of_nonneg_right HW (show (0 : ℝ) ≤ W by positivity)).trans_eq (pow_two _).symm
      _ = (W : ℝ) ^ (10 : ℕ) * (ℓ : ℝ) := by ring
      _ ≤ _ := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [pow_one] using (pow_le_pow_right₀ HL (by decide : (1 : ℕ) ≤ 10))

/-- The Gaussian block model satisfies Appendix C's polynomial comparison
with the explicit uniformly controlled reference. -/
theorem polynomialRingPrefactorComparison_allLengths :
    ∀ δ : ℝ, 0<δ → δ<1 →
    ∃ (η L P : ℝ) (W₀ : ℕ), 0<η ∧ 0≤L ∧ 0≤P ∧
      ∀ (n k : ℕ), W₀≤n+2 → 4≤k+1 →
        ∀ z∈bulk δ, ∃ H : RingIncrements (k+1) → ℝ, Measurable H ∧
          (∀ y y', H y-H y'≤L*∑ i, |y.val i-y'.val i|) ∧
          (∀ y, ringJacobianPrefactor n k z y≤
            ENNReal.ofReal ((((n+2)*(k+1):ℕ):ℝ)^P)*ENNReal.ofReal (Real.exp (H y))) ∧
          (∀ y∈incrementCube (k+1) η, ENNReal.ofReal (Real.exp (H y))≤
            ENNReal.ofReal ((((n+2)*(k+1):ℕ):ℝ)^P)*ringJacobianPrefactor n k z y) := by
  intro δ hδ _
  let W₀ := max 4 ⌈4 / ringShareFloor 1 ^ 2⌉₊
  refine ⟨1, 15, 10, W₀, by positivity, by positivity, by positivity, ?_⟩
  intro m n hw hℓ z hz
  let a : Fin (m + 2) := 0
  let G (y : RingIncrements (n + 1)) := positiveRingReference a z y
  let H (y : RingIncrements (n + 1)) := Real.log (G y)
  have hbig : 4 / ringShareFloor 1 ^ 2 ≤ (m + 2 : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hw)
  have hcost := comparison_cost_le_power (m + 2) (n + 1) ((le_max_left _ _).trans hw)
    (by omega) hbig
  have hn : 3 ≤ n + 1 := by omega
  have hzq : ‖z‖ ^ 2 ≤ 1 - δ := hz
  have hz' : ‖z‖ ≤ 1 := by nlinarith only [hzq, hδ, norm_nonneg z]
  have hexp (y : RingIncrements (n + 1)) : Real.exp (H y) = G y :=
    Real.exp_log (positiveRingReference_pos a z y)
  have hG (y : RingIncrements (n + 1)) :
      alignedPrefactorReference a z (pinnedProfileMass ((pinnedIncrementEquiv n).symm y)) = G y := by
    rw [alignedPrefactorReference_eq_positiveRingReference hn,
      ContinuousLinearEquiv.apply_symm_apply]
  have hpow : (((m + 2) * (n + 1) : ℕ) : ℝ) ^ (10 : ℝ) =
      (((m + 2) * (n + 1) : ℕ) : ℝ) ^ (10 : ℕ) := by
    exact Real.rpow_natCast _ _
  refine ⟨H, (continuous_log_positiveRingReference a z).measurable,
    log_positiveRingReference_sub_le a z, ?_, ?_⟩
  · intro y
    rw [hexp, hpow, ← hG]
    exact (profileJacobian_le_alignedPrefactorReference m n hn z hz' _).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_add, Nat.cast_one] using hcost.1)) zero_le)
  · intro y hy
    rw [hexp, hpow, ← hG]
    have hcube (i : Fin (n + 1)) :
        |(pinnedIncrementEquiv n ((pinnedIncrementEquiv n).symm y)).val i| ≤ (1 : ℝ) := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hy i
    exact (alignedPrefactorReference_le_profileJacobian m n hn z hz' _ hcube).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_add, Nat.cast_one] using hcost.2)) zero_le)

theorem polynomialRingPrefactorComparison : PolynomialRingPrefactorComparison := by
  intro δ hδ hδ'
  obtain ⟨η,L,P,W₀,hη,hL,hP,h⟩ := polynomialRingPrefactorComparison_allLengths δ hδ hδ'
  exact ⟨η,L,P,W₀,hη,hL,hP,fun n k hn hk _ z hz ↦ h n k hn hk z hz⟩

/-- **Theorem 1.1.** Bulk sup-norm delocalization and simultaneous
block-mass equidistribution for left and right eigenvectors. -/
theorem theorem1_1 : Theorem1_1 :=
  theorem1_1_of_polynomialRingPrefactorComparison polynomialRingPrefactorComparison

end NHBandPoisson
