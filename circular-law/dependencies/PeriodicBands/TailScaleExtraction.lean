module

public import PeriodicBands.MinimumMomentConverse

/-! # Equation (3.1): arbitrarily large slow-decay tail points

An eventual polynomial upper tail forces a positive fractional logarithmic
moment. Its contrapositive supplies the tail scales in the near-zero obstruction.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem no_nearZero_moment_iff_all_infinite (μ : Measure ℝ) :
    ¬ HasSomeNearZeroMoment μ ↔ ∀ α : ℝ, 0 < α → (∫⁻ x, nearZeroLoss x ^ α ∂μ) = ⊤ := by
  constructor
  · intro h α hα
    by_contra hfin
    exact h ⟨α, hα, lt_top_iff_ne_top.mpr hfin⟩
  · intro h ⟨α, hα, hfin⟩
    unfold HasFiniteNearZeroMoment at hfin
    rw [h α hα] at hfin
    exact (lt_irrefl _) hfin

theorem eventual_polynomial_nearZero_tail_gives_moment
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hTail : ∀ᶠ t : ℝ in atTop, (nearZeroTail μ t).toReal ≤ C * t ^ (-a)) :
    HasSomeNearZeroMoment μ := by
  have hlim : Tendsto (fun t : ℝ => C * t ^ (-a)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop ha).const_mul C
  have hAtomLe : μ.real {0} ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [hTail] with t ht
    have h : (μ {0}).toReal ≤ (nearZeroTail μ t).toReal :=
      ENNReal.toReal_mono (measure_ne_top μ _) (atom_zero_le_nearZeroTail μ t)
    exact h.trans ht
  have hNoAtom : μ {0} = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (le_antisymm hAtomLe measureReal_nonneg)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hTail
  let S : ℝ := max 1 T
  let C' : ℝ := max 1 C * S ^ a
  have hS : 1 ≤ S := le_max_left _ _
  have hSa : 1 ≤ S ^ a := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hS ha.le
  have hC' : 0 ≤ C' := mul_nonneg (le_trans zero_le_one (le_max_left _ _))
    (Real.rpow_nonneg (le_trans zero_le_one hS) a)
  have hC'S : S ^ a ≤ C' := by dsimp [C']; nlinarith [le_max_left (1 : ℝ) C]
  have hCC' : C ≤ C' := by
    have hmax : max 1 C ≤ C' := by dsimp [C']; nlinarith [le_max_left (1 : ℝ) C]
    exact (le_max_right _ _).trans hmax
  have hGlobal (t : ℝ) (ht : 1 ≤ t) : (nearZeroTail μ t).toReal ≤ C' * t ^ (-a) := by
    by_cases hTt : T ≤ t
    · exact (hT t hTt).trans (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (by linarith) _))
    · have htS : t ≤ S := (le_of_lt (lt_of_not_ge hTt)).trans (le_max_right _ _)
      have hta : t ^ a ≤ S ^ a := Real.rpow_le_rpow (by linarith) htS ha.le
      have htPow : 0 < t ^ a := Real.rpow_pos_of_pos (by linarith) a
      have hOne : 1 ≤ C' * t ^ (-a) := by
        rw [Real.rpow_neg (by linarith : 0 ≤ t), ← div_eq_mul_inv]
        exact (one_le_div htPow).mpr (hta.trans hC'S)
      exact (nearZeroTail_real_le_one μ t).trans hOne
  have hFinite : ∀ᵐ x ∂μ, nearZeroLoss x ≠ ⊤ := by
    apply ae_iff.mpr
    simpa [nearZeroLoss_eq_top_iff] using hNoAtom
  let f : ℝ → ℝ := fun x => (nearZeroLoss x).toReal
  have hf : Measurable f := nearZeroLoss_measurable.ennreal_toReal
  have hTailEq (t : ℝ) : μ {x | t ≤ f x} = nearZeroTail μ t := by
    apply measure_congr
    filter_upwards [hFinite] with x hx
    change (t ≤ (nearZeroLoss x).toReal) = (ENNReal.ofReal t ≤ nearZeroLoss x)
    exact propext (ENNReal.ofReal_le_iff_le_toReal hx).symm
  have hTail' (t : ℝ) (ht : 1 ≤ t) :
      μ {x | t ≤ f x} ≤ ENNReal.ofReal (C' * t ^ (-a)) := by
    rw [hTailEq]
    apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (mul_nonneg hC' (Real.rpow_nonneg (by linarith) _))]
    exact hGlobal t ht
  have hb : 0 < a / 2 := by positivity
  have hReal := fractional_moment_of_real_polynomial_tail μ f hf
    (fun _ => ENNReal.toReal_nonneg) hb (by linarith) hC' hTail'
  have hPowAE : (fun x => ENNReal.ofReal (f x ^ (a / 2))) =ᵐ[μ]
      (fun x => nearZeroLoss x ^ (a / 2)) := by
    filter_upwards [hFinite] with x hx
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hb.le, ENNReal.ofReal_toReal hx]
  refine ⟨a / 2, hb, ?_⟩
  unfold HasFiniteNearZeroMoment
  rw [← lintegral_congr_ae hPowAE]
  exact hReal

theorem arbitrarily_large_slow_nearZero_tail (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hNo : ¬ HasSomeNearZeroMoment μ) {a : ℝ} (ha : 0 < a) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ 1 ≤ t ∧ t ^ (-a) < (nearZeroTail μ t).toReal := by
  by_contra h
  have hTail : ∀ᶠ t : ℝ in atTop, (nearZeroTail μ t).toReal ≤ 1 * t ^ (-a) := by
    filter_upwards [eventually_ge_atTop (max T 1)] with t ht
    rw [one_mul]
    apply le_of_not_gt
    intro hq
    exact h ⟨t, (le_max_left _ _).trans ht, (le_max_right _ _).trans ht, hq⟩
  exact hNo (eventual_polynomial_nearZero_tail_gives_moment μ ha zero_le_one hTail)

theorem tail_points_for_crossing_count (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hNo : ¬ HasSomeNearZeroMoment μ) {K : ℕ} (hK : 0 < K) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ 1 ≤ t ∧ t ^ (-(1 / (2 * (K : ℝ)))) < (nearZeroTail μ t).toReal :=
  arbitrarily_large_slow_nearZero_tail μ hNo (by positivity) T

end PeriodicBands
