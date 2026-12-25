module

public import NHBandPoisson.PoissonDyadicSwitchCount

/-! The refined switch count has expectation (4/π) times
the segment length and is finite almost surely. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def segmentNearestSwitchCount (a b : ℂ) (p : State) : ℝ≥0∞ :=
  ⨆ n : ℕ, (dyadicNearestSwitchCount a b n p : ℝ≥0∞)

private theorem measurable_dyadicNearestSwitchCount_ennreal (a b : ℂ) (n : ℕ) :
    Measurable (fun p ↦ (dyadicNearestSwitchCount a b n p : ℝ≥0∞)) :=
  (Measurable.of_discrete : Measurable (fun k : ℕ ↦ (k : ℝ≥0∞))).comp
    (measurable_dyadicNearestSwitchCount a b n)

theorem measurable_segmentNearestSwitchCount (a b : ℂ) : Measurable (segmentNearestSwitchCount a b) :=
  Measurable.iSup (measurable_dyadicNearestSwitchCount_ennreal a b)

theorem tendsto_lintegral_dyadicNearestSwitchCount (a b : ℂ) :
    Tendsto (fun n ↦ ∫⁻ p, (dyadicNearestSwitchCount a b n p : ℝ≥0∞) ∂law) atTop
      (𝓝 (ENNReal.ofReal ((4/Real.pi)*dist a b))) := by
  rcases eq_or_ne a b with h | h
  · subst b
    simp only [lintegral_dyadicNearestSwitchCount, dist_self, zero_div,
      nearestAtomDistanceDisagreement, nearestAtomDistanceProbability_zero, sub_self,
      ENNReal.ofReal_zero, mul_zero, tendsto_const_nhds]
  · let ℓ := dist a b
    let r (n : ℕ) := ℓ/(2 : ℝ)^n
    have hℓ : 0 < ℓ := dist_pos.mpr h
    have hr (n : ℕ) : 0 < r n := div_pos hℓ (by positivity)
    have hr₀ : Tendsto r atTop (𝓝 0) := by
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      simpa only [r, inv_pow, div_eq_mul_inv, mul_zero] using hpow.const_mul ℓ
    have hrRight : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr₀, Eventually.of_forall hr⟩
    have h' := (tendsto_nearestAtomDistanceDisagreement_div_zero_pos.comp hrRight).mul_const ℓ
    have hOf := (ENNReal.continuous_ofReal.tendsto ((4/Real.pi)*ℓ)).comp h'
    change Tendsto (fun n ↦ ENNReal.ofReal ((nearestAtomDistanceDisagreement (r n) / r n)*ℓ)) atTop
      (𝓝 (ENNReal.ofReal ((4/Real.pi)*ℓ))) at hOf
    apply hOf.congr
    intro n
    have hEq : (nearestAtomDistanceDisagreement (r n)/r n)*ℓ =
        (2 : ℝ)^n*nearestAtomDistanceDisagreement (r n) := by
      dsimp only [r]
      rw [div_div_eq_mul_div, div_mul_cancel₀ _ hℓ.ne', mul_comm]
    rw [hEq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,
      lintegral_dyadicNearestSwitchCount]

theorem lintegral_segmentNearestSwitchCount (a b : ℂ) :
    (∫⁻ p, segmentNearestSwitchCount a b p ∂law) = ENNReal.ofReal ((4/Real.pi)*dist a b) := by
  let f (n : ℕ) (p : State) := (dyadicNearestSwitchCount a b n p : ℝ≥0∞)
  have hf : Monotone f := by
    intro i j hij p
    dsimp only [f]
    exact_mod_cast monotone_dyadicNearestSwitchCount a b p hij
  have hInt : Monotone (fun n ↦ ∫⁻ p, f n p ∂law) :=
    fun _ _ hij ↦ lintegral_mono (hf hij)
  change (∫⁻ p, ⨆ n, f n p ∂law) = _
  rw [lintegral_iSup (measurable_dyadicNearestSwitchCount_ennreal a b) hf]
  exact tendsto_nhds_unique (tendsto_atTop_iSup hInt) (tendsto_lintegral_dyadicNearestSwitchCount a b)

theorem ae_segmentNearestSwitchCount_lt_top (a b : ℂ) :
    ∀ᵐ p ∂law, segmentNearestSwitchCount a b p < ∞ :=
  ae_lt_top (measurable_segmentNearestSwitchCount a b)
    (lintegral_segmentNearestSwitchCount a b ▸ ENNReal.ofReal_ne_top)

end NHBandPoisson.PlanarPoissonSample
