module

public import NHBandPoisson.PoissonColumnArcInterval

/-! The two complementary arc estimates close by absorption.
When the exponential is large the probability bound follows from
normalization. No independence of the exceptional sets is needed. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


/-- The estimate with the decay factor left in front of the source
window, even after absorbing the two cross terms. -/
theorem poisson_arc_absorb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {x a b : Ω → ℝ} {ε B : ℝ}
    (hε : 0 < ε) (hB : 1 ≤ B) (hx : ∀ t, 0 ≤ x t)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (h₁ : μ {t | ε * (x t+b t) < a t} ≤ ENNReal.ofReal (8*B*ε^3))
    (h₂ : μ {t | ε * (x t+a t) < b t} ≤ ENNReal.ofReal (8*B*ε^3)) :
    μ {t | 3*ε*x t < a t+b t} ≤ ENNReal.ofReal (27*B*ε^3) := by
  have hB' := zero_le_one.trans hB
  by_cases hs : ε ≤ 1/3
  · have hsub : {t | 3*ε*x t < a t+b t} ⊆
        {t | ε * (x t+b t) < a t} ∪ {t | ε * (x t+a t) < b t} := by
      intro t ht
      by_contra hu
      have h₁' : a t ≤ ε*(x t+b t) := le_of_not_gt fun he ↦ hu (.inl he)
      have h₂' : b t ≤ ε*(x t+a t) := le_of_not_gt fun he ↦ hu (.inr he)
      have h := revisedCore_absorb (hx t) (ha t) (hb t) hs h₁' h₂'
      change 3*ε*x t < a t+b t at ht
      linarith [mul_le_mul_of_nonneg_left h hε.le]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans
      ((add_le_add h₁ h₂).trans ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [show 0 ≤ B*ε^3 by positivity])
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
    calc
      (1:ℝ) = 27 * 1 * (1/3:ℝ)^3 := by norm_num
      _ ≤ _ := by gcongr; exact le_of_not_ge hs

/-- Separate the source-window tail to control the absolute mass of
both remote windows. Here η³ is the relative propagation factor. -/
theorem poisson_arc_absolute {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {x a b : Ω → ℝ} {η B C : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hrel : μ {t | 3*η^3*x t < a t+b t} ≤ ENNReal.ofReal (27*B*(η^3)^3))
    (hsrc : μ {t | (η^2)⁻¹ ≤ x t} ≤ ENNReal.ofReal (C / ((η^2)⁻¹)^(3/2:ℝ))) :
    μ {t | 3*η < a t+b t} ≤ ENNReal.ofReal ((27*B+C)*η^3) := by
  have hsub : {t | 3*η < a t+b t} ⊆
      {t | 3*η^3*x t < a t+b t} ∪ {t | (η^2)⁻¹ ≤ x t} := by
    intro t ht
    by_cases hx : (η^2)⁻¹ ≤ x t
    · exact .inr hx
    left
    change 3*η < a t+b t at ht
    change 3*η^3*x t < a t+b t
    refine lt_of_le_of_lt ?_ ht
    calc
      3*η^3*x t ≤ 3*η^3*(η^2)⁻¹ := by gcongr; exact le_of_not_ge hx
      _ = 3*η := by field_simp
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans
    ((add_le_add hrel hsrc).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul hη.le, show ((2:ℕ):ℝ)*(3/2) = (3:ℕ) by norm_num,
    Real.rpow_natCast,div_inv_eq_mul,add_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity)
      (pow_le_one₀ hη.le hη') (by norm_num)) (by positivity)) le_rfl)

end NHBandPoisson
