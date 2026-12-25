module

public import NHBandPoisson.PoissonBoundedNearestRange
public import NHBandPoisson.PoissonCountDescendingFactorialGenerating
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The number of distinct nearest atoms over bounded centers has
an explicit exponential tail beyond the area scale of the center set. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem real_poissonMeasure_Ici_le_exp (a : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    (poissonMeasure a).real (Ici k) ≤ Real.exp ((a : ℝ) * (Real.exp t - 1) - t*k) := by
  let μ := poissonMeasure a
  let g (n : ℕ) := Real.exp t ^ n
  let e := Real.exp t ^ k
  have h₀ (n : ℕ) : 0 ≤ g n := pow_nonneg (Real.exp_nonneg _) _
  have he : 0 < e := pow_pos (Real.exp_pos _) _
  have hg : Integrable g μ := by
    have h (n : ℕ) : countDescendingFactorialPower 0 (Real.exp t) n = g n := by
      simp [g, countDescendingFactorialPower]
    exact (integral_countDescendingFactorialPower_poissonMeasure a 0 (Real.exp_nonneg t)).1.congr (ae_of_all _ h)
  have hSub : Ici k ⊆ {n | e ≤ g n} := fun n hn ↦
    pow_le_pow_right₀ (Real.one_le_exp_iff.mpr ht) (show k ≤ n from hn)
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hSub) he.le).trans
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ h₀) hg e)
  change e * μ.real (Ici k) ≤ ∫ n, Real.exp t ^ n ∂poissonMeasure a at h
  rw [PlanarPoissonWindow.integral_poisson_pow] at h
  rw [Real.exp_sub, mul_comm t (k : ℝ), Real.exp_nat_mul]
  exact (le_div_iff₀ he).mpr (by simpa only [mul_comm] using h)

namespace PlanarPoissonSample

theorem real_law_boundedNearestRange_ncard_ge_le_exp {J : Type*} [Countable J] (a : J → ℂ)
    {R r t : ℝ} (hR : 0 ≤ R) (hA : ∀ j, ‖a j‖ ≤ R) (hr : 0 ≤ r) (ht : 0 ≤ t) (k : ℕ) :
    law.real {p | k ≤ (boundedNearestRange a p).ncard} ≤
      Real.exp (-(Real.pi*r^2)) +
        Real.exp (Real.pi*(2*R + r)^2*(Real.exp t - 1) - t*k) := by
  have h := real_law_boundedNearestRange_ncard_ge_le a hA hr k
  apply h.trans
  apply add_le_add_right
  have hP := real_poissonMeasure_Ici_le_exp (volume (ball (0 : ℂ) (2*R + r))).toNNReal ht k
  rw [show ((volume (ball (0 : ℂ) (2*R + r))).toNNReal : ℝ) = Real.pi*(2*R + r)^2 from
    volumeReal_complex_ball 0 (by positivity)] at hP
  exact hP

theorem real_law_boundedNearestRange_ncard_ge_le_exponential {J : Type*} [Countable J] (a : J → ℂ)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ j, ‖a j‖ ≤ R) (k : ℕ) (hk : 64*Real.pi*R^2 ≤ k) :
    law.real {p | k ≤ (boundedNearestRange a p).ncard} ≤
      Real.exp (-(k : ℝ)/16) + Real.exp (-(k : ℝ)/2) := by
  let r := Real.sqrt ((k : ℝ)/(16*Real.pi))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hSq : r^2 = (k : ℝ)/(16*Real.pi) := Real.sq_sqrt (by positivity)
  have hLe : 2*R ≤ r := by
    rw [← sq_le_sq₀ (by positivity) hr, hSq, le_div_iff₀ (by positivity)]
    nlinarith only [hk]
  have hPi : Real.pi*r^2 = (k : ℝ)/16 := by
    rw [hSq]
    field_simp [Real.pi_ne_zero]
  have hB : Real.pi*(2*R + r)^2 ≤ (k : ℝ)/4 := by
    calc
      _ ≤ Real.pi*(2*r)^2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hLe])) Real.pi_pos.le
      _ = 4*(Real.pi*r^2) := by ring
      _ = _ := by rw [hPi]; ring
  have hRate : 0 ≤ Real.pi*(2*R + r)^2 := by positivity
  have h := real_law_boundedNearestRange_ncard_ge_le_exp a hR hA hr zero_le_one k
  apply h.trans
  apply add_le_add
  · rw [hPi, neg_div]
  · apply Real.exp_le_exp.mpr
    have hX := mul_le_mul_of_nonneg_left (show Real.exp 1 - 1 ≤ 2 by linarith [Real.exp_one_lt_three]) hRate
    linarith only [hB, hX]

end PlanarPoissonSample

end NHBandPoisson
