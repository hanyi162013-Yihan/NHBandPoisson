module

public import NHBandPoisson.PositiveDensityMoments

/-! Exponential deficits on both sides of zero determine the first
moment at the same scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_endpointMean_of_exponentialDeficits {X : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] (P : (n : ℕ) → ProbabilityMeasure (X n))
    (S : (n : ℕ) → X n → ℝ) (hS : ∀ n, Measurable (S n))
    (p : ℕ → ℝ) (hp : ∀ n, 0 < p n)
    (hI : ∀ t : ℝ, ∀ᶠ n in atTop, Integrable (fun x ↦ Real.exp (-t * S n x)) (P n : Measure (X n)))
    (hT : ∀ t : ℝ, Tendsto (fun n ↦ (1 - ∫ x, Real.exp (-t * S n x) ∂(P n : Measure (X n))) / p n)
      atTop (𝓝 ((5 / 4) * (t - t ^ 2)))) :
    Tendsto (fun n ↦ (∫ x, S n x ∂(P n : Measure (X n))) / p n) atTop (𝓝 (5 / 4)) := by
  let μ (n : ℕ) := (P n : Measure (X n))
  let L (n : ℕ) := (∫ x, S n x ∂μ n) / p n
  let D (t : ℝ) (n : ℕ) := (1 - ∫ x, Real.exp (-t * S n x) ∂μ n) / p n
  have hSInt : ∀ᶠ n in atTop, Integrable (S n) (μ n) := by
    filter_upwards [hI 1, hI (-1)] with n h₁ h₂
    have hP : Integrable (fun x ↦ Real.exp (S n x)) (μ n) := by
      simpa only [neg_neg, one_mul] using h₂
    have hN : Integrable (fun x ↦ Real.exp (-S n x)) (μ n) := by
      simpa only [neg_mul, one_mul] using h₁
    refine (hP.add hN).mono' (hS n).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    change ‖S n x‖ ≤ Real.exp (S n x) + Real.exp (-S n x)
    rw [Real.norm_eq_abs]
    rcases le_total 0 (S n x) with h | h
    · rw [abs_of_nonneg h]
      exact (show S n x ≤ Real.exp (S n x) by linarith only [Real.add_one_le_exp (S n x)]).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · rw [abs_of_nonpos h]
      exact (show -S n x ≤ Real.exp (-S n x) by linarith only [Real.add_one_le_exp (-S n x)]).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
  have hJ (t : ℝ) : ∀ᶠ n in atTop, D t n ≤ t * L n := by
    filter_upwards [hSInt, hI t] with n hs he
    let _ : IsProbabilityMeasure (μ n) := inferInstanceAs (IsProbabilityMeasure (P n : Measure (X n)))
    have hF : Integrable (fun x ↦ 1 + (-t) * S n x) (μ n) :=
      (integrable_const (1 : ℝ)).add (hs.const_mul _)
    have he' : Integrable (fun x ↦ Real.exp (-t * S n x)) (μ n) := he
    have h := integral_mono hF he' (fun x ↦ by simpa only [add_comm] using Real.add_one_le_exp (-t * S n x))
    rw [integral_add (integrable_const (1 : ℝ)) (hs.const_mul (-t)), integral_const, probReal_univ, one_smul,
      integral_const_mul] at h
    have hh : 1 - (∫ x, Real.exp (-t * S n x) ∂μ n) ≤ t * (∫ x, S n x ∂μ n) := by
      linarith only [h]
    exact (div_le_div_of_nonneg_right hh (hp n).le).trans_eq (by unfold L; ring)
  have hSlope {t : ℝ} (ht : t ≠ 0) : Tendsto (fun n ↦ D t n / t) atTop (𝓝 ((5 / 4) * (1 - t))) := by
    have h := (hT t).div_const t
    convert h using 1
    field_simp [ht]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / 5
  have hr : 0 < r := by unfold r; positivity
  have hLo : 5 / 4 - ε < (5 / 4) * (1 - r) := by unfold r; linarith only [hε]
  have hHi : (5 / 4) * (1 - (-r)) < 5 / 4 + ε := by unfold r; linarith only [hε]
  filter_upwards [(hSlope hr.ne').eventually (Ioi_mem_nhds hLo),
    (hSlope (neg_ne_zero.mpr hr.ne')).eventually (Iio_mem_nhds hHi), hJ r, hJ (-r)]
    with n hl hu hL hU
  have hL' : D r n / r ≤ L n := (div_le_iff₀ hr).mpr (hL.trans_eq (mul_comm _ _))
  have hU' : L n ≤ D (-r) n / (-r) := by
    apply (le_div_iff_of_neg (neg_neg_of_pos hr)).mpr
    rw [mul_comm (L n) (-r)]
    exact hU
  change dist (L n) (5 / 4) < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hl.trans_le hL'], by linarith only [hU'.trans_lt hu]⟩

end NHBandPoisson
