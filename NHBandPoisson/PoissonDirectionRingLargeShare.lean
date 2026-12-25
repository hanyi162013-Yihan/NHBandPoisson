module

public import NHBandPoisson.PoissonDirectionRingShare

/-! Above a logarithmic threshold for the scaled share Wu, all profiles
carry negligible weight, uniformly in the position of the deleted row. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson.DirectionRing

open MeasureTheory.Measure

variable {ℓ : ℕ}

theorem share_large {δ L : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 0 ≤ L) :
    ∀ A : ℝ, ∃ D > 0, ∀ᶠ W : ℕ in atTop,
      ∀ {n : ℕ} (r : Fin n), 2 ≤ n → (n:ℝ) ≤ (W:ℝ)^2 → ∀ q ∈ Icc 0 (1-δ),
      ∀ (μ : Measure (RingIncrements n)) [IsAddRightInvariant μ],
      ∀ H : RingIncrements n → ℝ, Measurable H →
      (∀ y z, H y-H z ≤ L*∑ i, |y.val i-z.val i|) →
      ∀ [IsFiniteMeasure (μ.withDensity (gibbsWeight (fun _ ↦ q) W H))],
        ∀ u ∈ Ioo (0:ℝ) 1,
          D*Real.log W ≤ u*W →
          let base := μ.withDensity (gibbsWeight (fun _ ↦ q) W H)
          (∫⁻ y, shareFactor W (tilt r q) u y ∂base) ≤
            ENNReal.ofReal ((W:ℝ)^(-A)) * base univ := by
  obtain ⟨d,b,t,hd,_,hb,_,hm⟩ := partition_margin hδ hδ' hL
  have hat : Tendsto (fun w : ℕ ↦ (w:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := (direction_exp_rate 2 hb 2).eventually_lt_const (by positivity : 0 < d/6)
  intro A
  refine ⟨4*(|A|+1)/d,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,hat.eventually hs,
    hat.eventually_ge_atTop t,hat.eventually_ge_atTop (8/d)]
    with W hW hs ht hw
  intro n r hn hn' q hq μ hμ H hH hLip hFin u hu h base
  have h1 : 1 ≤ (W:ℝ) := by exact_mod_cast (show 1 ≤ W by omega)
  have hT (y : RingIncrements n) : tilt r q y ∈ Icc (0:ℝ) 3 :=
    ⟨(tilt_mem r hq.1 y).1,(tilt_mem r hq.1 y).2.trans (by linarith [hq.2])⟩
  have hsize : (n:ℝ)*(2*Real.exp (-b*W)) ≤ d/6 :=
    (mul_le_mul_of_nonneg_right hn' (by positivity)).trans hs.le
  have hMean := hm r hn q hq W ht hsize μ H hH hLip
  have hwd : 8 ≤ d*W := by rw [mul_comm]; exact (div_le_iff₀ hd).mp hw
  refine (shareFactor_integral base hW hd hwd (measurable_tilt r q) hT hMean hu).trans ?_
  apply mul_le_mul' _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le h1),Real.exp_le_exp]
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h
  linarith only [h,mul_le_mul_of_nonneg_right (le_abs_self A) (Real.log_nonneg h1),
    Real.log_nonneg h1]

end NHBandPoisson.DirectionRing

