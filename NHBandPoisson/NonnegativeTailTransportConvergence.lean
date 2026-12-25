module

public import NHBandPoisson.RealDensitySignedTailLaplace
public import NHBandPoisson.RealWassersteinOne
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pointwise convergence of nonnegative tails and convergence of
their integrals imply convergence of the optimal real transport cost. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem tendsto_realWassersteinOne_of_nonnegative_tails_and_means
    (P : ProbabilityMeasure ℝ) (Q : ℕ → ProbabilityMeasure ℝ)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x)
    (hQ : ∀ n, ∀ᵐ x ∂(Q n : Measure ℝ), 0 ≤ x)
    (hIP : Integrable id (P : Measure ℝ)) (hIQ : ∀ n, Integrable id (Q n : Measure ℝ))
    (hTail : ∀ t : ℝ, Tendsto (fun n ↦ (Q n : Measure ℝ).real (Ioi t)) atTop
      (𝓝 ((P : Measure ℝ).real (Ioi t))))
    (hMean : Tendsto (fun n ↦ ∫ x, x ∂(Q n : Measure ℝ)) atTop (𝓝 (∫ x, x ∂(P : Measure ℝ)))) :
    Tendsto (fun n ↦ realWassersteinOne P (Q n)) atTop (𝓝 0) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let A (t : ℝ) := (P : Measure ℝ).real (Ioi t)
  let B (n : ℕ) (t : ℝ) := (Q n : Measure ℝ).real (Ioi t)
  let M (n : ℕ) (t : ℝ) := min (A t) (B n t)
  have hA : Integrable A μ := integrableOn_measureReal_Ioi_of_nonnegativeSupport _ hP hIP
  have hB (n : ℕ) : Integrable (B n) μ :=
    integrableOn_measureReal_Ioi_of_nonnegativeSupport _ (hQ n) (hIQ n)
  have hNorm (n : ℕ) (t : ℝ) : ‖M n t‖ ≤ A t := by
    rw [Real.norm_of_nonneg (le_min measureReal_nonneg measureReal_nonneg)]
    exact min_le_left _ _
  have hMa (n : ℕ) : AEStronglyMeasurable (M n) μ :=
    (hA.aemeasurable.min (hB n).aemeasurable).aestronglyMeasurable
  have hMI (n : ℕ) : Integrable (M n) μ := hA.mono' (hMa n) (ae_of_all _ (hNorm n))
  have hM : Tendsto (fun n ↦ ∫ t, M n t ∂μ) atTop (𝓝 (∫ t, A t ∂μ)) :=
    tendsto_integral_of_dominated_convergence A hMa hA (fun n ↦ ae_of_all _ (hNorm n))
      (ae_of_all _ fun t ↦ by
        have hc : Tendsto (fun _ : ℕ ↦ A t) atTop (𝓝 (A t)) := tendsto_const_nhds
        have hb : Tendsto (fun n ↦ B n t) atTop (𝓝 (A t)) := hTail t
        simpa only [min_self] using hc.min hb)
  have hAB : Tendsto (fun n ↦ ∫ t, B n t ∂μ) atTop (𝓝 (∫ t, A t ∂μ)) := by
    have hp : (∫ x, x ∂(P : Measure ℝ)) = ∫ t, A t ∂μ := hIP.integral_eq_integral_meas_lt hP
    rw [← hp]
    exact hMean.congr fun n ↦ (hIQ n).integral_eq_integral_meas_lt (hQ n)
  have hE (n : ℕ) :
      (∫ t, |A t-B n t| ∂μ) = (∫ t, A t ∂μ)+(∫ t, B n t ∂μ)-2*(∫ t, M n t ∂μ) := by
    calc
      _ = ∫ t, A t+B n t-2*M n t ∂μ := by
        apply integral_congr_ae
        apply ae_of_all
        intro t
        change |A t-B n t| = A t+B n t-2*M n t
        rcases le_total (A t) (B n t) with h | h
        · rw [abs_of_nonpos (sub_nonpos.mpr h),show M n t = A t from min_eq_left h]
          ring
        · rw [abs_of_nonneg (sub_nonneg.mpr h),show M n t = B n t from min_eq_right h]
          ring
      _ = _ :=
        (integral_sub (hA.add (hB n)) ((hMI n).const_mul 2)).trans
          (congrArg₂ (· - ·) (integral_add hA (hB n)) (integral_const_mul _ _))
  have hZ : Tendsto (fun n ↦ ∫ t, |A t-B n t| ∂μ) atTop (𝓝 0) := by
    simp_rw [hE]
    have h := (hAB.const_add (∫ t, A t ∂μ)).sub (hM.const_mul 2)
    have hz : (∫ t, A t ∂μ)+(∫ t, A t ∂μ)-2*(∫ t, A t ∂μ) = 0 := by ring
    simpa only [hz] using h
  have hWhole (n : ℕ) : (∫ t, |A t-B n t|) = ∫ t, |A t-B n t| ∂μ := by
    unfold μ
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with t ht
    by_cases h : 0 < t
    · exact (indicator_of_mem (show t ∈ Ioi (0:ℝ) from h) (fun s ↦ |A s-B n s|)).symm
    · have ht₀ : t < 0 := lt_of_le_of_ne (le_of_not_gt h) ht
      rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from h)]
      simp only [A,B,measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ hP ht₀,
        measureReal_Ioi_eq_one_of_ae_nonneg_at_neg _ (hQ n) ht₀,sub_self,abs_zero]
  have hCost (n : ℕ) : realWassersteinOne P (Q n) = ENNReal.ofReal (∫ t, |A t-B n t| ∂μ) := by
    rw [realWassersteinOne_eq_ofReal_integral_abs_tail_sub P (Q n)
      (integrable_measureReal_Ioi_sub_of_nonnegativeSupport _ _ hP (hQ n) hIP (hIQ n)),← hWhole]
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hZ
  rw [ENNReal.ofReal_zero] at h
  exact h.congr (fun n ↦ (hCost n).symm)

end NHBandPoisson
