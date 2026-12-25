module

public import NHBandPoisson.NormalizedPositiveDensityLimit

/-! Convergence of the integrals can replace an integrable envelope
when positive densities converge pointwise. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_tvDist_normalizedPositiveDensityLaw_of_integral_tendsto
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
    (F : ℕ → X → ℝ) (f : X → ℝ)
    (hF : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hFI : ∀ n, Integrable (F n) μ) (hfI : Integrable f μ)
    (hFP : ∀ n x, 0 < F n x) (hfP : ∀ x, 0 < f x)
    (hMass : Tendsto (fun n ↦ ∫ x, F n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)))
    (hPoint : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ tvDist
      (normalizedPositiveDensityLaw μ (F n) (hF n) (hFI n) (hFP n) : Measure X)
      (normalizedPositiveDensityLaw μ f hf hfI hfP : Measure X)) atTop (𝓝 0) := by
  let g (n : ℕ) (x : X) := min (F n x) (f x)
  have hg (n : ℕ) : Measurable (g n) := (hF n).min hf
  have hg₀ (n : ℕ) (x : X) : 0 ≤ g n x := le_min (hFP n x).le (hfP x).le
  have hgB (n : ℕ) (x : X) : ‖g n x‖ ≤ f x := by
    rw [Real.norm_of_nonneg (hg₀ n x)]
    exact min_le_right _ _
  have hgI (n : ℕ) : Integrable (g n) μ :=
    hfI.mono' (hg n).aestronglyMeasurable (ae_of_all _ (hgB n))
  have hG : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence f
      (Eventually.of_forall fun n ↦ (hg n).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ (hgB n)) hfI
    exact ae_of_all _ fun x ↦ by
      simpa only [min_self] using (hPoint x).min (tendsto_const_nhds (x := f x))
  have hEq (n : ℕ) (x : X) : |F n x-f x| = F n x+f x-2*g n x := by
    by_cases h : F n x ≤ f x
    · rw [abs_of_nonpos (sub_nonpos.mpr h),show g n x = F n x from min_eq_left h]
      ring
    · have h' := le_of_not_ge h
      rw [abs_of_nonneg (sub_nonneg.mpr h'),show g n x = f x from min_eq_right h']
      ring
  have hL : Tendsto (fun n ↦ ∫ x, |F n x-f x| ∂μ) atTop (𝓝 0) := by
    have h := (hMass.add (tendsto_const_nhds (x := ∫ x, f x ∂μ))).sub (hG.const_mul (2:ℝ))
    have h₀ : (∫ x, f x ∂μ)+(∫ x, f x ∂μ)-2*(∫ x, f x ∂μ) = 0 := by ring
    rw [h₀] at h
    refine h.congr fun n ↦ ?_
    simp_rw [hEq n]
    change _ = ∫ x, (F n + f) x - 2*g n x ∂μ
    rw [integral_sub ((hFI n).add hfI) ((hgI n).const_mul _),
      integral_add' (hFI n) hfI,integral_const_mul]
  have h := (hL.const_mul (2:ℝ)).div_const (∫ x, f x ∂μ)
  simp only [mul_zero,zero_div] at h
  exact squeeze_zero (fun _ ↦ tvDist_nonneg)
    (fun n ↦ tvDist_normalizedPositiveDensityLaw_le μ (hF n) hf (hFI n) hfI (hFP n) hfP) h

end NHBandPoisson
