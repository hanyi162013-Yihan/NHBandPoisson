module

public import ExpandedMovingLift
public import ExpandedMovingLaplace

/-! Section 7.3 at the physical scale, uniformly over the bulk. The
comparison intensity changes with both the bandwidth and the center. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set Asymptotics
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

variable {ι : Type*} {l : Filter ι} {N W : ι → ℕ} {δ : ℝ}

private theorem physical_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    (F : ℕ → ℕ → ℂ → ℝ) (T : ℝ → ℝ) (ht : Continuous T)
    (hs : ∀ w m : ℕ → ℕ, (∀ n, 1 ≤ w n) → (∀ n, 1 ≤ m n) →
      Tendsto (fun n ↦ (w n:ℝ) / Real.sqrt ((w n*m n:ℕ):ℝ)) atTop (𝓝 0) →
      ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ p : Ioi (0:ℝ),
      Tendsto (fun n ↦ bulkMeanDensityLimit (w n) (z n)) atTop (𝓝 (p:ℝ)) →
      Tendsto (fun n ↦ F (w n) (w n*m n) (z n)) atTop (𝓝 (T p))) :
    Tendsto (fun i ↦ ⨆ z : bulk δ,
      |F (W i) (N i) z - T (bulkMeanDensityLimit (W i) z)|) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let P w n z := |F w n z - T (bulkMeanDensityLimit w z)| < ε/2
  have he : ∀ᶠ i in l, ∀ z ∈ bulk δ, P (W i) (N i) z := by
    refine expanded_moving_site_lift hδ hδ' hN hw h ?_
    intro w m hw' hm hr z hz p hp
    have hx := (hs w m hw' hm hr z hz p hp).sub (ht.continuousAt.tendsto.comp hp)
    rw [sub_self] at hx
    filter_upwards [Metric.tendsto_nhds.mp hx _ (half_pos hε)] with n hn
    rwa [Real.dist_eq,sub_zero] at hn
  filter_upwards [he] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (Real.iSup_nonneg fun z ↦ abs_nonneg _)]
  exact lt_of_le_of_lt (Real.iSup_le (fun z ↦ (hi z z.prop).le) (half_pos hε).le) (half_lt_self hε)

/-- Uniform comparison at √N with the Poisson Laplace functional of
intensity ν_W(z), even when the widths stay bounded or oscillate. -/
theorem expanded_physical_laplace_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {f : ℂ → ℝ} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (hf₀ : ∀ w, 0 ≤ f w) :
    Tendsto (fun i ↦ ⨆ z : bulk δ,
      |(∫ A, Real.exp (-(∑ j, f ((Real.sqrt (N i:ℝ):ℂ) * (orderedEigenvalues A j - (z:ℂ)))))
        ∂matrixLaw (W i) (N i / W i)) -
        Real.exp (-(bulkMeanDensityLimit (W i) z * ∫ w : ℂ, 1 - Real.exp (-f w)))|)
      l (𝓝 0) := by
  refine physical_site_sup hδ hδ' hN hw h (fun w n z ↦
    ∫ A, Real.exp (-(∑ j, f ((Real.sqrt (n:ℝ):ℂ) * (orderedEigenvalues A j - z))))
      ∂matrixLaw w (n/w))
    (fun p ↦ Real.exp (-(p * ∫ w : ℂ, 1 - Real.exp (-f w))))
    (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg) ?_
  intro w m hw' hm hr z hz p hp
  refine (expanded_moving_laplace hδ hδ' hw' hm hr hz p hp hf hb hf₀).congr' ?_
  filter_upwards with n
  rw [Nat.mul_div_cancel_left _ (hw' n)]

/-- The same local density gives the mean in every bounded Borel window. -/
theorem expanded_physical_mean_site_sup (hδ : 0 < δ) (hδ' : δ < 1)
    (hN : Tendsto N l atTop) (hw : ∀ᶠ i in l, 1 ≤ W i ∧ W i ∣ N i)
    (h : (fun i ↦ (W i : ℝ)) =o[l] (fun i ↦ Real.sqrt (N i : ℝ)))
    {B : Set ℂ} (hB : MeasurableSet B) (hb : Bornology.IsBounded B) :
    Tendsto (fun i ↦ ⨆ z : bulk δ,
      |(∫ A, (scaledBandWindowCount (Real.sqrt (N i:ℝ)) z B A:ℝ)
        ∂matrixLaw (W i) (N i / W i)) - volume.real B * bulkMeanDensityLimit (W i) z|)
      l (𝓝 0) := by
  refine physical_site_sup hδ hδ' hN hw h (fun w n z ↦
    ∫ A, (scaledBandWindowCount (Real.sqrt (n:ℝ)) z B A:ℝ) ∂matrixLaw w (n/w))
    (fun p ↦ volume.real B * p) (continuous_const.mul continuous_id) ?_
  intro w m hw' hm hr z hz p hp
  refine ((expanded_moving_process_means hδ hδ' hw' hm hr hz p hp).2 B hB hb).congr' ?_
  filter_upwards with n
  rw [Nat.mul_div_cancel_left _ (hw' n)]

end NHBandPoisson

