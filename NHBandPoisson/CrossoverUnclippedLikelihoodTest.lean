module

public import NHBandPoisson.CrossoverClippedLikelihoodTestLimit

/-! Vanishing absolute mass off the chart removes the clipping
indicator from every bounded continuous test. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 3800000 in
theorem tendsto_crossoverUnclippedLikelihoodTest
    {Ω : ℕ → Type*} [∀ m, MeasurableSpace (Ω m)]
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ∀ m, Measure (Ω m)) (Y : ∀ m, Ω m → X) (E : ∀ m, Ω m → ℝ)
    (hY : ∀ m, Measurable (Y m)) (hE : ∀ m, Measurable (E m))
    (hNonneg : ∀ m u, 0 ≤ E m u)
    (A : ∀ m, Set (Ω m)) (hA : ∀ m, MeasurableSet (A m))
    (hFinite : ∀ᶠ m in atTop, (∫⁻ u in A m, ENNReal.ofReal (E m u) ∂μ m) < ⊤)
    (hOff : Tendsto (fun m ↦ ∫⁻ u in (A m)ᶜ, ENNReal.ofReal (E m u) ∂μ m) atTop (𝓝 0))
    (f : BoundedContinuousFunction X ℂ) {z : ℂ}
    (hClip : Tendsto (fun m ↦ ∫ u in A m, (E m u:ℂ)*f (Y m u) ∂μ m) atTop (𝓝 z)) :
    Tendsto (fun m ↦ ∫ u, (E m u:ℂ)*f (Y m u) ∂μ m) atTop (𝓝 z) := by
  let F (m : ℕ) (u : Ω m) := (E m u:ℂ)*f (Y m u)
  let K (m : ℕ) := ∫⁻ u in (A m)ᶜ, ENNReal.ofReal (E m u) ∂μ m
  have hK : ∀ᶠ m in atTop, K m < ⊤ := hOff.eventually (Iio_mem_nhds (by simp))
  have hInt : ∀ᶠ m in atTop, Integrable (E m) (μ m) := by
    filter_upwards [hK,hFinite] with m hm hn
    refine (lintegral_ofReal_ne_top_iff_integrable (hE m).aestronglyMeasurable
      (ae_of_all _ (hNonneg m))).mp ?_
    rw [← lintegral_add_compl _ (hA m)]
    exact ENNReal.add_ne_top.mpr ⟨hn.ne,hm.ne⟩
  have hF (m : ℕ) : Measurable (F m) :=
    (Complex.continuous_ofReal.measurable.comp (hE m)).mul (f.continuous.measurable.comp (hY m))
  have hNorm (m : ℕ) (u : Ω m) : ‖F m u‖ ≤ ‖f‖*E m u := by
    rw [show ‖F m u‖=E m u*‖f (Y m u)‖ from by
      simp [F,norm_mul,Complex.norm_real,Real.norm_of_nonneg (hNonneg m u)]]
    exact (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hNonneg m u)).trans_eq (mul_comm _ _)
  have hFI : ∀ᶠ m in atTop, Integrable (F m) (μ m) :=
    hInt.mono fun m hm ↦ (hm.const_mul ‖f‖).mono' (hF m).aestronglyMeasurable (ae_of_all _ (hNorm m))
  have hLim : Tendsto (fun m ↦ ∫ u in (A m)ᶜ, F m u ∂μ m) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hUpper : Tendsto (fun m ↦ ‖f‖*(K m).toReal) atTop (𝓝 0) := by
      have h := ((ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ⊤)).tendsto.comp hOff).const_mul ‖f‖
      simpa only [ENNReal.toReal_zero,mul_zero,Function.comp_def,K] using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hInt,hFI] with m hm hfm
    have hDom : (∫ u in (A m)ᶜ, ‖F m u‖ ∂μ m) ≤ ∫ u in (A m)ᶜ, ‖f‖*E m u ∂μ m :=
      integral_mono hfm.norm.restrict (hm.const_mul ‖f‖).restrict (hNorm m)
    refine (norm_integral_le_integral_norm _).trans (hDom.trans_eq ?_)
    rw [integral_const_mul,integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hNonneg m))
      (hE m).aestronglyMeasurable]
  have h := hClip.add hLim
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hFI] with m hm
  exact integral_add_compl (hA m) hm

end NHBandPoisson
