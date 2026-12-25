module

public import NHBandPoisson.WeakObservationLawStability

/-! Eventual equality on a coupling transfers a weak limit even when
the coupled observations vary with the index. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_observationLaw_of_ae_eventually_eq
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : ℕ → Ω → X}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hEq : ∀ᵐ p ∂μ, ∀ᶠ n in atTop, F n p = G n p)
    {Q : ProbabilityMeasure X}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hI (H : Ω → X) (hH : Measurable H) : Integrable (fun p ↦ f (H p)) μ :=
    (integrable_const (‖f‖:ℝ)).mono' (f.continuous.measurable.comp hH).aestronglyMeasurable
      (ae_of_all _ fun p ↦ f.norm_coe_le_norm (H p))
  have hMap (H : Ω → X) (hH : Measurable H) :
      (∫ x, f x ∂observationLaw μ hH) = ∫ p, f (H p) ∂μ :=
    integral_map hH.aemeasurable f.continuous.measurable.aestronglyMeasurable
  have hFint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hLaw f
  simp_rw [hMap] at hFint ⊢
  have hZero : Tendsto (fun n ↦ ∫ p, f (G n p)-f (F n p) ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ]
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ 2*‖f‖)
      (fun n ↦ ((f.continuous.measurable.comp (hG n)).sub
        (f.continuous.measurable.comp (hF n))).aestronglyMeasurable) (integrable_const _)
    · intro n
      exact ae_of_all _ fun p ↦ by
        change ‖f (G n p)-f (F n p)‖ ≤ 2*‖f‖
        exact (norm_sub_le _ _).trans
          (by linarith [f.norm_coe_le_norm (F n p),f.norm_coe_le_norm (G n p)])
    · filter_upwards [hEq] with p hp
      exact tendsto_const_nhds.congr' (hp.mono fun n hn ↦ by
        change (0:ℝ) = f (G n p)-f (F n p)
        rw [hn,sub_self])
  simp_rw [integral_sub (hI _ (hG _)) (hI _ (hF _))] at hZero
  simpa only [zero_add,sub_add_cancel] using hZero.add hFint

end NHBandPoisson
