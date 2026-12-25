module

public import NHBandPoisson.WeakMeasureUniformMoment
public import NHBandPoisson.WeakObservationLawStability

/-! Almost-sure convergence and a uniform second moment imply
convergence of the means of nonnegative random variables. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem tendsto_integral_of_ae_tendsto_of_uniform_square_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ m, Measurable (F m)) (hG : Measurable G)
    (hF₀ : ∀ m f, 0 ≤ F m f) (hG₀ : ∀ f, 0 ≤ G f)
    (hIntF : ∀ m, Integrable (F m) μ) (hGInt : Integrable G μ)
    (hT : ∀ᵐ f ∂μ, Tendsto (fun m ↦ F m f) atTop (𝓝 (G f)))
    {M : ℝ} (hM : ∀ m, Integrable (fun f ↦ (F m f)^2) μ ∧ (∫ f, (F m f)^2 ∂μ) ≤ M) :
    Tendsto (fun m ↦ ∫ f, F m f ∂μ) atTop (𝓝 (∫ f, G f ∂μ)) := by
  let P (m : ℕ) := observationLaw μ (hF m)
  let Q := observationLaw μ hG
  have hWeak : Tendsto P atTop (𝓝 Q) :=
    tendsto_observationLaw_of_ae_tendsto μ (fun m ↦ (hF m)) hG hT
  let H (x : ℝ) := max 0 x
  have hH : Continuous H := continuous_const.max continuous_id
  have hHF (m : ℕ) : H ∘ F m = F m := funext (fun f ↦ max_eq_right (hF₀ m f))
  have hHG : H ∘ G = G := funext (fun f ↦ max_eq_right (hG₀ f))
  have hIntP (m : ℕ) : Integrable H (P m : Measure ℝ) := by
    apply (integrable_map_measure hH.aestronglyMeasurable (hF m).aemeasurable).mpr
    simpa only [← Function.comp_apply (f := H) (g := F m),hHF m] using hIntF m
  have hIntQ : Integrable H (Q : Measure ℝ) := by
    apply (integrable_map_measure hH.aestronglyMeasurable hG.aemeasurable).mpr
    simpa only [← Function.comp_apply (f := H) (g := G),hHG] using hGInt
  have hFF (m : ℕ) : (fun f ↦ (H (F m f))^2) = fun f ↦ (F m f)^2 := by
    funext f
    rw [show H (F m f) = F m f from max_eq_right (hF₀ m f)]
  have hSq (m : ℕ) : Integrable (fun x ↦ (H x)^2) (P m : Measure ℝ) ∧
      (∫ x, (H x)^2 ∂(P m : Measure ℝ)) ≤ M := by
    have hH₂ := (hH.fun_pow 2).aestronglyMeasurable (μ := (P m : Measure ℝ))
    have hMap := (hF m).aemeasurable (μ := μ)
    have h := hM m
    change Integrable (fun f ↦ (F m f)^2) μ ∧ (∫ f, (F m f)^2 ∂μ) ≤ M at h
    constructor
    · apply (integrable_map_measure hH₂ hMap).mpr
      change Integrable (fun f ↦ (H (F m f))^2) μ
      rw [hFF]
      exact h.1
    · change (∫ x, (H x)^2 ∂μ.map (F m)) ≤ M
      rw [integral_map hMap hH₂]
      change (∫ f, (fun g ↦ (H (F m g))^2) f ∂μ) ≤ M
      rw [hFF]
      exact h.2
  have h := tendsto_integral_of_weakProbability_of_eventually_square_bound
    hWeak hH (fun x ↦ le_max_left 0 x) hIntQ hIntP (Eventually.of_forall hSq)
  have he (m : ℕ) : (∫ x, H x ∂(P m : Measure ℝ)) = ∫ f, F m f ∂μ :=
    (integral_map (hF m).aemeasurable hH.aestronglyMeasurable).trans
      (congrArg (fun F : Ω → ℝ ↦ ∫ f, F f ∂μ) (hHF m))
  have he' : (∫ x, H x ∂(Q : Measure ℝ)) = ∫ f, G f ∂μ :=
    (integral_map hG.aemeasurable hH.aestronglyMeasurable).trans
      (congrArg (fun G : Ω → ℝ ↦ ∫ f, G f ∂μ) hHG)
  simpa only [he,he'] using h

end NHBandPoisson
