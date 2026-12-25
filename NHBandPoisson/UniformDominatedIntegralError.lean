module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A common integrable majorant turns uniform pointwise control over
a parameter family into uniform control of the integrated error. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem eventually_uniform_integral_abs_of_uniform_of_dominated
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → ι → α → ℝ} {G : α → ℝ} (hG : Integrable G μ) (hG₀ : ∀ x, 0 ≤ G x)
    (hF : ∀ n i, AEStronglyMeasurable (F n i) μ)
    (hDom : ∀ᶠ n in atTop, ∀ i, ∀ᵐ x ∂μ, |F n i x| ≤ G x)
    (hUniform : ∀ η > (0:ℝ), ∀ᶠ n in atTop, ∀ i x, |F n i x| ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, Integrable (F n i) μ ∧ (∫ x, |F n i x| ∂μ) < ε := by
  let a (k : ℕ) := ((k:ℝ)+1)⁻¹
  let H (k : ℕ) (x : α) := min (a k) (G x)
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have haT : Tendsto a atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hH (k : ℕ) : Integrable (H k) μ := by
    have hCont : Continuous (fun y : ℝ ↦ min (a k) y) := continuous_const.min continuous_id
    refine hG.mono' (hCont.comp_aestronglyMeasurable hG.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (le_min (ha k).le (hG₀ x))]
      exact min_le_right _ _
  have ht : Tendsto (fun k ↦ ∫ x, H k x ∂μ) atTop (𝓝 0) := by
    have hPoint (x : α) : Tendsto (fun k ↦ H k x) atTop (𝓝 0) := by
      simpa only [H,min_eq_left (hG₀ x)] using haT.min (tendsto_const_nhds (x:=G x))
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence G
      (fun k ↦ (hH k).aestronglyMeasurable) hG
      (fun k ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (le_min (ha k).le (hG₀ x))]
        exact min_le_right _ _) (ae_of_all _ hPoint)
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hDom,hUniform (a k) (ha k)] with n hn hUniform' i
  have hInt : Integrable (F n i) μ := hG.mono' (hF n i) (by simpa only [Real.norm_eq_abs] using hn i)
  refine ⟨hInt,(integral_mono_ae hInt.abs (hH k) ?_).trans_lt hk⟩
  filter_upwards [hn i] with x hx
  exact le_min (hUniform' i x) hx

end NHBandPoisson
