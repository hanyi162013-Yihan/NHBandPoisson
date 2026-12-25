module

public import NHBandPoisson.CrossoverArcDeterminantClipComparison

/-! A uniform second-moment estimate controls removal of the
determinant cutoff when the reference law changes with the mesh. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem norm_sub_crossoverArcDeterminantClip_le {R : ℝ} (hR : 0<R) (z : ℂ) :
    ‖z-crossoverArcDeterminantClip R z‖≤(2/R)*‖z‖^2 := by
  by_cases hz : ‖z‖≤R
  · rw [crossoverArcDeterminantClip_eq_self hR hz,sub_self,norm_zero]
    positivity
  · have hz' : R≤‖z‖ := le_of_not_ge hz
    calc
      _ ≤ ‖z‖+‖crossoverArcDeterminantClip R z‖ := norm_sub_le _ _
      _ ≤ 2*‖z‖ := by rw [two_mul]; exact add_le_add le_rfl (norm_crossoverArcDeterminantClip_le hR z).2
      _ ≤ (2/R)*‖z‖^2 := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hR).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hz' (norm_nonneg z)]

theorem norm_integral_sub_crossoverArcDeterminantClip_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X→ℂ} (hF : MemLp F 2 μ)
    {R : ℝ} (hR : 0<R) :
    ‖(∫ x,F x ∂μ)-(∫ x,crossoverArcDeterminantClip R (F x) ∂μ)‖≤
      (2/R)*(∫ x,‖F x‖^2 ∂μ) := by
  have hInt : Integrable F μ := memLp_one_iff_integrable.mp (hF.mono_exponent (by norm_num))
  have hClip : Integrable (fun x ↦ crossoverArcDeterminantClip R (F x)) μ :=
    (integrable_const R).mono' ((continuous_crossoverArcDeterminantClip hR).comp_aestronglyMeasurable
      hInt.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ (norm_crossoverArcDeterminantClip_le hR (F x)).1)
  have hSquared : Integrable (fun x ↦ ‖F x‖^2) μ :=
    (memLp_two_iff_integrable_sq_norm hInt.aestronglyMeasurable).mp hF
  rw [← integral_sub hInt hClip]
  exact (norm_integral_le_of_norm_le (hSquared.const_mul (2/R))
    (Eventually.of_forall fun x ↦ norm_sub_crossoverArcDeterminantClip_le hR (F x))).trans_eq
      (integral_const_mul _ _)

theorem tendsto_crossoverArc_of_clipped_limits (F : ℕ→ℂ) (A : ℕ→ℕ→ℂ) (a : ℕ→ℂ) (z : ℂ)
    (hA : ∀ j,Tendsto (A j) atTop (𝓝 (a j))) (ha : Tendsto a atTop (𝓝 z))
    (hApprox : ∀ ε>0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, ‖F n-A j n‖≤ε) :
    Tendsto F atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε₃ : 0<ε/3 := by positivity
  obtain ⟨j,hTail,hClose⟩ := ((hApprox (ε/3) hε₃).and (Metric.tendsto_nhds.mp ha _ hε₃)).exists
  filter_upwards [hTail,Metric.tendsto_nhds.mp (hA j) _ hε₃] with n hn hn'
  have h₁ : dist (F n) (A j n)≤ε/3 := by rwa [dist_eq_norm]
  exact ((dist_triangle _ (A j n) _).trans
    (add_le_add h₁ (dist_triangle _ (a j) _))).trans_lt (by linarith)

end NHBandPoisson
