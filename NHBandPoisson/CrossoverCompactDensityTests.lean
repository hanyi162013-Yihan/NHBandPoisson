module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.UniformSpace.CompactConvergence

/-! Integration of compactly supported tests against locally uniform
density limits. The test may have an integrable singularity. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_lintegral_of_compact_test_of_density
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {K : Set X} (hK : IsCompact K) {g : X→ℝ}
    (hg : Measurable g) (hgInt : Integrable g μ) (hg₀ : ∀ x,0≤g x)
    (hgK : ∀ x∉K,g x=0) (M : ℕ→Measure X) (F : ℕ→X→ℝ) (G : X→ℝ)
    (hF₀ : ∀ᶠ n in atTop,∀ x,0≤F n x) (hF : ∀ᶠ n in atTop,Measurable (F n))
    (hG : Continuous G) (hLim : TendstoLocallyUniformly F G atTop)
    (hCoarea : ∀ᶠ n in atTop,
      (∫⁻ x,ENNReal.ofReal (g x) ∂M n)=∫⁻ x,ENNReal.ofReal (g x)*ENNReal.ofReal (F n x) ∂μ) :
    Tendsto (fun n ↦ ∫⁻ x,ENNReal.ofReal (g x) ∂M n) atTop (𝓝 (ENNReal.ofReal (∫ x,g x*G x ∂μ))) := by
  have hNear := (Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hLim.tendstoLocallyUniformlyOn.mono (subset_univ K))))
    1 zero_lt_one
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hG.continuousOn
  let b := |C|+1
  have hBd : ∀ᶠ n in atTop,∀ᵐ x ∂μ,‖g x*F n x‖≤g x*b := by
    filter_upwards [hNear] with n hn
    refine .of_forall fun x ↦ ?_
    by_cases hx : x∈K
    · rw [norm_mul,Real.norm_of_nonneg (hg₀ x)]
      apply mul_le_mul_of_nonneg_left _ (hg₀ x)
      have hN := hn x hx
      change dist (G x) (F n x)<1 at hN
      rw [dist_comm,dist_eq_norm] at hN
      exact (norm_le_norm_sub_add _ _).trans (by unfold b; linarith [hC x hx,le_abs_self C])
    · simp [hgK x hx]
  have h := tendsto_integral_filter_of_dominated_convergence (fun x ↦ g x*b)
    (hF.mono fun _ hn ↦ (hg.mul hn).aestronglyMeasurable) hBd (hgInt.mul_const b)
    (.of_forall fun x ↦ (hLim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ x)).const_mul (g x))
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [hF,hF₀,hBd,hCoarea] with n hn h₀ hb he
  change ENNReal.ofReal (∫ x,g x*F n x ∂μ)=(∫⁻ x,ENNReal.ofReal (g x) ∂M n)
  have hi : Integrable (fun x ↦ g x*F n x) μ :=
    (hgInt.mul_const b).mono' (hg.mul hn).aestronglyMeasurable hb
  rw [he,ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun x ↦ mul_nonneg (hg₀ x) (h₀ x))]
  exact lintegral_congr fun x ↦ ENNReal.ofReal_mul (hg₀ x)

end NHBandPoisson
