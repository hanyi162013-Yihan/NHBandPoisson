module

public import NHBandPoisson.CrossoverCauchyPompeiu
public import NHBandPoisson.CrossoverArcRestrictionIntegrals

/-! The smooth trace comparison with the sharp logarithmic kernel and
inverse-radius cutoff costs. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem ofReal_norm_crossoverArcRestriction_le_kernel
    {g : ℂ→ℂ}
    (h₀ : Integrable (fun z : ℂ ↦ (z-0)⁻¹*crossoverWirtingerBar g z))
    (h₁ : Integrable (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar g z))
    (hCauchy : (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z) =
      (Real.pi:ℂ)*(g 1-g 0))
    {J : ℝ} {F G : ℂ→ℝ≥0∞}
    (hDeriv : ∀ᵐ z ∂(volume : Measure ℂ).restrict (ball (0:ℂ) (2*J)),
      ENNReal.ofReal ‖crossoverWirtingerBar g z‖≤F z+G z)
    (hOutside : ∀ z∉ball (0:ℂ) (2*J), crossoverWirtingerBar g z=0) :
    ENNReal.ofReal (Real.pi*‖g 1-g 0‖)≤
      ∫⁻ z in ball (0:ℂ) (2*J),ENNReal.ofReal (crossoverArcRestrictionKernel z)*(F z+G z) := by
  let D := ball (0:ℂ) (2*J)
  let f (z : ℂ) := (z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z
  let K (z : ℂ) := ENNReal.ofReal (crossoverArcRestrictionKernel z)
  have hf : Integrable f := by
    have he : f = ((fun z : ℂ ↦ (z-0)⁻¹*crossoverWirtingerBar g z)-
        (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar g z)) := by
      funext z
      change (z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z =
        (z-0)⁻¹*crossoverWirtingerBar g z-(z-1)⁻¹*crossoverWirtingerBar g z
      rw [sub_zero,sub_mul]
    rw [he]
    exact h₀.sub h₁
  have hIntegral : (∫ z,f z)=(Real.pi:ℂ)*(g 1-g 0) := hCauchy
  have hL : Real.pi*‖g 1-g 0‖≤∫ z,‖f z‖ := by
    have h := norm_integral_le_integral_norm (μ:=(volume:Measure ℂ)) f
    rw [hIntegral,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos] at h
    exact h
  have hN : (∫⁻ z,ENNReal.ofReal ‖f z‖) = ∫⁻ z in D,ENNReal.ofReal ‖f z‖ := by
    rw [← lintegral_indicator (show MeasurableSet D from measurableSet_ball)]
    apply lintegral_congr
    intro z
    by_cases hz : z∈D
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      simp [f,hOutside z hz]
  have hAlmost (a : ℂ) : ∀ᵐ z : ℂ ∂(volume : Measure ℂ), z≠a := by
    rw [ae_iff]
    simp
  calc
    _ ≤ ENNReal.ofReal (∫ z,‖f z‖) := ENNReal.ofReal_le_ofReal hL
    _ = ∫⁻ z in D,ENNReal.ofReal ‖f z‖ := by
      rw [ofReal_integral_eq_lintegral_ofReal hf.norm (.of_forall (fun _ ↦ norm_nonneg _)),hN]
    _ ≤ ∫⁻ z in D,K z*(F z+G z) := by
      apply lintegral_mono_ae
      filter_upwards [hDeriv,ae_restrict_of_ae (hAlmost 0),
        ae_restrict_of_ae (hAlmost 1)] with z hz hz₀ hz₁
      unfold f K
      rw [norm_mul,norm_crossoverArcCauchyDifference_eq hz₀ hz₁,
        ENNReal.ofReal_mul (crossoverArcRestrictionKernel_nonneg z)]
      exact mul_le_mul' le_rfl hz

theorem norm_crossoverArcRestriction_trace_le_of_cauchy
    {g : ℂ→ℂ}
    (h₀ : Integrable (fun z : ℂ ↦ (z-0)⁻¹*crossoverWirtingerBar g z))
    (h₁ : Integrable (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar g z))
    (hCauchy : (∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar g z) =
      (Real.pi:ℂ)*(g 1-g 0))
    {J A B E : ℝ} (hJ : 2≤J) (hA : 0≤A) (hB : 0≤B) (hE : 0≤E)
    {F G : ℂ→ℝ≥0∞} (hF : Measurable F)
    (hDeriv : ∀ z∈ball (0:ℂ) (2*J), ENNReal.ofReal ‖crossoverWirtingerBar g z‖≤F z+G z)
    (hOutside : ∀ z∉ball (0:ℂ) (2*J), crossoverWirtingerBar g z=0)
    (hInterior : ∀ z∈ball (0:ℂ) (2*J), F z≤ENNReal.ofReal A)
    (hSupport : ∀ z : ℂ, ‖z‖≤J → G z=0)
    (hCollar : ∀ z : ℂ, ‖z‖∈Ioo J (2*J) → G z≤ENNReal.ofReal (B/J*(1+‖z‖*E))) :
    Real.pi*‖g 1-g 0‖≤A*(14*Real.pi+4*Real.pi*Real.log J) +
      B*(1/J+2*E)*(4*Real.pi*Real.log 2) := by
  have hE₀ : 0≤A*(14*Real.pi+4*Real.pi*Real.log J) +
      B*(1/J+2*E)*(4*Real.pi*Real.log 2) := by
    positivity [Real.log_nonneg (show 1≤J by linarith),Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  apply (ENNReal.ofReal_le_ofReal_iff hE₀).mp
  exact (ofReal_norm_crossoverArcRestriction_le_kernel h₀ h₁ hCauchy
      ((ae_restrict_mem measurableSet_ball).mono hDeriv) hOutside).trans
    (lintegral_crossoverArcRestrictionKernel_cutoff_terms hJ hA hB hE hF hInterior hSupport hCollar)

theorem norm_crossoverArcRestriction_smooth_trace_le
    {g : ℂ→ℂ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    {J A B E : ℝ} (hJ : 2≤J) (hA : 0≤A) (hB : 0≤B) (hE : 0≤E)
    {F G : ℂ→ℝ≥0∞} (hF : Measurable F)
    (hDeriv : ∀ z∈ball (0:ℂ) (2*J), ENNReal.ofReal ‖crossoverWirtingerBar g z‖≤F z+G z)
    (hOutside : ∀ z∉ball (0:ℂ) (2*J), crossoverWirtingerBar g z=0)
    (hInterior : ∀ z∈ball (0:ℂ) (2*J), F z≤ENNReal.ofReal A)
    (hSupport : ∀ z : ℂ, ‖z‖≤J → G z=0)
    (hCollar : ∀ z : ℂ, ‖z‖∈Ioo J (2*J) → G z≤ENNReal.ofReal (B/J*(1+‖z‖*E))) :
    Real.pi*‖g 1-g 0‖≤A*(14*Real.pi+4*Real.pi*Real.log J) +
      B*(1/J+2*E)*(4*Real.pi*Real.log 2) :=
  norm_crossoverArcRestriction_trace_le_of_cauchy
    (integrable_crossoverWirtingerBar_inv_shift hg hgc 0)
    (integrable_crossoverWirtingerBar_inv_shift hg hgc 1)
    (integral_crossoverWirtingerBar_inv_difference hg hgc)
    hJ hA hB hE hF hDeriv hOutside hInterior hSupport hCollar

end NHBandPoisson
