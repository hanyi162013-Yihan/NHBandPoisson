module

public import NHBandPoisson.CrossoverArcRestrictionSmooth
public import NHBandPoisson.CrossoverCauchyPompeiuOffFinite

/-! The arc estimate needs bounds on expectations of the cofactor
terms. Tonelli's theorem places those expectations inside the
Cauchy–Pompeiu estimate. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_norm_crossoverArcRestriction_trace_le
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SFinite ν]
    (g : Ω→ℂ→ℂ) (S : Ω→Set ℂ) {F G : Ω × ℂ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {J A B E : ℝ} (hJ : 2≤J) (hA : 0≤A) (hB : 0≤B) (hE : 0≤E)
    (hSample : ∀ᵐ ω ∂ν, (S ω).Finite ∧ (0:ℂ)∉S ω ∧ (1:ℂ)∉S ω ∧
      ContDiffOn ℝ 1 (g ω) (S ω)ᶜ ∧ HasCompactSupport (g ω) ∧
      Integrable (fun z : ℂ ↦ ‖z‖⁻¹*‖fderiv ℝ (g ω) z‖) ∧
      Integrable (fun z : ℂ ↦ ‖z-1‖⁻¹*‖fderiv ℝ (g ω) z‖) ∧
      (∀ z∉ball (0:ℂ) (2*J), crossoverWirtingerBar (g ω) z=0) ∧
      (∀ᵐ z ∂(volume : Measure ℂ).restrict (ball (0:ℂ) (2*J)),
        ENNReal.ofReal ‖crossoverWirtingerBar (g ω) z‖≤F (ω,z)+G (ω,z)))
    (hInterior : ∀ z∈ball (0:ℂ) (2*J), (∫⁻ ω,F (ω,z) ∂ν)≤ENNReal.ofReal A)
    (hSupport : ∀ z : ℂ, ‖z‖≤J → (∫⁻ ω,G (ω,z) ∂ν)=0)
    (hCollar : ∀ z : ℂ, ‖z‖∈Ioo J (2*J) →
      (∫⁻ ω,G (ω,z) ∂ν)≤ENNReal.ofReal (B/J*(1+‖z‖*E))) :
    (∫⁻ ω,ENNReal.ofReal (Real.pi*‖g ω 1-g ω 0‖) ∂ν) ≤
      ENNReal.ofReal (A*(14*Real.pi+4*Real.pi*Real.log J) +
        B*(1/J+2*E)*(4*Real.pi*Real.log 2)) := by
  let D := ball (0:ℂ) (2*J)
  let K (z : ℂ) := ENNReal.ofReal (crossoverArcRestrictionKernel z)
  let A₀ (z : ℂ) := ∫⁻ ω,F (ω,z) ∂ν
  let B₀ (z : ℂ) := ∫⁻ ω,G (ω,z) ∂ν
  have hK : Measurable K := ENNReal.measurable_ofReal.comp measurable_crossoverArcRestrictionKernel
  have hAf : Measurable A₀ := hF.lintegral_prod_left'
  have hFG : Measurable (fun p : Ω × ℂ ↦ K p.2*(F p+G p)) :=
    (hK.comp measurable_snd).mul (hF.add hG)
  calc
    _ ≤ ∫⁻ ω,(∫⁻ z in D,K z*(F (ω,z)+G (ω,z))) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hSample] with ω hω
      obtain ⟨hS,h0,h1,hg,hgc,hI₀,hI₁,hOutside,hDeriv⟩ := hω
      have hI₀' : Integrable (fun z : ℂ ↦ ‖z-0‖⁻¹*‖fderiv ℝ (g ω) z‖) := by
        simpa only [sub_zero] using hI₀
      exact ofReal_norm_crossoverArcRestriction_le_kernel
        (integrable_crossoverWirtingerBar_inv_shift_of_derivative hS hg 0 hI₀')
        (integrable_crossoverWirtingerBar_inv_shift_of_derivative hS hg 1 hI₁)
        (integral_crossoverWirtingerBar_inv_difference_off_finite hS hg hgc h0 h1 hI₀ hI₁)
        hDeriv hOutside
    _ = ∫⁻ z in D,K z*(A₀ z+B₀ z) := by
      rw [lintegral_lintegral_swap hFG.aemeasurable]
      apply lintegral_congr
      intro z
      have hFz : Measurable (fun ω ↦ F (ω,z)) := hF.comp (measurable_id.prodMk measurable_const)
      have hGz : Measurable (fun ω ↦ G (ω,z)) := hG.comp (measurable_id.prodMk measurable_const)
      have hSum : Measurable (fun ω ↦ F (ω,z)+G (ω,z)) := hFz.add hGz
      rw [lintegral_const_mul _ hSum,lintegral_add_left hFz]
    _ ≤ _ := lintegral_crossoverArcRestrictionKernel_cutoff_terms hJ hA hB hE hAf
      hInterior hSupport hCollar

end NHBandPoisson
