module

public import NHBandPoisson.CrossoverBulkOrbitalCutoffError
public import NHBandPoisson.CrossoverBulkHardAngularFullRadialSchur
public import NHBandPoisson.CrossoverSchurRadialCutoffError

/-! Uniform Schur moments on the full radial reference and decay on
its exterior transfer an orbital limit from the radial tube. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem eventually_integrable_and_tendsto_orbital_of_radial_sector
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)]
    (μ₀ μ₁ : ∀ n,Measure (Ω n))
    (f : ∀ n,Ω n→ℂ) (hf : ∀ n,Measurable (f n))
    (w t : ∀ n,Ω n→ℝ≥0∞) (hw : ∀ n,Measurable (w n)) (ht : ∀ n,Measurable (t n))
    (hDom : ∀ᶠ n in atTop,∀ᵐ x ∂(μ₀ n+μ₁ n),‖f n x‖ₑ≤w n x*t n x)
    {K H : ℝ≥0∞} (hK : K≠⊤) (hH : H≠⊤)
    (E : ℕ→ℝ≥0∞) (hE : Tendsto E atTop (𝓝 0))
    (hMom : ∀ᶠ n in atTop,(∫⁻ x,(w n x)^2 ∂(μ₀ n+μ₁ n))≤K ∧
      (∫⁻ x,(t n x)^2 ∂(μ₀ n+μ₁ n))≤H ∧ (∫⁻ x,(t n x)^2 ∂μ₁ n)≤E n)
    {c : ℂ} (hLim : Tendsto (fun n ↦ ∫ x,f n x ∂μ₀ n) atTop (𝓝 c)) :
    (∀ᶠ n in atTop,Integrable (f n) (μ₀ n+μ₁ n)) ∧
      Tendsto (fun n ↦ ∫ x,f n x ∂(μ₀ n+μ₁ n)) atTop (𝓝 c) := by
  have hK₁ : K^(1/2:ℝ)≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK
  have hH₁ : H^(1/2:ℝ)≠⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH
  have hInt : ∀ᶠ n in atTop,Integrable (f n) (μ₀ n+μ₁ n) := by
    filter_upwards [hMom,hDom] with n hn hd
    refine ⟨(hf n).aestronglyMeasurable,?_⟩
    exact ((lintegral_mono_ae hd).trans
      (lintegral_mul_le_of_square_bounds _ (hw n) (ht n) hn.1 hn.2.1)).trans_lt
        (ENNReal.mul_ne_top hK₁ hH₁).lt_top
  have hError : ∀ᶠ n in atTop,‖(∫ x,f n x ∂(μ₀ n+μ₁ n))-(∫ x,f n x ∂μ₀ n)‖ₑ≤
      K^(1/2:ℝ)*(E n)^(1/2:ℝ) := by
    filter_upwards [hInt,hMom,hDom] with n hi hm hd
    have h₀ : μ₀ n≤μ₀ n+μ₁ n := le_add_of_nonneg_right bot_le
    have h₁ : μ₁ n≤μ₀ n+μ₁ n := le_add_of_nonneg_left bot_le
    rw [integral_add_measure (hi.mono_measure h₀) (hi.mono_measure h₁),add_sub_cancel_left]
    have hw₁ : (∫⁻ x,(w n x)^2 ∂μ₁ n)≤K := (lintegral_mono' h₁ le_rfl).trans hm.1
    exact (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono_ae (ae_mono h₁ hd)).trans
      (lintegral_mul_le_of_square_bounds _ (hw n) (ht n) hw₁ hm.2.2))
  have hSmall : Tendsto (fun n ↦ K^(1/2:ℝ)*(E n)^(1/2:ℝ)) atTop (𝓝 0) := by
    have hq := hE.ennrpow_const (1/2:ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at hq
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hq (Or.inr hK₁)
  refine ⟨hInt,Metric.tendsto_nhds.mpr (fun e he ↦ ?_)⟩
  filter_upwards [hError,hSmall.eventually_le_const (ENNReal.ofReal_pos.mpr (half_pos he)),
    Metric.tendsto_nhds.mp hLim _ (half_pos he)] with n hEn hs hLn
  have hB := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hEn.trans hs)
  rw [toReal_enorm,ENNReal.toReal_ofReal (half_pos he).le,← dist_eq_norm] at hB
  have hT := dist_triangle (∫ x,f n x ∂(μ₀ n+μ₁ n)) (∫ x,f n x ∂μ₀ n) c
  linarith

theorem crossoverBulkHardCanonicalSchurSectorReference_add_compl
    (k l W : ℕ) (q t ε b : ℝ) (ht : 0<t)
    (ζ : ComplexUnitary (Fin (k+1))→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (Z : (Fin (l+1)→ComplexUnitary (Fin (k+1)))→Fin (l+1)×(Fin (k+1)×Fin (k+1))→ℝ)
    {D : Set (Fin (l+1)→Matrix (Fin (k+1)) (Fin (k+1)) ℂ)} (hD : MeasurableSet D) :
    crossoverBulkHardCanonicalSchurSectorReference k l W q t ε b ζ Z D+
      crossoverBulkHardCanonicalSchurSectorReference k l W q t ε b ζ Z Dᶜ=
        crossoverBulkHardCanonicalSchurSectorReference k l W q t ε b ζ Z univ := by
  let μ := (ginibreFrameNormalizedTrueTangentMeasure k l W q).restrict (ginibreFrameClippingBox ε)
  let ν := Measure.pi (fun _ : Fin (l+1) ↦ ginibreScaledWishartLaw (W:ℝ) W (k+1))
  let ω := ginibreSpectralHeatBridge (k+1) t l
  let ω₀ := ω.withDensity (crossoverBulkHardAngularLikelihood b t W q ζ Z)
  let : IsProbabilityMeasure ω := isProbabilityMeasure_ginibreSpectralHeatBridge _ ht _
  let : SFinite ω₀ := Measure.withDensity.instSFinite
  let : IsProbabilityMeasure (ginibreScaledWishartLaw (W:ℝ) W (k+1)) :=
    isProbabilityMeasure_ginibreScaledWishartLaw_self _ _
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let : IsFiniteMeasure μ := ⟨((Measure.restrict_le_self _).trans
    (ginibreFrameNormalizedTrueTangentMeasure_univ_le_one k l W q)).trans_lt ENNReal.one_lt_top⟩
  change μ.prod ((ν.restrict D).prod ω₀)+μ.prod ((ν.restrict Dᶜ).prod ω₀)=
    μ.prod ((ν.restrict univ).prod ω₀)
  rw [← Measure.prod_add,← Measure.add_prod,Measure.restrict_add_restrict_compl hD,Measure.restrict_univ]

end NHBandPoisson
