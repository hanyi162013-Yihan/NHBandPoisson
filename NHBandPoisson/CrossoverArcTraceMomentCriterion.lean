module

public import NHBandPoisson.CrossoverArcCauchyL2Removability

/-! Product-integrable Palm majorants give the two sample moment
conditions for Cauchy–Pompeiu across finitely many singularities. -/

@[expose] public noncomputable section

open MeasureTheory Complex Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem ae_integrable_of_crossoverArc_joint_majorant
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (ν : Measure Ω) (g : Ω→ℂ→E) {F : Ω × ℂ → ℝ≥0∞} (hF : Measurable F)
    (hM : (∫⁻ p,F p ∂(ν.prod (volume : Measure ℂ)))<∞)
    (hg : ∀ᵐ ω ∂ν,AEStronglyMeasurable (g ω) (volume : Measure ℂ) ∧
      ∀ᵐ z ∂(volume : Measure ℂ),ENNReal.ofReal ‖g ω z‖≤F (ω,z)) :
    ∀ᵐ ω ∂ν,Integrable (g ω) (volume : Measure ℂ) := by
  rw [lintegral_prod F hF.aemeasurable] at hM
  filter_upwards [ae_lt_top hF.lintegral_prod_right' hM.ne,hg] with ω hω hgω
  refine ⟨hgω.1,(hasFiniteIntegral_iff_norm (g ω)).mpr ?_⟩
  exact (lintegral_mono_ae hgω.2).trans_lt hω

theorem measurable_crossoverWirtingerBar_off_finite
    {g : ℂ→ℂ} {S : Set ℂ} (hS : S.Finite) (hg : ContDiffOn ℝ 1 g Sᶜ) :
    Measurable (crossoverWirtingerBar g) := by
  have hD := measurable_fderiv_crossoverCauchy_off_finite hS hg
  have hApply (v : ℂ) : Measurable (fun z ↦ fderiv ℝ g z v) :=
    (continuous_id.clm_apply (continuous_const (y:=v))).measurable.comp hD
  unfold crossoverWirtingerBar
  exact ((hApply 1).add (measurable_const.mul (hApply I))).div_const 2

theorem ae_crossoverArcTrace_memLp_and_integrable
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (g : Ω→ℂ→ℂ) (S : Ω→Set ℂ) {B D : Ω × ℂ → ℝ≥0∞}
    (hB : Measurable B) (hD : Measurable D)
    (hSquare : (∫⁻ p,B p ∂(ν.prod (volume : Measure ℂ)))<∞)
    (hVelocity : ∀ w∈({0,1} : Set ℂ),
      (∫⁻ p,ENNReal.ofReal ‖p.2-w‖⁻¹*D p ∂(ν.prod (volume : Measure ℂ)))<∞)
    (hg : ∀ᵐ ω ∂ν,(S ω).Finite ∧ ContDiffOn ℝ 1 (g ω) (S ω)ᶜ ∧
      ∀ᵐ z ∂(volume : Measure ℂ),ENNReal.ofReal (‖g ω z‖^2)≤B (ω,z) ∧
        ENNReal.ofReal ‖crossoverWirtingerBar (g ω) z‖≤D (ω,z)) :
    ∀ᵐ ω ∂ν,MemLp (g ω) 2 (volume : Measure ℂ) ∧
      Integrable (fun z : ℂ ↦ z⁻¹*crossoverWirtingerBar (g ω) z) ∧
      Integrable (fun z : ℂ ↦ (z-1)⁻¹*crossoverWirtingerBar (g ω) z) := by
  have hMeas : ∀ᵐ ω ∂ν,Measurable (g ω) := by
    filter_upwards [hg] with ω hω
    exact measurable_of_measurable_on_compl_finite (S ω) hω.1
      ((continuousOn_iff_continuous_domRestrict.mp hω.2.1.continuousOn).measurable)
  have hSquareInt := ae_integrable_of_crossoverArc_joint_majorant ν (fun ω z ↦ ‖g ω z‖^2) hB hSquare
    (by
      filter_upwards [hMeas,hg] with ω hm hω
      refine ⟨(hm.norm.pow_const 2).aestronglyMeasurable,hω.2.2.mono ?_⟩
      intro z hz
      simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖g ω z‖)] using hz.1)
  have hVelocityInt (w : ℂ) (hw : w∈({0,1} : Set ℂ)) : ∀ᵐ ω ∂ν,
      Integrable (fun z : ℂ ↦ (z-w)⁻¹*crossoverWirtingerBar (g ω) z) := by
    have hK : Measurable (fun p : Ω × ℂ ↦ ENNReal.ofReal ‖p.2-w‖⁻¹) :=
      ((measurable_snd.sub measurable_const).norm.inv).ennreal_ofReal
    apply ae_integrable_of_crossoverArc_joint_majorant ν _ (hK.mul hD) (hVelocity w hw)
    filter_upwards [hg] with ω hω
    have hm := measurable_crossoverWirtingerBar_off_finite hω.1 hω.2.1
    refine ⟨(((measurable_id.sub measurable_const).inv).mul hm).aestronglyMeasurable,
      hω.2.2.mono ?_⟩
    intro z hz
    rw [norm_mul,norm_inv,ENNReal.ofReal_mul (by positivity : 0≤‖z-w‖⁻¹)]
    change _≤ENNReal.ofReal ‖z-w‖⁻¹*D (ω,z)
    exact mul_le_mul' le_rfl hz.2
  filter_upwards [hMeas,hSquareInt,hVelocityInt 0 (by simp),hVelocityInt 1 (by simp)] with ω hm h₂ h₀ h₁
  exact ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr h₂,
    by simpa only [sub_zero] using h₀,h₁⟩

theorem ae_integral_crossoverArcTrace_difference_of_moments
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (g : Ω→ℂ→ℂ) (S : Ω→Set ℂ) {B D : Ω × ℂ → ℝ≥0∞}
    (hB : Measurable B) (hD : Measurable D)
    (hSquare : (∫⁻ p,B p ∂(ν.prod (volume : Measure ℂ)))<∞)
    (hVelocity : ∀ w∈({0,1} : Set ℂ),
      (∫⁻ p,ENNReal.ofReal ‖p.2-w‖⁻¹*D p ∂(ν.prod (volume : Measure ℂ)))<∞)
    (hg : ∀ᵐ ω ∂ν,(S ω).Finite ∧ ContDiffOn ℝ 1 (g ω) (S ω)ᶜ ∧
      ∀ᵐ z ∂(volume : Measure ℂ),ENNReal.ofReal (‖g ω z‖^2)≤B (ω,z) ∧
        ENNReal.ofReal ‖crossoverWirtingerBar (g ω) z‖≤D (ω,z))
    (hCompact : ∀ᵐ ω ∂ν,HasCompactSupport (g ω) ∧ (0:ℂ)∉S ω ∧ (1:ℂ)∉S ω) :
    ∀ᵐ ω ∂ν,(∫ z : ℂ,(z⁻¹-(z-1)⁻¹)*crossoverWirtingerBar (g ω) z)=
      (Real.pi:ℂ)*(g ω 1-g ω 0) := by
  filter_upwards [hg,hCompact,ae_crossoverArcTrace_memLp_and_integrable ν g S hB hD hSquare hVelocity hg]
    with ω hω hc hI
  exact integral_crossoverWirtingerBar_inv_difference_off_finite_L2
    hω.1 hω.2.1 hc.1 hI.1 hc.2.1 hc.2.2 hI.2.1 hI.2.2

end NHBandPoisson
