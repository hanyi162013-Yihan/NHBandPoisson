module

public import NHBandPoisson.GinibreRetainedSchurSourceReduction
public import NHBandPoisson.GinibrePhysicalSchurWeight

/-! Integrating the triangular source comparison over the retained
reference law adds the positive-grade and the scalar flat errors. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k l : ℕ}
local notation "X" => (GinibreHermitianComponent (k+1) → RingIncrements (l+1))
local notation "F" => Fin (k+1)
local notation "B" => FlagLowerEntry (k+1)

theorem measurable_ginibreRingPhysicalSchurTriangularWeight (x : X) (a : ℂ) (z : F → ℂ) (W : ℝ) :
    Measurable (ginibreRingPhysicalSchurTriangularWeight x a z W) := by
  have hT : Measurable (schurFlagUpperOfSpectral (fun i ↦ z i-a)) :=
    continuous_schurFlagUpperOfSpectral.measurable.comp (measurable_const.prodMk measurable_id)
  have hC : Measurable (fun t : B → ℂ ↦ (x,schurFlagUpperOfSpectral (fun i ↦ z i-a) t)) :=
    measurable_const.prodMk hT
  have h₁ := measurable_ginibreRingPhysicalSchurCost.comp hC
  have h₂ := (measurable_ginibreRingPhysicalSchurMixedError a).comp hC
  exact Real.measurable_exp.comp (((h₁.const_mul W).add (h₂.const_mul W)).neg)

theorem integrable_ginibreRingPhysicalSchurTriangularWeight (x : X) (a : ℂ) (z : F → ℂ) {W : ℝ}
    (hW : 0<W) (hZ : ginibreRingPhysicalGradeZeroIntegral a x z W≠⊤) :
    Integrable (ginibreRingPhysicalSchurTriangularWeight x a z W) := by
  let e := ginibreRingPhysicalSchurTriangularWeight x a z W
  let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card B)
  have hc : 0<c := by unfold c; positivity
  have hZN : ENNReal.ofReal c*(∫⁻ t, ENNReal.ofReal (e t))≠⊤ := by
    unfold c
    rw [ENNReal.ofReal_pow (by positivity)]
    exact hZ
  refine ⟨(measurable_ginibreRingPhysicalSchurTriangularWeight x a z W).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  change (∫⁻ t, ENNReal.ofReal ‖e t‖)<⊤
  have hNonneg (t : B → ℂ) : 0≤e t := Real.exp_nonneg _
  simp_rw [Real.norm_of_nonneg (hNonneg _)]
  apply lt_top_iff_ne_top.mpr
  intro h
  exact hZN (by rw [h,ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr hc).ne')])

set_option maxHeartbeats 3000000 in
theorem lintegral_ginibreRetainedSchurSourceError_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X₀ : Ω → X) (hX : Measurable X₀)
    (a : ℂ) (z : F → ℂ) {W : ℝ} (hW : 0<W) (s : Ω → ℂ) (hs : Measurable s)
    (G : Ω → (B → ℂ) → ℂ) (hG : ∀ᵐ x ∂μ, Measurable (G x))
    (hZ : ∀ᵐ x ∂μ, ginibreRingPhysicalGradeZeroIntegral a (X₀ x) z W≠⊤) (r : ℂ) :
    let c := ((l+1:ℝ)*W/Real.pi)^(Fintype.card B)
    let e (x : Ω) := ginibreRingPhysicalSchurTriangularWeight (X₀ x) a z W
    let Z (x : Ω) := ((ginibreRingPhysicalGradeZeroIntegral a (X₀ x) z W).toReal:ℂ)
    (∫⁻ x, ENNReal.ofReal ‖(c:ℂ)*(∫ t, (e x t:ℂ)*G x t)-r‖ ∂μ)≤
      (∫⁻ x, ENNReal.ofReal c*(∫⁻ t, ENNReal.ofReal (e x t*‖G x t-s x‖)) ∂μ)+
      (∫⁻ x, ENNReal.ofReal ‖Z x*s x-r‖ ∂μ) := by
  intro c e Z
  let f x := ENNReal.ofReal c*(∫⁻ t, ENNReal.ofReal (e x t*‖G x t-s x‖))
  let g x := ENNReal.ofReal ‖Z x*s x-r‖
  have hc : 0<c := by unfold c; positivity
  have hZ' : Measurable Z := Complex.continuous_ofReal.measurable.comp
    (((measurable_ginibreRingPhysicalGradeZeroIntegral a z W).comp hX).ennreal_toReal)
  have hg : Measurable g := ((hZ'.mul hs).sub_const r).norm.ennreal_ofReal
  rw [← lintegral_add_right f hg]
  apply lintegral_mono_ae
  filter_upwards [hG,hZ] with x hm hFin
  by_cases h : (∫⁻ t, ENNReal.ofReal (e x t*‖G x t-s x‖))=⊤
  · simp [f,h,ENNReal.mul_top (by exact (ENNReal.ofReal_pos.mpr hc).ne')]
  have he : Integrable (e x) := integrable_ginibreRingPhysicalSchurTriangularWeight _ a z hW hFin
  have he' : Measurable (fun t ↦ (e x t:ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_ginibreRingPhysicalSchurTriangularWeight _ a z W)
  have hDiff : Integrable (fun t ↦ (e x t:ℂ)*(G x t-s x)) := by
    refine ⟨(he'.mul (hm.sub_const _)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hNonneg (t : B → ℂ) : 0≤e x t := Real.exp_nonneg _
    simp_rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hNonneg _)]
    exact lt_top_iff_ne_top.mpr h
  have hIn : Integrable (fun t ↦ (e x t:ℂ)*G x t) := by
    convert hDiff.add ((he.ofReal (𝕜:=ℂ)).mul_const (s x)) using 1
    ext t
    change (e x t:ℂ)*G x t=(e x t:ℂ)*(G x t-s x)+(e x t:ℂ)*s x
    rw [mul_sub,sub_add_cancel]
  have hSource := ginibreRetainedSchurSourceReduction (X₀ x) a z hW (s x) (G x) he hIn
  let q := (c:ℂ)*(∫ t, (e x t:ℂ)*G x t)
  have hTri : ENNReal.ofReal ‖q-r‖≤ENNReal.ofReal ‖q-Z x*s x‖+g x := by
    unfold g
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [sub_add_sub_cancel] using norm_add_le (q-Z x*s x) (Z x*s x-r)
  exact hTri.trans (add_le_add hSource le_rfl)

end NHBandPoisson
