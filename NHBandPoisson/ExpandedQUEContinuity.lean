module

public import NHBandPoisson.RingWindowEigenpairKernelLaw

/-! A spectral disintegration with continuous conditional laws upgrades uniform
moment bounds on almost all fibres to bounds at each interior energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace NHBandPoisson

variable {X : Type*} [MeasurableSpace X] {K : Kernel ℂ X} [IsMarkovKernel K]

theorem expandedQUE_lowerSemicontinuous
    (hK : ∀ z : ℂ, Tendsto (fun w ↦ tvDist (K w) (K z)) (𝓝 z) (𝓝 0))
    (f : X → ℝ≥0∞) : LowerSemicontinuous (fun z ↦ ∫⁻ x, f x ∂K z) := by
  have hc (S : Set X) (hS : MeasurableSet S) : Continuous (fun z ↦ K z S) := by
    have hr : Continuous (fun z ↦ (K z).real S) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun w ↦ tvDist (K w) (K z) / 2) (fun _ ↦ norm_nonneg _) ?_ ?_
      · intro w
        rw [Real.norm_eq_abs]
        exact abs_probReal_sub_le_half_tvDist _ _ hS
      · simpa only [zero_div] using (hK z).div_const 2
    simpa only [Function.comp_def,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
      using ENNReal.continuous_ofReal.comp hr
  simp_rw [lintegral_eq_nnreal]
  apply lowerSemicontinuous_iSup
  intro φ
  apply lowerSemicontinuous_iSup
  intro _
  apply Continuous.lowerSemicontinuous
  simp_rw [SimpleFunc.map_lintegral]
  apply continuous_finsetSum
  intro a _
  exact (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
    (hc _ (φ.measurableSet_preimage _))

theorem expandedQUE_pointwise_of_window {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : ∀ z r, 0<r → 0<μ (ball z r))
    (hK : ∀ z : ℂ, Tendsto (fun w ↦ tvDist (K w) (K z)) (𝓝 z) (𝓝 0))
    {δ δ' : ℝ} (hδ : δ < δ') (f : X → ℝ≥0∞) (hf : Measurable f)
    {C : ℝ≥0∞} (h : ∀ B : Set ℂ, MeasurableSet B → B ⊆ bulk δ →
      (∫⁻ p, B.indicator (fun _ ↦ f p.2) p.1 ∂μ ⊗ₘ K) ≤ C * μ B)
    {z : ℂ} (hz : z ∈ bulk δ') : (∫⁻ x, f x ∂K z) ≤ C := by
  by_contra! hlt
  obtain ⟨D,hCD,hD⟩ := exists_between hlt
  let S := {w : ℂ | ‖w‖^2 < 1-δ} ∩ {w | D < ∫⁻ x, f x ∂K w}
  have hS : IsOpen S := (isOpen_lt (continuous_norm.pow 2) continuous_const).inter
    ((expandedQUE_lowerSemicontinuous hK f).isOpen_preimage D)
  have hz' : z ∈ S := ⟨lt_of_le_of_lt (show ‖z‖^2 ≤ 1-δ' from hz) (sub_lt_sub_left hδ _),hD⟩
  obtain ⟨r,hr,hB⟩ := isOpen_iff.mp hS z hz'
  let B := ball z r
  have hBm : MeasurableSet B := measurableSet_ball
  have hF : Measurable (fun p : ℂ × X ↦ B.indicator (fun _ ↦ f p.2) p.1) :=
    (hf.comp measurable_snd).indicator (measurable_fst hBm)
  have hUp := h B hBm (fun w hw ↦ (show ‖w‖^2 < 1-δ from (hB hw).1).le)
  rw [Measure.lintegral_compProd hF] at hUp
  apply (ENNReal.mul_lt_mul_left (hμ z r hr).ne' (measure_ne_top μ B) hCD).not_ge
  refine le_trans ?_ hUp
  rw [← lintegral_indicator_const hBm]
  apply lintegral_mono
  intro w
  by_cases hw : w ∈ B
  · simp only [indicator_of_mem hw]
    exact (show D < ∫⁻ x, f x ∂K w from (hB hw).2).le
  · rw [indicator_of_notMem hw]
    exact zero_le


theorem expandedQUE_eLpNorm_of_palm {μ : Measure ℂ} [IsFiniteMeasure μ]
    (hμ : ∀ z r, 0<r → 0<μ (ball z r))
    (hK : ∀ z : ℂ, Tendsto (fun w ↦ tvDist (K w) (K z)) (𝓝 z) (𝓝 0))
    {δ δ' : ℝ} (hδ : δ < δ') (f : X → ℝ) (hf : Measurable f)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    (Q : ℂ → Measure (ℂ × X)) (d : ℂ → ℝ≥0∞)
    (hD : ∀ B : Set ℂ, MeasurableSet B → B ⊆ bulk δ →
      ∀ g : ℂ × X → ℝ≥0∞, Measurable g →
        (∫⁻ x, B.indicator (fun _ ↦ g x) x.1 ∂μ ⊗ₘ K) =
          ∫⁻ w in B, d w * (∫⁻ x, g x ∂Q w))
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (h : ∀ z ∈ bulk δ, IsProbabilityMeasure (Q z) ∧
      eLpNorm (fun x ↦ f x.2) p (Q z) ≤ C)
    {z : ℂ} (hz : z ∈ bulk δ') : eLpNorm f p (K z) ≤ C := by
  let F (x : X) := ‖f x‖ₑ^p.toReal
  have hF : Measurable F := hf.enorm.pow_const _
  have hp₀ : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hm (ν : Measure (ℂ × X)) :
      (∫⁻ x, F x.2 ∂ν) = eLpNorm (fun x ↦ f x.2) p ν ^ p.toReal := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp'
      (show Measurable (fun x : ℂ × X ↦ f x.2) from hf.comp measurable_snd).aestronglyMeasurable, ← ENNReal.rpow_mul,
      one_div,inv_mul_cancel₀ hp₀.ne',ENNReal.rpow_one]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hp' hf.aestronglyMeasurable]
  have hPow : (C ^ p.toReal) ^ (1 / p.toReal) = C := by
    rw [← ENNReal.rpow_mul,one_div,mul_inv_cancel₀ hp₀.ne',ENNReal.rpow_one]
  refine le_trans (b := (C ^ p.toReal) ^ (1 / p.toReal))
    (ENNReal.rpow_le_rpow ?_ (by positivity)) hPow.le
  refine expandedQUE_pointwise_of_window hμ hK hδ F hF ?_ hz
  intro B hB hBulk
  have hMass : μ B = ∫⁻ w in B, d w := by
    have h₁ := hD B hB hBulk (fun _ ↦ 1) measurable_const
    rw [Measure.lintegral_compProd (show Measurable (fun p : ℂ × X ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) from measurable_const.indicator (measurable_fst hB))] at h₁
    simp only [lintegral_const,measure_univ,mul_one] at h₁
    rw [lintegral_indicator_const hB,one_mul] at h₁
    refine h₁.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem hB] with w hw
    let _ := (h w (hBulk hw)).1
    simp
  rw [hD B hB hBulk (fun x ↦ F x.2) (hF.comp measurable_snd),hMass,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp₀.le hC)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hB] with w hw
  rw [hm, mul_comm (C ^ _)]
  exact mul_le_mul_right (ENNReal.rpow_le_rpow (h w (hBulk hw)).2 hp₀.le) _

end NHBandPoisson
