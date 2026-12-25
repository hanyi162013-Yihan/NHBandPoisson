module

public import NHBandPoisson.OpenChainPoissonLimit
public import NHBandPoisson.PlanarVagueTranslation
public import NHBandPoisson.ContinuousObservationSlutsky
public import NHBandPoisson.SphereDirectionalLog

/-! A scalar Gaussian trace shift with vanishing unfolded variance
does not change a weak limit of spectral configurations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Metric Set
open scoped Topology NNReal BigOperators Matrix

namespace NHBandPoisson

theorem PlanarVagueMeasure.continuous_translate_joint :
    Continuous (fun p : PlanarVagueMeasure × ℂ ↦ PlanarVagueMeasure.translate p.2 p.1) := by
  apply continuous_iff_seqContinuous.mpr
  intro p q hp
  exact PlanarVagueMeasure.tendsto_translate (continuous_snd.continuousAt.tendsto.comp hp)
    (continuous_fst.continuousAt.tendsto.comp hp)

@[simp] theorem PlanarVagueMeasure.translate_zero (p : PlanarVagueMeasure) :
    PlanarVagueMeasure.translate 0 p = p := by
  apply PlanarVagueMeasure.ext_measure
  change p.measure.map (fun z : ℂ ↦ z-0) = p.measure
  rw [show (fun z : ℂ ↦ z-0) = id from funext sub_zero, Measure.map_id]

theorem translate_scaledSpectralConfiguration_addScalar {W L : ℕ}
    (s : ℝ) (z t : ℂ) (A : BandMatrix W L) :
    PlanarVagueMeasure.translate ((s:ℂ)*t) (PlanarVagueMeasure.ofFinite
      (fun j ↦ (s:ℂ)*(orderedEigenvalues (addScalarMatrix (t,A)) j-z))) =
        PlanarVagueMeasure.ofFinite (fun j ↦ (s:ℂ)*(orderedEigenvalues A j-z)) := by
  rw [PlanarVagueMeasure.translate_ofFinite]
  apply PlanarVagueMeasure.ext_measure
  change (∑ j, Measure.dirac ((s:ℂ)*(orderedEigenvalues (A+t • 1) j-z)-(s:ℂ)*t)) =
    ∑ j, Measure.dirac ((s:ℂ)*(orderedEigenvalues A j-z))
  have h := sum_orderedEigenvalues_add_scalar A t
    (fun w ↦ Measure.dirac ((s:ℂ)*(w-z)-(s:ℂ)*t))
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 1
  ring

theorem tendsto_measureReal_scaled_circularGaussian_outside_nhds
    (σ : ℕ → ℝ≥0) (s : ℕ → ℝ)
    (hSmall : Tendsto (fun n ↦ (s n)^2*(σ n:ℝ)) atTop (𝓝 0))
    {V : Set ℂ} (hV : V ∈ 𝓝 (0:ℂ)) :
    Tendsto (fun n ↦ (circularGaussian (σ n)).real {t | (s n:ℂ)*t ∉ V}) atTop (𝓝 0) := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hV
  have hLim : Tendsto (fun n ↦ 2*((s n)^2*(σ n:ℝ))/ε^2) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using (hSmall.const_mul 2).div_const (ε^2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hLim
  let γ := circularGaussian (σ n)
  let f (t : ℂ) := ‖(s n:ℂ)*t‖^2
  have hNorm : f = (fun t : ℂ ↦ (s n)^2*‖t‖^2) := by
    funext t
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  have hI : Integrable f γ := by
    rw [hNorm]
    exact (integrable_norm_sq_circularGaussian (σ n)).const_mul _
  have hM := mul_meas_ge_le_integral_of_nonneg (μ := γ)
    (ae_of_all _ fun t ↦ sq_nonneg ‖(s n:ℂ)*t‖) hI (ε^2)
  have hInt : (∫ t,f t ∂γ) = 2*((s n)^2*(σ n:ℝ)) := by
    rw [hNorm,integral_const_mul,integral_norm_sq_circularGaussian]
    ring
  have hTail : {t : ℂ | (s n:ℂ)*t ∉ V} ⊆ {t | ε^2 ≤ f t} := by
    intro t ht
    have hDist : ε ≤ ‖(s n:ℂ)*t‖ := by
      apply le_of_not_gt
      intro h
      exact ht (hBall (by simpa only [mem_ball,dist_zero_right] using h))
    exact pow_le_pow_left₀ hε.le hDist 2
  apply (measureReal_mono hTail).trans
  apply (le_div_iff₀ (sq_pos_of_ne_zero hε.ne')).mpr
  rw [mul_comm,← hInt]
  exact hM

set_option maxHeartbeats 4200000 in
theorem tendsto_scaledBandSpectralPointProcessLaw_remove_smallTraceShift
    (W L : ℕ → ℕ) (M : ∀ n, Measure (BandMatrix (W n) (L n)))
    [∀ n, IsProbabilityMeasure (M n)] (σ : ℕ → ℝ≥0) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hSmall : Tendsto (fun n ↦ (s n)^2*(σ n:ℝ)) atTop (𝓝 0))
    {Q : ProbabilityMeasure PlanarVagueMeasure}
    (hWeak : Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (((circularGaussian (σ n)).prod (M n)).map addScalarMatrix) (s n) (z n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw (M n) (s n) (z n)) atTop (𝓝 Q) := by
  let Ω (n : ℕ) := ℂ × BandMatrix (W n) (L n)
  let μ (n : ℕ) : Measure (Ω n) := (circularGaussian (σ n)).prod (M n)
  let A (n : ℕ) (B : BandMatrix (W n) (L n)) :=
    PlanarVagueMeasure.ofFinite (fun j ↦ (s n:ℂ)*(orderedEigenvalues B j-z n))
  let G (n : ℕ) (p : Ω n) := A n (addScalarMatrix p)
  let D (n : ℕ) (p : Ω n) := (s n:ℂ)*p.1
  have hA (n : ℕ) : Measurable (A n) := PlanarVagueMeasure.continuous_ofFinite.measurable.comp
    (measurable_pi_iff.mpr fun j ↦
      (measurable_orderedEigenvalues.eval (a := j)).sub_const (z n) |>.const_mul (s n:ℂ))
  have hShift (n : ℕ) : Measurable (addScalarMatrix (W := W n) (ℓ := L n)) :=
    (continuous_addScalarMatrix (W n) (L n)).measurable
  have hG (n : ℕ) : Measurable (G n) := (hA n).comp (hShift n)
  have hD (n : ℕ) : Measurable (D n) := measurable_fst.const_mul (s n:ℂ)
  have hGWeak : Tendsto (fun n ↦ observationLaw (μ n) (hG n)) atTop (𝓝 Q) := by
    refine hWeak.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map (hA n) (hShift n)
  have hClose : ∀ V ∈ 𝓝 (0:ℂ), Tendsto (fun n ↦ (μ n).real {p | D n p ∉ V}) atTop (𝓝 0) := by
    intro V hV
    obtain ⟨ε,hε,hE⟩ := Metric.mem_nhds_iff.mp hV
    let U := ball (0:ℂ) ε
    have hU : MeasurableSet U := measurableSet_ball
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (tendsto_measureReal_scaled_circularGaussian_outside_nhds σ s hSmall (ball_mem_nhds _ hε))
    let B := {t : ℂ | (s n:ℂ)*t ∉ U}
    have hB : MeasurableSet B := (measurable_id.const_mul (s n:ℂ)) hU.compl
    have hMarginal : (μ n).map Prod.fst = circularGaussian (σ n) := by
      simp only [μ,Measure.map_fst_prod,measure_univ,one_smul]
    have hMap : (μ n).real (Prod.fst ⁻¹' B) = (circularGaussian (σ n)).real B := by
      rw [← hMarginal, map_measureReal_apply measurable_fst hB]
    have hSub : {p : Ω n | D n p ∉ V} ⊆ Prod.fst ⁻¹' B := by
      intro p hp
      exact fun hu ↦ hp (hE hu)
    exact (measureReal_mono hSub).trans_eq hMap
  have hT := tendsto_continuousObservation_of_concentrating_second μ hG hD 0 hGWeak hClose
    PlanarVagueMeasure.continuous_translate_joint PlanarVagueMeasure.translate_zero
  refine hT.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  change (μ n).map (fun p ↦ PlanarVagueMeasure.translate (D n p) (G n p)) = (M n).map (A n)
  have hP : (fun p : Ω n ↦ PlanarVagueMeasure.translate (D n p) (G n p)) = A n ∘ Prod.snd := by
    funext p
    exact translate_scaledSpectralConfiguration_addScalar (s n) (z n) p.1 p.2
  rw [hP, ← Measure.map_map (hA n) measurable_snd]
  simp only [μ, Measure.map_snd_prod,measure_univ,one_smul]

end NHBandPoisson

