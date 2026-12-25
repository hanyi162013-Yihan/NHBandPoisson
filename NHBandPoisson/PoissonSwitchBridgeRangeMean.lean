module

public import NHBandPoisson.PoissonSwitchBridgeKuiperLaw
public import NHBandPoisson.IntegrableFromTailBound

/-! The first moment of the bridge range is the sum of the means
of the two Rayleigh-distributed signed maxima. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem measure_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi_zero :
    (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ) (Ioi 0) = 1 := by
  apply (ENNReal.toReal_eq_one_iff _).mp
  rw [← measureReal_def,measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi (a:=0) le_rfl]
  simp

theorem ae_poissonSwitchBrownianBridgeUpperMaximumLaw_pos :
    ∀ᵐ x ∂(poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ), 0 < x := by
  rw [ae_iff]
  change (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ) (Ioi 0)ᶜ = 0
  rw [measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,
    measure_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi_zero,tsub_self]

theorem integrable_id_poissonSwitchBrownianBridgeUpperMaximumLaw :
    Integrable id (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ) :=
  integrable_of_nonnegative_tail_le _ measurable_id.aemeasurable
    (ae_poissonSwitchBrownianBridgeUpperMaximumLaw_pos.mono fun _ h ↦ h.le)
    integrable_switchBridgeGaussianKernel.integrableOn
    (fun _ ht ↦ (measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi ht.le).le)

theorem integral_id_poissonSwitchBrownianBridgeUpperMaximumLaw :
    (∫ x, x ∂(poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ)) =
      Real.sqrt (Real.pi*poissonSwitchVarianceRate/2)/2 := by
  have h := integrable_id_poissonSwitchBrownianBridgeUpperMaximumLaw.integral_eq_integral_meas_lt
    (ae_poissonSwitchBrownianBridgeUpperMaximumLaw_pos.mono fun _ h ↦ h.le)
  simp only [id_eq] at h
  rw [h]
  have hG : (fun t : ℝ ↦ switchBridgeGaussianKernel t) =
      fun t : ℝ ↦ Real.exp (-(2/poissonSwitchVarianceRate)*t^2) := by
    funext t
    unfold switchBridgeGaussianKernel
    congr 1
    ring
  calc
    _ = ∫ t in Ioi (0:ℝ), switchBridgeGaussianKernel t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      exact measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi ht.le
    _ = _ := by
      rw [hG,integral_gaussian_Ioi]
      congr 2
      field_simp [poissonSwitchVarianceRate_pos.ne']

private theorem integrable_switchBridgeExtremePair_projections :
    let Q := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
    Integrable Prod.fst Q ∧ Integrable Prod.snd Q := by
  intro Q
  let U := (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ)
  have hF : Q.map Prod.fst = U := congrArg ProbabilityMeasure.toMeasure
    poissonSwitchBrownianBridgeExtremePairLaw_map_fst
  have hS : Q.map Prod.snd = U := congrArg ProbabilityMeasure.toMeasure
    poissonSwitchBrownianBridgeExtremePairLaw_map_snd
  have hI := integrable_id_poissonSwitchBrownianBridgeUpperMaximumLaw
  have hFI : Integrable Prod.fst Q :=
    (integrable_map_measure measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hF.symm ▸ hI)
  have hSI : Integrable Prod.snd Q :=
    (integrable_map_measure measurable_id.aestronglyMeasurable measurable_snd.aemeasurable).mp
      (hS.symm ▸ hI)
  exact ⟨hFI,hSI⟩

theorem integrable_id_poissonSwitchBrownianBridgeRangeLaw :
    Integrable id (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ) := by
  obtain ⟨hFI,hSI⟩ := integrable_switchBridgeExtremePair_projections
  have hY : Measurable (fun p : ℝ × ℝ ↦ p.1+p.2) := measurable_fst.add measurable_snd
  exact (integrable_map_measure measurable_id.aestronglyMeasurable hY.aemeasurable).mpr (hFI.add hSI)

theorem integral_id_poissonSwitchBrownianBridgeRangeLaw :
    (∫ x, x ∂(poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)) =
      Real.sqrt (Real.pi*poissonSwitchVarianceRate/2) := by
  let Q := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  let U := (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ)
  let Y (p : ℝ × ℝ) := p.1+p.2
  have hF : Q.map Prod.fst = U := congrArg ProbabilityMeasure.toMeasure
    poissonSwitchBrownianBridgeExtremePairLaw_map_fst
  have hS : Q.map Prod.snd = U := congrArg ProbabilityMeasure.toMeasure
    poissonSwitchBrownianBridgeExtremePairLaw_map_snd
  obtain ⟨hFI,hSI⟩ := integrable_switchBridgeExtremePair_projections
  have hY : Measurable Y := measurable_fst.add measurable_snd
  change (∫ x, id x ∂Q.map Y) = _
  rw [integral_map hY.aemeasurable measurable_id.aestronglyMeasurable]
  change (∫ p, p.1+p.2 ∂Q) = _
  have hF' : (∫ p : ℝ × ℝ, p.1 ∂Q) = ∫ x, x ∂U := by
    rw [← hF]
    simpa only [id_eq] using (integral_map measurable_fst.aemeasurable
      (measurable_id.aestronglyMeasurable : AEStronglyMeasurable id (Q.map Prod.fst))).symm
  have hS' : (∫ p : ℝ × ℝ, p.2 ∂Q) = ∫ x, x ∂U := by
    rw [← hS]
    simpa only [id_eq] using (integral_map measurable_snd.aemeasurable
      (measurable_id.aestronglyMeasurable : AEStronglyMeasurable id (Q.map Prod.snd))).symm
  rw [integral_add hFI hSI,hF',hS',integral_id_poissonSwitchBrownianBridgeUpperMaximumLaw]
  ring

end NHBandPoisson.PlanarPoissonSample
