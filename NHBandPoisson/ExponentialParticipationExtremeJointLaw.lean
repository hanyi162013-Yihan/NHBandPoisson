module

public import NHBandPoisson.ParticipationTailTruncation
public import NHBandPoisson.RealAndPointProcessWeakConvergence
public import NHBandPoisson.LocallyFiniteVagueSecondCountable
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! For an exponential sample, the centered quadratic fluctuation and the
upper coordinate process have independent Gaussian and Poisson limits. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def participationExtremeLimitLaw : ProbabilityMeasure (ℝ × ExtremeCoordinateProcess) :=
  participationGaussianLaw.prod extremeCoordinatePoissonLaw

theorem participationExtremeLimitLaw_innerRegular :
    (participationExtremeLimitLaw : Measure (ℝ × ExtremeCoordinateProcess)).InnerRegularWRT IsCompact IsOpen := by
  let P : ProbabilityMeasure PlanarPoissonSample.State := ⟨PlanarPoissonSample.law, inferInstance⟩
  let T := extremeCoordinateConfiguration ∘ PlanarPoissonSample.configuration
  have hT : Continuous T :=
    continuous_extremeCoordinateConfiguration.comp PlanarPoissonSample.continuous_configuration
  have hMap : P.map T = extremeCoordinatePoissonLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change PlanarPoissonSample.law.map T =
      (PlanarPoissonSample.law.map PlanarPoissonSample.configuration).map extremeCoordinateConfiguration
    exact (Measure.map_map continuous_extremeCoordinateConfiguration.measurable
      PlanarPoissonSample.continuous_configuration.measurable).symm
  have hId : participationGaussianLaw.map id = participationGaussianLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_id
  have hProd := ProbabilityMeasure.map_prod_map participationGaussianLaw P measurable_id hT.measurable
  rw [hId, hMap] at hProd
  change (_ : Measure (ℝ × ExtremeCoordinateProcess)).InnerRegularWRT IsCompact IsOpen
  rw [participationExtremeLimitLaw, hProd]
  exact innerRegular_probabilityMeasure_map_continuous _ (continuous_id.prodMap hT)
    (innerRegularWRT_isCompact_isOpen _)

theorem ae_laplace_splitExponentialSample (f : CompactLaplaceTest ℝ) :
    ∀ᶠ W : ℕ in atTop, ∀ᵐ z ∂exponentialSplitLaw W,
      extremeLaplaceEvaluation f (centeredExponentialCoordinateProcess W z.2) =
        extremeLaplaceEvaluation f (centeredExponentialCoordinateProcess W
          (mergeExponentialSample W (exponentialSplitThreshold W) z)) := by
  obtain ⟨a, _, hSupport⟩ := exists_bounds_on_realCompactTest f.val
  filter_upwards [tendsto_exponentialSplitThreshold_sub_log_lt a] with W hW
  filter_upwards [ae_exponentialSplitLaw_bounds W] with z hz
  have hZero (x : ℝ) (hx : x ≤ exponentialSplitThreshold W) : f.val (x - Real.log W) = 0 :=
    not_not.mp (fun h ↦ (lt_of_le_of_lt (sub_le_sub_right hx _) hW).not_ge (hSupport _ h).1)
  change Real.exp (-testIntegral f.val (centeredExponentialCoordinateProcess W z.2)) =
    Real.exp (-testIntegral f.val (centeredExponentialCoordinateProcess W
      (mergeExponentialSample W (exponentialSplitThreshold W) z)))
  rw [centeredExponentialCoordinateProcess, centeredExponentialCoordinateProcess,
    testIntegral_finite_ofAtoms, testIntegral_finite_ofAtoms]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : z.2 j ≤ exponentialSplitThreshold W
  · simpa only [mergeExponentialSample, mergeOnSet, mem_Iic, ite_eq_left h] using
      (hZero (z.2 j) h).trans (hZero (z.1 j) (hz.1 j).2).symm
  · simp [mergeExponentialSample, mergeOnSet, h]

def exponentialParticipationExtremeLaw (W : ℕ) : ProbabilityMeasure (ℝ × ExtremeCoordinateProcess) :=
  observationLaw (unitExpSample W) ((continuous_exponentialParticipationLinearFluctuation W).measurable.prodMk
    (continuous_centeredExponentialCoordinateProcess W).measurable)

set_option maxHeartbeats 1000000 in
theorem tendsto_exponentialParticipationExtremeLaw :
    Tendsto exponentialParticipationExtremeLaw atTop (𝓝 participationExtremeLimitLaw) := by
  let μ := exponentialSplitLaw
  let C (W : ℕ) := mergeExponentialSample W (exponentialSplitThreshold W)
  let F (W : ℕ) := exponentialParticipationLinearFluctuation W
  let E (W : ℕ) := centeredExponentialCoordinateProcess W
  have hC W : Measurable (C W) := measurable_mergeExponentialSample W _
  have hF W : Measurable (F W) := (continuous_exponentialParticipationLinearFluctuation W).measurable
  have hE W : Measurable (E W) := (continuous_centeredExponentialCoordinateProcess W).measurable
  let R (W : ℕ) (z : (Fin W → ℝ) × (Fin W → ℝ)) := (F W z.1, E W z.2)
  let V (W : ℕ) (z : (Fin W → ℝ) × (Fin W → ℝ)) := (F W (C W z), E W (C W z))
  have hR W : Measurable (R W) := ((hF W).comp measurable_fst).prodMk ((hE W).comp measurable_snd)
  have hV W : Measurable (V W) := ((hF W).prodMk (hE W)).comp (hC W)
  have hCLTLaw W : observationLaw (μ W) ((hF W).comp (hC W)) = exponentialParticipationLinearFluctuationLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ W).map (F W ∘ C W) = (unitExpSample W).map (F W)
    rw [← Measure.map_map (hF W) (hC W), (measurePreserving_split_exponentialSample W).map_eq]
  have hLow := tendsto_observationLaw_of_dist_tendsto_zero μ
    (fun W ↦ (hF W).comp (hC W)) (fun W ↦ (hF W).comp measurable_fst)
    (show Tendsto (fun W ↦ observationLaw (μ W) ((hF W).comp (hC W))) atTop (𝓝 participationGaussianLaw) by
      simpa only [hCLTLaw] using tendsto_exponentialParticipationLinearFluctuationLaw)
    tendsto_real_splitParticipationFluctuation_far
  let L (W : ℕ) : ProbabilityMeasure (Fin W → ℝ) :=
    ⟨lowerExponentialSample W (exponentialSplitThreshold W),
      isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)⟩
  let P (W : ℕ) := observationLaw (L W : Measure (Fin W → ℝ)) (hF W)
  have hLowLaw W : observationLaw (μ W) ((hF W).comp measurable_fst) = P W := by
    let _ := isProbabilityMeasure_lowerExponentialSample W (exponentialSplitThreshold_pos W)
    have hMP : MeasurePreserving Prod.fst (μ W) (L W : Measure (Fin W → ℝ)) := measurePreserving_fst
    apply ProbabilityMeasure.toMeasure_injective
    change (μ W).map (F W ∘ Prod.fst) = (L W : Measure (Fin W → ℝ)).map (F W)
    rw [← Measure.map_map (hF W) measurable_fst, hMP.map_eq]
  have hPLimit : Tendsto P atTop (𝓝 participationGaussianLaw) := by simpa only [hLowLaw] using hLow
  have hRMap W : observationLaw (μ W) (hR W) = (P W).prod (centeredExponentialCoordinateProcessLaw W) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((L W : Measure (Fin W → ℝ)).prod (unitExpSample W)).map (Prod.map (F W) (E W)) =
      (((L W : Measure (Fin W → ℝ)).map (F W)).prod ((unitExpSample W).map (E W)))
    rw [Measure.map_prod_map _ _ (hF W) (hE W)]
  have hRWeak : Tendsto (fun W ↦ observationLaw (μ W) (hR W)) atTop (𝓝 participationExtremeLimitLaw) := by
    simp_rw [hRMap]
    exact (ProbabilityMeasure.continuous_prod.tendsto _).comp
      (hPLimit.prodMk_nhds tendsto_centeredExponentialCoordinateProcessLaw)
  have hCloseReal (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun W ↦ (μ W).real {z | ε < dist (R W z).1 (V W z).1}) atTop (𝓝 0) := by
    simpa only [R, V, C, dist_comm] using tendsto_real_splitParticipationFluctuation_far ε hε
  have hClosePoint (f : CompactLaplaceTest ℝ) (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun W ↦ (μ W).real {z | ε <
        |extremeLaplaceEvaluation f (R W z).2 - extremeLaplaceEvaluation f (V W z).2|}) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [ae_laplace_splitExponentialSample f] with W hEq
    symm
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hEq] with z hz
    change ¬ ε < |extremeLaplaceEvaluation f (E W z.2) - extremeLaplaceEvaluation f (E W (C W z))|
    rw [show extremeLaplaceEvaluation f (E W z.2) = extremeLaplaceEvaluation f (E W (C W z)) from hz,
      sub_self, abs_zero]
    exact hε.not_gt
  have hR := tendsto_realExtremeObservationLaw_of_close μ hR hV participationExtremeLimitLaw_innerRegular
    hRWeak hCloseReal hClosePoint
  have hVMap W : observationLaw (μ W) (hV W) = exponentialParticipationExtremeLaw W := by
    apply ProbabilityMeasure.toMeasure_injective
    change (μ W).map ((fun x ↦ (F W x, E W x)) ∘ C W) =
      (unitExpSample W).map (fun x ↦ (F W x, E W x))
    rw [← Measure.map_map ((hF W).prodMk (hE W)) (hC W), (measurePreserving_split_exponentialSample W).map_eq]
  simpa only [hVMap] using hR

end NHBandPoisson
