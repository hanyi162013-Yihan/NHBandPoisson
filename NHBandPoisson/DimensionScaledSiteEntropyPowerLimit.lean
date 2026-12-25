module

public import NHBandPoisson.DimensionScaledSiteEntropyLimit
public import NHBandPoisson.EigenlineSiteEntropyPowerLimit

/-! The mixed vector keeps its joint Gaussian limit when all
coordinates are scaled by the square root of matrix dimension. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {I : Type*}

def dimensionScaledSiteEntropyPowerFluctuation {L : ℕ} (p : I → ℕ) (n : ℕ)
    (P : BandMatrix (n + 1) L) : EuclideanSpace ℝ (Option I) :=
  WithLp.toLp 2 (fun
    | none => dimensionScaledSiteEntropyFluctuation n P
    | some i => dimensionScaledSitePowerMomentFluctuation p n P i)

variable [Fintype I]

theorem measurable_dimensionScaledSiteEntropyPowerFluctuation {L : ℕ} (p : I → ℕ) (n : ℕ) :
    Measurable (dimensionScaledSiteEntropyPowerFluctuation (L := L) p n) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Option I ↦ ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  cases i with
  | none => exact measurable_dimensionScaledSiteEntropyFluctuation n
  | some i =>
    exact (PiLp.continuous_apply 2 (fun _ : I ↦ ℝ) i).measurable.comp
      (measurable_dimensionScaledSitePowerMomentFluctuation p n)

set_option maxHeartbeats 1900000 in
theorem tendsto_dimensionScaledSiteEntropyPowerJointLaw_of_flat {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (p : I → ℕ) (N L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    (hMass : ∀ n, ∀ᵐ e ∂(M n : Measure (EigenpairMark (N n + 1) (L n))),
      e.2 ∈ lineProjector '' {v | totalMass v = 1} ∧ ∀ b, 0 < markedBlockMass e.2 b)
    (hFlat : ∀ ε > 0, Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
      {e | ∃ b, ε < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0))
    {H : ProbabilityMeasure (X × EuclideanSpace ℝ (Option I))}
    (hWeak : Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_markedSiteEntropyPowerVector p (N n)).comp measurable_snd))) atTop (𝓝 H)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledSiteEntropyPowerFluctuation p (N n)).comp measurable_snd))) atTop (𝓝 H) := by
  let V := EuclideanSpace ℝ (Option I)
  let μ n := (M n : Measure (EigenpairMark (N n + 1) (L n)))
  let A n (e : EigenpairMark (N n + 1) (L n)) := (R n (spectralAndBlockMasses e), markedSiteEntropyPowerVector p (N n) e.2)
  let S n (e : EigenpairMark (N n + 1) (L n)) := sitePowerMomentProfileScale (entropyPowerWeightOrder p) (markedBlockMass e.2)
  let c := onePowerMomentProfileScale (Option I)
  have hA n : Measurable (A n) := ((hR n).comp measurable_spectralAndBlockMasses).prodMk
    ((measurable_markedSiteEntropyPowerVector p (N n)).comp measurable_snd)
  have hS n : Measurable (S n) := (measurable_sitePowerMomentProfileScale (entropyPowerWeightOrder p) (L n)).comp
    (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp measurable_snd)
  have hScale : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {e | ε < dist (S n e) c}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ, hNear⟩ := exists_flatProfileTolerance_of_sequenceLimit
      (fun L m ↦ sitePowerMomentProfileScale (L := L) (entropyPowerWeightOrder p) m) c
      (tendsto_sitePowerMomentProfileScale_of_flat (entropyPowerWeightOrder p)) (Metric.ball_mem_nhds c hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hFlat δ hδ)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro e he
    by_contra hBad
    have hNear' : S n e ∈ Metric.ball c ε := hNear (L n) (hL n) (markedBlockMass e.2)
      fun b ↦ le_of_not_gt fun h ↦ hBad ⟨b, h⟩
    exact (not_lt_of_ge (Metric.mem_ball.mp hNear').le) he
  have hPair := tendsto_pairObservationLaw_of_constant_second μ hA hS H c hWeak hScale
  let F := applySitePowerProfileScale (X := X) (I := Option I)
  have hF : Continuous F := continuous_applySitePowerProfileScale
  have hT := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hPair
  have hLim : (H.map (fun x ↦ (x, c))).map F = H := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((H : Measure (X × V)).map (fun x ↦ (x, c))).map F = _
    have hC : Measurable (fun x : X × V ↦ (x, c)) := measurable_id.prodMk measurable_const
    rw [Measure.map_map hF.measurable hC]
    rw [show F ∘ (fun x ↦ (x, c)) = id from funext applySitePowerProfileScale_one, Measure.map_id]
  rw [hLim] at hT
  refine hT.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ n).map (fun e ↦ (A n e, S n e))).map F =
    (μ n).map (fun e ↦ (R n (spectralAndBlockMasses e), dimensionScaledSiteEntropyPowerFluctuation p (N n) e.2))
  rw [Measure.map_map hF.measurable ((hA n).prodMk (hS n))]
  apply Measure.map_congr
  filter_upwards [hMass n] with e he
  apply Prod.ext
  · rfl
  · ext i
    cases i with
    | none =>
      change siteEntropyProfileScale (markedBlockMass e.2) * centeredMarkedSiteEntropyFluctuation (N n) e.2 =
        dimensionScaledSiteEntropyFluctuation (N n) e.2
      obtain ⟨v, hv, hP⟩ := he.1
      have hPos (b : Fin (L n)) : blockMass v b ≠ 0 := by
        rw [← markedBlockMass_lineProjector, hP]
        exact (he.2 b).ne'
      rw [← hP]
      exact (dimensionScaledSiteEntropyFluctuation_lineProjector (N n) (hL n) hv hPos).symm
    | some i => exact (dimensionScaledSitePowerMomentFluctuation_apply p (N n) e.2 (hL n) he.2 i).symm

end NHBandPoisson
