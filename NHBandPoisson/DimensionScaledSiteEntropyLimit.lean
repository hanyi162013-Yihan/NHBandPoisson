module

public import NHBandPoisson.EigenlineSiteEntropyLimit
public import NHBandPoisson.DimensionScaledSitePowerMomentLimit

/-! Flat block profiles make the natural entropy normalization equal
asymptotically to the square root of the full matrix dimension. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson

def siteEntropyProfileScale {L : ℕ} (m : Fin L → ℝ) : ℝ :=
  Real.sqrt (relativeBlockPowerAverage 2 m)

theorem measurable_siteEntropyProfileScale (L : ℕ) : Measurable (siteEntropyProfileScale (L := L)) :=
  Real.continuous_sqrt.measurable.comp (measurable_relativeBlockPowerAverage 2)

theorem tendsto_siteEntropyProfileScale_of_flat (L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (m : ∀ n, Fin (L n) → ℝ)
    (hFlat : ∀ ε > 0, ∀ᶠ n in atTop, ∀ j, |(L n : ℝ) * m n j - 1| ≤ ε) :
    Tendsto (fun n ↦ siteEntropyProfileScale (m n)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.sqrt_one, siteEntropyProfileScale] using (Real.continuous_sqrt.continuousAt.tendsto.comp
    (tendsto_relativeBlockPowerAverage_of_flat L hL m hFlat 2))

theorem siteEntropyProfileScale_eq_sqrt_sum {L : ℕ} (hL : 0 < L) (m : Fin L → ℝ) :
    siteEntropyProfileScale m = Real.sqrt ((L : ℝ) * ∑ b, m b ^ 2) := by
  have h : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold siteEntropyProfileScale
  rw [relativeBlockPowerAverage_eq_sum, pow_two, mul_div_cancel_right₀ _ h]

def dimensionScaledSiteEntropyFluctuation {L : ℕ} (n : ℕ) (P : BandMatrix (n + 1) L) : ℝ :=
  Real.sqrt ((((n + 1) * L : ℕ) : ℝ)) *
    (markedSiteEntropyDeficit P - sphericalEntropyDeficit (markedBlockMass P) - sphericalEntropyDeficitMean n)

theorem measurable_dimensionScaledSiteEntropyFluctuation {L : ℕ} (n : ℕ) :
    Measurable (dimensionScaledSiteEntropyFluctuation (L := L) n) := by
  have hMass : Measurable (markedBlockMass (W := n + 1) (ℓ := L)) :=
    Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable
  exact ((continuous_markedSiteEntropyDeficit.measurable.sub
    ((continuous_sphericalEntropyDeficit L).measurable.comp hMass)).sub_const _).const_mul _

theorem dimensionScaledSiteEntropyFluctuation_lineProjector {L : ℕ} (n : ℕ) (hL : 0 < L)
    {v : BandVector (n + 1) L} (hv : totalMass v = 1) (hMass : ∀ b, blockMass v b ≠ 0) :
    dimensionScaledSiteEntropyFluctuation n (lineProjector v) =
      siteEntropyProfileScale (markedBlockMass (lineProjector v)) *
        centeredMarkedSiteEntropyFluctuation n (lineProjector v) := by
  have hM : markedBlockMass (lineProjector v) = blockMass v := funext (markedBlockMass_lineProjector v)
  unfold dimensionScaledSiteEntropyFluctuation
  rw [hM, siteEntropyProfileScale_eq_sqrt_sum hL]
  exact sqrtDimension_siteEntropyDeficit_sub_center n hL hv hMass

set_option maxHeartbeats 1750000 in
theorem tendsto_dimensionScaledSiteEntropyJointLaw_of_flat {X : Type*}
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (N L : ℕ → ℕ) (hL : ∀ n, 0 < L n)
    (M : ∀ n, ProbabilityMeasure (EigenpairMark (N n + 1) (L n)))
    {R : ∀ n, (ℂ × (Fin (L n) → ℝ)) → X} (hR : ∀ n, Measurable (R n))
    (hMass : ∀ n, ∀ᵐ e ∂(M n : Measure (EigenpairMark (N n + 1) (L n))),
      e.2 ∈ lineProjector '' {v | totalMass v = 1} ∧ ∀ b, 0 < markedBlockMass e.2 b)
    (hFlat : ∀ ε > 0, Tendsto (fun n ↦ (M n : Measure (EigenpairMark (N n + 1) (L n))).real
      {e | ∃ b, ε < |(L n : ℝ) * markedBlockMass e.2 b - 1|}) atTop (𝓝 0))
    {H : ProbabilityMeasure (X × ℝ)}
    (hWeak : Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
        (((hR n).comp measurable_spectralAndBlockMasses).prodMk
          ((measurable_centeredMarkedSiteEntropyFluctuation (N n)).comp measurable_snd))) atTop (𝓝 H)) :
    Tendsto (fun n ↦ observationLaw (M n : Measure (EigenpairMark (N n + 1) (L n)))
      (((hR n).comp measurable_spectralAndBlockMasses).prodMk
        ((measurable_dimensionScaledSiteEntropyFluctuation (N n)).comp measurable_snd))) atTop (𝓝 H) := by
  let μ n := (M n : Measure (EigenpairMark (N n + 1) (L n)))
  let A n (e : EigenpairMark (N n + 1) (L n)) := (R n (spectralAndBlockMasses e), centeredMarkedSiteEntropyFluctuation (N n) e.2)
  let S n (e : EigenpairMark (N n + 1) (L n)) := siteEntropyProfileScale (markedBlockMass e.2)
  have hA n : Measurable (A n) := ((hR n).comp measurable_spectralAndBlockMasses).prodMk
    ((measurable_centeredMarkedSiteEntropyFluctuation (N n)).comp measurable_snd)
  have hS n : Measurable (S n) := (measurable_siteEntropyProfileScale (L n)).comp
    (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp measurable_snd)
  have hScale : ∀ ε > 0, Tendsto (fun n ↦ (μ n).real {e | ε < dist (S n e) 1}) atTop (𝓝 0) := by
    intro ε hε
    obtain ⟨δ, hδ, hNear⟩ := exists_flatProfileTolerance_of_sequenceLimit
      (fun L m ↦ siteEntropyProfileScale (L := L) m) 1
      tendsto_siteEntropyProfileScale_of_flat (Metric.ball_mem_nhds 1 hε)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hFlat δ hδ)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro e he
    by_contra hBad
    have hNear' : S n e ∈ Metric.ball (1 : ℝ) ε := hNear (L n) (hL n) (markedBlockMass e.2)
      fun b ↦ le_of_not_gt fun h ↦ hBad ⟨b, h⟩
    exact (not_lt_of_ge (Metric.mem_ball.mp hNear').le) he
  have hPair := tendsto_pairObservationLaw_of_constant_second μ hA hS H (1 : ℝ) hWeak hScale
  let F (x : (X × ℝ) × ℝ) := (x.1.1, x.2 * x.1.2)
  have hF : Continuous F := (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.mul (continuous_snd.comp continuous_fst))
  have hT := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp hPair
  have hLim : (H.map (fun x ↦ (x, (1 : ℝ)))).map F = H := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((H : Measure (X × ℝ)).map (fun x ↦ (x, (1 : ℝ)))).map F = _
    have hC : Measurable (fun x : X × ℝ ↦ (x, (1 : ℝ))) := measurable_id.prodMk measurable_const
    rw [Measure.map_map hF.measurable hC]
    rw [show F ∘ (fun x ↦ (x, (1 : ℝ))) = id by funext x; simp [F], Measure.map_id]
  rw [hLim] at hT
  refine hT.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ n).map (fun e ↦ (A n e, S n e))).map F =
    (μ n).map (fun e ↦ (R n (spectralAndBlockMasses e), dimensionScaledSiteEntropyFluctuation (N n) e.2))
  rw [Measure.map_map hF.measurable ((hA n).prodMk (hS n))]
  apply Measure.map_congr
  filter_upwards [hMass n] with e he
  apply Prod.ext
  · rfl
  · change S n e * centeredMarkedSiteEntropyFluctuation (N n) e.2 = dimensionScaledSiteEntropyFluctuation (N n) e.2
    obtain ⟨v, hv, hP⟩ := he.1
    have hPos (b : Fin (L n)) : blockMass v b ≠ 0 := by
      rw [← markedBlockMass_lineProjector, hP]
      exact (he.2 b).ne'
    unfold S
    rw [← hP]
    exact (dimensionScaledSiteEntropyFluctuation_lineProjector (N n) (hL n) hv hPos).symm

end NHBandPoisson
