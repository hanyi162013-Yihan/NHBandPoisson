module

public import CrossoverCenterLargeDisks
public import NHBandPoisson.CrossoverDiskFactorialTest
public import NHBandPoisson.CrossoverCenterAspectContinuity

/-! The integrals of the canonical factorial densities over a disk
are the falling-factorial moments of its actual limiting count. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

set_option maxHeartbeats 5500000 in
theorem IsCrossoverCenterPointProcess.integral_diskCount_descFactorial
    {τ R : ℝ} (hτ : 0<τ) (hR : 0≤R)
    {ν : ProbabilityMeasure PlanarVagueMeasure} (hν : IsCrossoverCenterPointProcess τ ν) (j : ℕ) :
    (∫ p : PlanarVagueMeasure,
      ((planarVagueWindowCount (closedBall (0:ℂ) R) p).descFactorial (j+1):ℝ) ∂ν) =
      ∫ x in closedBall (0:Fin (j+1)→ℂ) R,crossoverCenterCanonicalFactorialDensity j hτ x := by
  obtain ⟨l,hl,_,hA⟩ := exists_crossoverCenterIntensitySchedule hτ
  let k : ℕ→ℕ := id
  let W n := 1+k n
  let s n := Real.sqrt ((l n+1:ℝ)*(W n:ℕ))
  let P n := (crossoverCenterSpectralLaw (l n) (k n):Measure PlanarVagueMeasure)
  let B := closedBall (0:ℂ) R
  let Q := closedBall (0:Fin (j+1)→ℂ) R
  let U (p : PlanarVagueMeasure) := p.restrict B
  let f (p : PlanarVagueMeasure) := ((planarVagueWindowCount univ p).descFactorial (j+1):ℝ)
  have hB : MeasurableSet B := measurableSet_closedBall
  have hU : Measurable U := PlanarVagueMeasure.measurable_restrict hB
  have hf : Measurable f := (measurable_of_countable (fun m : ℕ ↦ (m.descFactorial (j+1):ℝ))).comp
    (measurable_planarVagueWindowCount MeasurableSet.univ)
  have hN (p : WindowConfigurationState) : planarVagueWindowCount univ (FinitePlanarPoisson.configuration p)=p.1 := by
    change ⌊(FinitePlanarPoisson.configuration p).measure.real univ⌋₊=_
    rw [crossoverConfiguration_real_univ,Nat.floor_natCast]
  have hBd (p : WindowConfigurationState) : f (FinitePlanarPoisson.configuration p)≤1*(p.1:ℝ)^(j+1) := by
    unfold f
    rw [hN,one_mul]
    exact_mod_cast Nat.descFactorial_le_pow p.1 (j+1)
  have hCount := (hν.integrable_sq_and_tendsto_integral_window hτ l k hl tendsto_id hA hB
    isBounded_closedBall hf (fun _ ↦ Nat.cast_nonneg _) (j+1) hBd).2
  change Tendsto (fun n ↦ ∫ p,f p ∂(P n).map U) atTop (𝓝 (∫ p,f p ∂(ν:Measure _).map U)) at hCount
  have hRead (n : ℕ) : (∫ p,f p ∂(P n).map U)=
      ∫ A,((scaledBandWindowCount (s n) 0 B A).descFactorial (j+1):ℝ) ∂matrixLaw (W n) (l n+1) := by
    let μ := matrixLaw (W n) (l n+1)
    let Y (A : BandMatrix (W n) (l n+1)) := FinitePlanarPoisson.windowState B
      (fun i ↦ (s n:ℂ)*(orderedEigenvalues A i-0))
    let g (p : WindowConfigurationState) := (p.1.descFactorial (j+1):ℝ)
    have hg : Measurable g := (measurable_of_countable (fun m : ℕ ↦ (m.descFactorial (j+1):ℝ))).comp
      measurable_fst
    have hY : Measurable Y := (FinitePlanarPoisson.measurable_windowState hB).comp (measurable_scaledBandEigenvalues _ _)
    change (∫ p,f p ∂(crossoverCenterSpectralLaw (l n) (k n):Measure _).map U)=_
    rw [crossoverCenterSpectralLaw_map_restrict _ _ hB,
      integral_map FinitePlanarPoisson.continuous_configuration.measurable.aemeasurable hf.aestronglyMeasurable]
    have hStat (p : WindowConfigurationState) : f (FinitePlanarPoisson.configuration p)=g p := by
      unfold f g
      rw [hN]
    simp only [hStat]
    change (∫ p,g p ∂μ.map Y)=_
    rw [integral_map hY.aemeasurable hg.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun A ↦ by
      change (((FinitePlanarPoisson.windowState B
        (fun i ↦ (s n:ℂ)*(orderedEigenvalues A i-0))).1).descFactorial (j+1):ℝ)=_
      rw [FinitePlanarPoisson.windowState_count]
      rfl)
  have hReadLimit : (∫ p,f p ∂(ν:Measure _).map U)=
      ∫ p : PlanarVagueMeasure,((planarVagueWindowCount B p).descFactorial (j+1):ℝ) ∂ν := by
    rw [integral_map hU.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun p ↦ by
      change ((⌊(p.restrict B).measure.real univ⌋₊).descFactorial (j+1):ℝ)=
        ((⌊p.measure.real B⌋₊).descFactorial (j+1):ℝ)
      have he : (p.restrict B).measure.real univ=p.measure.real B := measureReal_restrict_apply_univ B
      rw [he]
  simp only [hRead,hReadLimit] at hCount
  have hCountENN := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hCount
  have hW : Tendsto W atTop atTop := tendsto_atTop_mono (fun _ ↦ Nat.le_add_left _ _) tendsto_id
  have hInt := tendsto_crossoverCenterMicroscopicFactorialIntensity_apply j l W hl hW hτ hA
    (show MeasurableSet Q from measurableSet_closedBall) isBounded_closedBall
  have hInt' : Tendsto (fun n ↦ ENNReal.ofReal (∫ A,
      ((scaledBandWindowCount (s n) 0 B A).descFactorial (j+1):ℝ) ∂matrixLaw (W n) (l n+1)))
      atTop (𝓝 (ENNReal.ofReal (∫ x in Q,crossoverCenterCanonicalFactorialDensity j hτ x))) := by
    refine hInt.congr fun n ↦ ?_
    rw [show Q=windowTupleSet B (j+1) from (windowTupleSet_closedBall_eq hR _).symm]
    exact bandSpectralFactorialIntensity_windowTupleSet_eq_count (matrixLaw (W n) (l n+1))
      (s n) 0 hB (j+1)
  have hEq := tendsto_nhds_unique hCountENN hInt'
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (integral_nonneg fun x ↦ crossoverCenterCanonicalFactorialDensity_nonneg j hτ x)).mp hEq

end NHBandPoisson
