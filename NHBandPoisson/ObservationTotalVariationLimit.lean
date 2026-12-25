module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficitKolmogorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A vanishing total-variation error transfers weak convergence
through any common measurable readout. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem levyProkhorovDist_map_le_half_tvDist {X Y : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {T : X → Y} (hT : Measurable T) :
    levyProkhorovDist (P.map T) (Q.map T) ≤ tvDist P Q/2 := by
  let d := tvDist P Q/2
  have hd : 0 ≤ d := div_nonneg tvDist_nonneg (by norm_num)
  let _ : IsProbabilityMeasure (P.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (Q.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  apply levyProkhorovDist_le_of_forall_le _ _ hd
  intro ε B hε hB
  have hε₀ : 0 < ε := hd.trans_lt hε
  rw [Measure.map_apply hT hB,Measure.map_apply hT isOpen_thickening.measurableSet]
  let A := T ⁻¹' B
  have hA : MeasurableSet A := hT hB
  have hPQ : P.real A ≤ Q.real A+ε := by
    have h := (abs_le.mp (abs_probReal_sub_le_half_tvDist P Q hA)).2
    change P.real A-Q.real A ≤ d at h
    linarith only [h,hε.le]
  have hP : P A ≤ Q A+ENNReal.ofReal ε := by
    have h := ENNReal.ofReal_le_ofReal hPQ
    rwa [ENNReal.ofReal_add measureReal_nonneg hε₀.le,ofReal_measureReal,ofReal_measureReal] at h
  exact hP.trans (add_le_add
    (measure_mono (preimage_mono (self_subset_thickening hε₀ B))) le_rfl)

theorem tendsto_probabilityMeasure_map_of_tvDist_tendsto_zero {Ω : ℕ → Type*} {X : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    (P Q : ∀ n, ProbabilityMeasure (Ω n)) (T : ∀ n, Ω n → X) (hT : ∀ n, Measurable (T n))
    (hTV : Tendsto (fun n ↦ tvDist (P n : Measure (Ω n)) (Q n : Measure (Ω n))) atTop (𝓝 0))
    {R : ProbabilityMeasure X} (hQ : Tendsto (fun n ↦ (Q n).map (T n)) atTop (𝓝 R)) :
    Tendsto (fun n ↦ (P n).map (T n)) atTop (𝓝 R) := by
  let H := LevyProkhorov.probabilityMeasureHomeomorph (Ω:=X)
  have hBound (n : ℕ) : dist (H ((Q n).map (T n))) (H ((P n).map (T n))) ≤
      tvDist (P n : Measure (Ω n)) (Q n : Measure (Ω n))/2 := by
    rw [dist_comm]
    change levyProkhorovDist (((P n).map (T n)) : Measure X) (((Q n).map (T n)) : Measure X) ≤ _
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    exact levyProkhorovDist_map_le_half_tvDist _ _ (hT n)
  have hDist : Tendsto (fun n ↦ dist (H ((Q n).map (T n))) (H ((P n).map (T n)))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) hBound (by simpa only [zero_div] using hTV.div_const 2)
  exact (H.symm.continuous.tendsto (H R)).comp
    (((H.continuous.tendsto R).comp hQ).congr_dist hDist)

end NHBandPoisson
