module

public import NHBandPoisson.FixedReciprocalEnergyProcessContinuity
public import NHBandPoisson.UniformNeighborhoodDiagonal
public import NHBandPoisson.LocallyFiniteVagueSecondCountable
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A common slow replicate schedule transfers the extreme process
under uniform approximation of the single-sample distribution functions. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 2048

namespace NHBandPoisson

set_option maxHeartbeats 5600000 in
theorem exists_diagonal_centeredReciprocalEnergyCoordinateProcessLaw
    {ι : Type*} {S : ℕ → Set ι} (hS : Monotone S) {P : ℕ → ι → ProbabilityMeasure ℝ}
    {Q : ProbabilityMeasure ℝ} (hZero : (Q : Measure ℝ) {0} = 0)
    (hModel : ∀ k : ℕ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ x : ℝ,
      |(P n i : Measure ℝ).real (Iic x)-(Q : Measure ℝ).real (Iic x)| < ε)
    (β C : ℝ)
    (hQ : Tendsto (centeredReciprocalEnergyCoordinateProcessLaw Q β C) atTop
      (𝓝 extremeCoordinatePoissonLaw)) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ k : ℕ, ∀ U ∈ 𝓝 extremeCoordinatePoissonLaw, ∀ᶠ n in atTop, ∀ i ∈ S k,
        centeredReciprocalEnergyCoordinateProcessLaw (P n i) β C (N n) ∈ U := by
  let G (n : ℕ) (i : ι) (W : ℕ) := centeredReciprocalEnergyCoordinateProcessLaw (P n i) β C W
  refine exists_monotone_atTop_diagonal_uniform_neighborhoods (P:=G) hS hQ ?_
  intro W k U hU
  by_contra hFail
  have hBad : ∃ᶠ n in atTop, ∃ i ∈ S k, G n i W ∉ U := by
    intro hNo
    apply hFail
    filter_upwards [hNo] with n hn i hi
    by_contra he
    exact hn ⟨i,hi,he⟩
  obtain ⟨m,hm,hmBad⟩ := extraction_of_frequently_atTop hBad
  choose i hi hI using hmBad
  let R (n : ℕ) := P (m n) (i n)
  have hR : Tendsto R atTop (𝓝 Q) := by
    apply tendsto_realProbabilityMeasure_of_Iic
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hm.tendsto_atTop.eventually (hModel k ε hε)] with n hn
    simpa only [R,Real.dist_eq] using hn (i n) (hi n) x
  have h := tendsto_centeredReciprocalEnergyCoordinateProcessLaw_of_tendsto_fixed_size R Q hR hZero β C W
  obtain ⟨n,hn⟩ := (h.eventually hU).exists
  exact hI n hn

end NHBandPoisson
