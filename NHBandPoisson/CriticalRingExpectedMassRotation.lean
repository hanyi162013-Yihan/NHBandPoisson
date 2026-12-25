module

public import NHBandPoisson.RingWindowMassGridReadout

/-! Every weak limit of the averaged periodic mass profiles is
translation invariant in its joint circle evaluations. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_ringPeriodicPathEvalFamily_map {I : Type*} [Fintype I]
    {P : ℕ → ProbabilityMeasure C(unitInterval, ℝ)} {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto P atTop (𝓝 R))
    {u : ℕ → I → UnitAddCircle} {v : I → UnitAddCircle}
    (h : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 (v i))) :
    Tendsto (fun n ↦ (P n).map (ringPeriodicPathEvalFamily (u n))) atTop
      (𝓝 (R.map (ringPeriodicPathEvalFamily v))) :=
  tendsto_probabilityMeasure_map_of_varying_readout hWeak
    (fun n ↦ ringPeriodicPathEvalFamily (u n))
    (fun n ↦ (continuous_ringPeriodicPathEvalFamily (u n)).measurable)
    (ringPeriodicPathEvalFamily v) (continuous_ringPeriodicPathEvalFamily v)
    (fun _ hψ _ _ hx ↦ tendsto_pi_nhds.mpr fun i ↦ tendsto_ringPeriodicPathEval hx ((h i).comp hψ))

theorem ringWindowScaledMassProbability_weakLimit_circleEval_shift
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {I : Type*} [Fintype I] (u : I → UnitAddCircle) (a : UnitAddCircle) :
    R.map (ringPeriodicPathEvalFamily (fun i ↦ u i+a)) =
      R.map (ringPeriodicPathEvalFamily u) := by
  let L (n : ℕ) := k n+1
  let P (n : ℕ) := ringWindowScaledMassProbability (W := m n+2) (k n) left (U n)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (k n)) hK
  choose j hj using fun i ↦ exists_ringSiteTime_tendsto_circle L (fun _ ↦ Nat.succ_pos _) hL (u i)
  obtain ⟨b,hb⟩ := exists_ringSiteTime_tendsto_circle L (fun _ ↦ Nat.succ_pos _) hL a
  have hShift (i : I) :
      Tendsto (fun n ↦ (blockCoordinate (j i n+b n) : UnitAddCircle)) atTop (𝓝 (u i+a)) := by
    simpa only [coe_blockCoordinate_add] using (hj i).add hb
  have h₁ := tendsto_ringPeriodicPathEvalFamily_map (P := P) hWeak hShift
  have h₂ := tendsto_ringPeriodicPathEvalFamily_map (P := P) hWeak hj
  have hEq : (fun n ↦ (P n).map
      (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i n+b n) : UnitAddCircle)))) =ᶠ[atTop]
      (fun n ↦ (P n).map (ringPeriodicPathEvalFamily (fun i ↦ (blockCoordinate (j i n) : UnitAddCircle)))) := by
    filter_upwards [hBulk,hCount] with n hn hPos
    exact ringWindowScaledMassProbability_map_gridEval_shift_eq (m n) (k n) (hk n) left
      (hU n) hn hPos (fun i ↦ j i n) (b n)
  exact tendsto_nhds_unique (h₁.congr' hEq) h₂

end NHBandPoisson
