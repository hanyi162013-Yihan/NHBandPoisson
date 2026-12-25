module

public import NHBandPoisson.ReciprocalEnergyExtremeProcess
public import NHBandPoisson.WeakObservationMovingReadout
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! For a fixed sample size, weak convergence of the energy laws
carries over to reciprocal point processes when the limit has no atom at zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 4000000 in
theorem tendsto_centeredReciprocalEnergyCoordinateProcessLaw_of_tendsto_fixed_size
    (P : ℕ → ProbabilityMeasure ℝ) (Q : ProbabilityMeasure ℝ)
    (h : Tendsto P atTop (𝓝 Q)) (hZero : (Q : Measure ℝ) {0} = 0)
    (β C : ℝ) (W : ℕ) :
    Tendsto (fun n ↦ centeredReciprocalEnergyCoordinateProcessLaw (P n) β C W) atTop
      (𝓝 (centeredReciprocalEnergyCoordinateProcessLaw Q β C W)) := by
  let R (n : ℕ) := ProbabilityMeasure.pi (fun _ : Fin W ↦ P n)
  let S := ProbabilityMeasure.pi (fun _ : Fin W ↦ Q)
  let G := centeredReciprocalEnergyCoordinateProcess β C W
  have hR : Tendsto R atTop (𝓝 S) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun _ ↦ h)
  have hM : Measurable G := measurable_centeredReciprocalEnergyCoordinateProcess β C W
  have hNoAtom : ∀ᵐ x ∂(Q : Measure ℝ), x ≠ 0 := compl_mem_ae_iff.mpr hZero
  have hNE : ∀ᵐ x : Fin W → ℝ ∂(S : Measure (Fin W → ℝ)), ∀ i, x i ≠ 0 :=
    Filter.eventually_all.mpr fun i ↦
      (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin W ↦ (Q : Measure ℝ)) (i:=i)).eventually hNoAtom
  have hG : ∀ᵐ x ∂(S : Measure (Fin W → ℝ)), ContinuousAt G x := by
    filter_upwards [hNE] with x hx
    have hF : ContinuousAt (fun y : Fin W → ℝ ↦ fun j ↦ β/y j-Real.log (C*(W:ℝ))) x :=
      continuousAt_pi.mpr fun j ↦
        (continuousAt_const.div (continuous_apply j).continuousAt (hx j)).sub continuousAt_const
    exact (LocallyFiniteBorelObservation.continuous_finite_ofAtoms Finset.univ).continuousAt.comp hF
  have hT := tendsto_probabilityMeasure_map_of_ae_movingReadout R S (fun _ ↦ hM) hM hR
    (hG.mono fun x hx _ hu ↦ hx.tendsto.comp hu)
  exact hT

end NHBandPoisson
