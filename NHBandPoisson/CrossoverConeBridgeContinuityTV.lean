module

public import NHBandPoisson.CrossoverConeConfluentBridgeKernel

/-! The heat bridge rows are continuous in total variation in the
starting matrix, and strict chamber bridge rows converge at collisions. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

set_option maxHeartbeats 1400000 in
theorem crossoverConeHeatBridgeKernel_eq_invariantPositiveDensity {S R : ℝ} (hS : 0<S)
    (k : ℕ) (P A : P[k+1]) :
    crossoverConeHeatBridgeKernel k S R A P =
      (crossoverConeInvariantPositiveVolume k).withDensity (fun Q ↦
        crossoverConeHeatTransitionDensity k S P Q.val *
          crossoverConeHeatTransitionDensity k R Q A.val /
            crossoverConeHeatTransitionDensity k (S+R) P A.val) := by
  let ν := crossoverConeInvariantPositiveVolume k
  let f (Q : P[k+1]) := crossoverConeHeatTransitionDensity k S P Q.val
  let g (Q : P[k+1]) := crossoverConeHeatTransitionDensity k R Q A.val /
    crossoverConeHeatTransitionDensity k (S+R) P A.val
  have hf : Measurable f := (measurable_crossoverConeHeatTransitionDensity k S P).comp measurable_subtype_coe
  have hg : Measurable g := (measurable_crossoverConeHeatTransitionDensity_left k R A.val).div measurable_const
  rw [crossoverConeHeatBridgeKernel_apply,crossoverFreeWeylConeKernel_eq_invariantPositiveDensity hS k]
  change (ν.withDensity f).withDensity g = _
  rw [← withDensity_mul _ hf hg]
  congr 1
  funext Q
  dsimp only [f,g,Pi.mul_apply]
  rw [ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
  ac_rfl

set_option maxHeartbeats 2200000 in
theorem tendsto_tvDist_crossoverConeHeatBridgeKernel {S R : ℝ} (hS : 0<S) (hR : 0<R)
    (k : ℕ) (A P : P[k+1]) (p : ℕ → P[k+1]) (hp : Tendsto p atTop (𝓝 P)) :
    Tendsto (fun n ↦ tvDist (crossoverConeHeatBridgeKernel k S R A (p n))
      (crossoverConeHeatBridgeKernel k S R A P)) atTop (𝓝 0) := by
  let ν := crossoverConeInvariantPositiveVolume k
  let D (X Q : P[k+1]) := crossoverConeHeatTransitionDensity k S X Q.val *
    crossoverConeHeatTransitionDensity k R Q A.val / crossoverConeHeatTransitionDensity k (S+R) X A.val
  have hD (X : P[k+1]) : Measurable (D X) :=
    (((measurable_crossoverConeHeatTransitionDensity k S X).comp measurable_subtype_coe).mul
      (measurable_crossoverConeHeatTransitionDensity_left k R A.val)).div measurable_const
  have hMarkov := isMarkovKernel_crossoverConeHeatBridgeKernel hS hR k A
  have hMass (X : P[k+1]) : (∫⁻ Q, D X Q ∂ν) = 1 := by
    have h := (hMarkov.isProbabilityMeasure X).measure_univ
    rw [crossoverConeHeatBridgeKernel_eq_invariantPositiveDensity hS k,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  have hCont (t : ℝ) (Q : P[k+1]) :
      Continuous (fun X : P[k+1] ↦ crossoverConeHeatTransitionDensity k t X Q.val) := by
    let e (X : P[k+1]) : P[k+1] × P[k+1] := (X,Q)
    let F (z : P[k+1] × P[k+1]) := crossoverConeHeatTransitionDensity k t z.1 z.2.val
    have hF : Continuous F := continuous_crossoverConeHeatTransitionDensity_joint k t
    have he : Continuous e := continuous_id.prodMk continuous_const
    change Continuous (F ∘ e)
    exact hF.comp he
  have hPoint (Q : P[k+1]) : Tendsto (fun n ↦ D (p n) Q) atTop (𝓝 (D P Q)) := by
    let c := crossoverConeHeatTransitionDensity k R Q A.val
    have hc : c ≠ ⊤ := crossoverConeIdentityHeatDensity_ne_top hR k _
    have hK := (ENNReal.continuous_mul_const (a := c) hc).comp (hCont S Q)
    have hK' := (hK.tendsto P).comp hp
    have hL := ((hCont (S+R) A).tendsto P).comp hp
    exact ENNReal.Tendsto.div hK'
      (Or.inr (crossoverConeIdentityHeatDensity_pos (add_pos hS hR) k _).ne') hL
      (Or.inl (crossoverConeIdentityHeatDensity_ne_top (add_pos hS hR) k _))
  have h := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one ν (fun n ↦ D (p n)) (D P)
    (fun n ↦ hD (p n)) (hD P) (fun n ↦ hMass (p n)) (hMass P) (ae_of_all _ hPoint)
  exact h.congr (fun n ↦ by
    rw [crossoverConeHeatBridgeKernel_eq_invariantPositiveDensity hS k,
      crossoverConeHeatBridgeKernel_eq_invariantPositiveDensity hS k])

set_option maxHeartbeats 1100000 in
theorem tendsto_tvDist_crossoverConeWeylChamberConfluentBridgeKernel {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) (x : ℕ → V[k+1]) (z : V[k+1])
    (hx : ∀ n, Monotone (x n)) (hz : Monotone z) (hLim : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n ↦ tvDist (crossoverConeWeylChamberConfluentBridgeKernel k S R (x n))
      (crossoverConeWeylChamberConfluentBridgeKernel k S R z)) atTop (𝓝 0) := by
  let E (x : V[k+1]) := crossoverConeDiagonalState x
  let I := crossoverConeDiagonalState (0:V[k+1])
  let μ (n : ℕ) := crossoverConeHeatBridgeKernel k S R I (E (x n))
  let ν := crossoverConeHeatBridgeKernel k S R I (E z)
  let f := crossoverConePositiveChamberReadout k
  have hMarkov := isMarkovKernel_crossoverConeHeatBridgeKernel hS hR k I
  have hE : Continuous E := continuous_crossoverConeDiagonalState (k+1)
  have hf : Measurable f := measurable_crossoverConePositiveChamberReadout k
  have h := tendsto_tvDist_crossoverConeHeatBridgeKernel hS hR k I (E z) (E ∘ x) ((hE.tendsto z).comp hLim)
  have hEq (y : V[k+1]) (hy : Monotone y) :
      (crossoverConeHeatBridgeKernel k S R I (E y)).map f =
        crossoverConeWeylChamberConfluentBridgeKernel k S R y := by
    rw [map_crossoverConeHeatBridgeKernel_positiveChamberReadout_confluent hS hR k (E y)]
    exact congrArg (crossoverConeWeylChamberConfluentBridgeKernel k S R)
      (crossoverConeSortedLogSpectrum_diagonal_of_monotone_continuity hy)
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_) h
  rw [← hEq (x n) (hx n),← hEq z hz]
  exact tvDist_map_le_of_measurable (μ n) ν hf

theorem tendsto_tvDist_crossoverConeWeylChamberBridgeKernel_confluent {S R : ℝ}
    (hS : 0<S) (hR : 0<R) (k : ℕ) (x : ℕ → Y[k+1]) (z : V[k+1]) (hz : Monotone z)
    (hLim : Tendsto (fun n ↦ (x n).val) atTop (𝓝 z)) :
    Tendsto (fun n ↦ tvDist (crossoverConeWeylChamberBridgeKernel k hS R (x n))
      (crossoverConeWeylChamberConfluentBridgeKernel k S R z)) atTop (𝓝 0) := by
  simpa only [crossoverConeWeylChamberConfluentBridgeKernel_of_strict hS] using
    tendsto_tvDist_crossoverConeWeylChamberConfluentBridgeKernel hS hR k (fun n ↦ (x n).val) z
      (fun n ↦ (x n).property.monotone) hz hLim

end NHBandPoisson
