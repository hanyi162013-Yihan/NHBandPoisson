module

public import NHBandPoisson.CrossoverConeBridgePairInvariantDensity
public import NHBandPoisson.CrossoverConeRadialBridgeKernel
public import NHBandPoisson.MeasureTotalVariationMapProduct
public import NHBandPoisson.NormalizedDensityTotalVariationLimit

/-! The positive-cone heat rows are continuous in total variation.
Consequently the analytic strict chamber rows have a unique confluent
limit even when the starting log spectrum has partial multiplicities. -/

public noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Matrix.Norms.Elementwise ProbabilityTheory Topology

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "P[" k "]" => CrossoverPositiveCone k
local notation "V[" k "]" => Fin k → ℝ
local notation "Y[" k "]" => CrossoverWeylChamber k

set_option maxHeartbeats 1700000 in
theorem tendsto_tvDist_crossoverFreeWeylConeKernel {T : ℝ} (hT : 0<T)
    (k : ℕ) (p : ℕ → P[k+1]) (P : P[k+1]) (hp : Tendsto p atTop (𝓝 P)) :
    Tendsto (fun n ↦ tvDist (crossoverFreeWeylConeKernel T k (p n))
      (crossoverFreeWeylConeKernel T k P)) atTop (𝓝 0) := by
  let ν := crossoverConeInvariantPositiveVolume k
  let D (Q : P[k+1]) (A : P[k+1]) := crossoverConeHeatTransitionDensity k T Q A.val
  have hD (Q : P[k+1]) : Measurable (D Q) :=
    (measurable_crossoverConeHeatTransitionDensity k T Q).comp measurable_subtype_coe
  have hMass (Q : P[k+1]) : (∫⁻ A, D Q A ∂ν) = 1 := by
    have h := measure_univ (μ := crossoverFreeWeylConeKernel T k Q)
    rw [crossoverFreeWeylConeKernel_eq_invariantPositiveDensity hT k,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact h
  have hPoint (A : P[k+1]) : Tendsto (fun n ↦ D (p n) A) atTop (𝓝 (D P A)) := by
    let e (Q : P[k+1]) : P[k+1] × P[k+1] := (Q,A)
    let H (z : P[k+1] × P[k+1]) := crossoverConeHeatTransitionDensity k T z.1 z.2.val
    have he : Continuous e := continuous_id.prodMk continuous_const
    have hH : Continuous H := continuous_crossoverConeHeatTransitionDensity_joint k T
    exact ((hH.comp he).tendsto P).comp hp
  have h := tendsto_tvDist_withDensity_of_ae_tendsto_of_mass_one ν (fun n ↦ D (p n)) (D P)
    (fun n ↦ hD (p n)) (hD P) (fun n ↦ hMass (p n)) (hMass P) (ae_of_all _ hPoint)
  exact h.congr (fun n ↦ by
    rw [crossoverFreeWeylConeKernel_eq_invariantPositiveDensity hT k,
      crossoverFreeWeylConeKernel_eq_invariantPositiveDensity hT k])

theorem tendsto_tvDist_crossoverFreeWeylConeChamberKernel {T : ℝ} (hT : 0<T)
    (k : ℕ) (p : ℕ → P[k+1]) (P : P[k+1]) (hp : Tendsto p atTop (𝓝 P)) :
    Tendsto (fun n ↦ tvDist (crossoverFreeWeylConeChamberKernel k T (p n))
      (crossoverFreeWeylConeChamberKernel k T P)) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
    (tendsto_tvDist_crossoverFreeWeylConeKernel hT k p P hp)
  rw [← map_crossoverFreeWeylConeKernel_positiveChamberReadout,
    ← map_crossoverFreeWeylConeKernel_positiveChamberReadout]
  exact tvDist_map_le_of_measurable _ _ (measurable_crossoverConePositiveChamberReadout k)

theorem continuous_crossoverConeDiagonalState (k : ℕ) :
    Continuous (crossoverConeDiagonalState : V[k] → P[k]) := by
  have hInd : Topology.IsInducing (Subtype.val : P[k] → M[k]) := .subtypeVal
  apply hInd.continuous_iff.mpr
  change Continuous (fun x : V[k] ↦ Matrix.diagonal (fun i ↦ (Real.exp (x i) : ℂ)))
  apply continuous_matrix
  intro i j
  simp only [Matrix.diagonal_apply]
  split_ifs
  · exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_apply i))
  · exact continuous_const

def crossoverConeWeylChamberConfluentKernel (k : ℕ) (T : ℝ) : Kernel V[k+1] Y[k+1] :=
  (crossoverFreeWeylConeChamberKernel k T).comap crossoverConeDiagonalState
    (continuous_crossoverConeDiagonalState (k+1)).measurable

theorem crossoverConeWeylChamberConfluentKernel_apply (k : ℕ) (T : ℝ) (x : V[k+1]) :
    crossoverConeWeylChamberConfluentKernel k T x =
      crossoverFreeWeylConeChamberKernel k T (crossoverConeDiagonalState x) :=
  Kernel.comap_apply _ _ _

instance (k : ℕ) (T : ℝ) : IsMarkovKernel (crossoverConeWeylChamberConfluentKernel k T) := by
  refine ⟨fun x ↦ ?_⟩
  rw [crossoverConeWeylChamberConfluentKernel_apply,
    ← map_crossoverFreeWeylConeKernel_positiveChamberReadout]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_crossoverConePositiveChamberReadout k).aemeasurable).mpr inferInstance

theorem crossoverConeWeylChamberConfluentKernel_of_strict {T : ℝ} (hT : 0<T)
    (k : ℕ) (x : Y[k+1]) :
    crossoverConeWeylChamberConfluentKernel k T x.val = crossoverConeWeylChamberKernel (k+1) T x := by
  rw [crossoverConeWeylChamberConfluentKernel_apply,
    crossoverFreeWeylConeChamberKernel_diagonal_eq_heat hT k x]

theorem crossoverConeWeylChamberConfluentKernel_zero {T : ℝ} (hT : 0<T)
    (k : ℕ) :
    crossoverConeWeylChamberConfluentKernel k T 0 =
      (crossoverConeIdentityWeylChamberLaw (k := k+1) hT : Measure Y[k+1]) := by
  rw [crossoverConeWeylChamberConfluentKernel_apply,
    crossoverFreeWeylConeChamberKernel_identity_eq_heat hT k]

theorem tendsto_tvDist_crossoverConeWeylChamberConfluentKernel {T : ℝ} (hT : 0<T)
    (k : ℕ) (x : ℕ → V[k+1]) (z : V[k+1]) (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n ↦ tvDist (crossoverConeWeylChamberConfluentKernel k T (x n))
      (crossoverConeWeylChamberConfluentKernel k T z)) atTop (𝓝 0) := by
  simp only [crossoverConeWeylChamberConfluentKernel_apply]
  exact tendsto_tvDist_crossoverFreeWeylConeChamberKernel hT k _ _
    (((continuous_crossoverConeDiagonalState (k+1)).tendsto z).comp hx)

theorem tendsto_tvDist_crossoverConeWeylChamberKernel_confluent {T : ℝ} (hT : 0<T)
    (k : ℕ) (x : ℕ → Y[k+1]) (z : V[k+1]) (hx : Tendsto (fun n ↦ (x n).val) atTop (𝓝 z)) :
    Tendsto (fun n ↦ tvDist (crossoverConeWeylChamberKernel (k+1) T (x n))
      (crossoverConeWeylChamberConfluentKernel k T z)) atTop (𝓝 0) := by
  simpa only [crossoverConeWeylChamberConfluentKernel_of_strict hT] using
    tendsto_tvDist_crossoverConeWeylChamberConfluentKernel hT k (fun n ↦ (x n).val) z hx

end NHBandPoisson
