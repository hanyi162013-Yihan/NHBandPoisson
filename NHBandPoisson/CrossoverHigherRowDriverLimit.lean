module

public import NHBandPoisson.CrossoverHigherRowCorrectionLimit
public import NHBandPoisson.CrossoverIndependentHigherFrameDriver

/-! The higher-row correction also vanishes on the shared recursive
driver space, where the lower frame and all free rows coexist. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder Topology

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n + 1)
local notation "I[" k "]" => Fin k × Fin 2
local notation "Z[" k "," n "]" => EuclideanSpace ℝ (((Fin n × Fin k) ⊕ Fin k) × Fin 2)
local notation "A[" k "," n "]" => (Fin n → HermitianMatrixCoordinates k) × (Fin n → ℝ)

theorem tendsto_measure_crossoverHigherRowCorrection_driverLaw
    {δ M : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) {k : ℕ} (hk : 0 < k) (m : ℕ)
    (n : ℕ → ℕ) (q W : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hBulk : ∀ i, q i ≤ 1 - δ)
    (hW : ∀ i, 0 < W i) (hWide : Tendsto W atTop atTop)
    (hn : ∀ᶠ i in atTop, 1 ≤ n i)
    (hWidth : ∀ᶠ i in atTop, (n i + 1 : ℝ) / W i ≤ M)
    (e : ∀ i, J[n i] → J[n i]) (f g : ∀ i, Equiv.Perm J[n i])
    (b : I[k]) (c d : I[k+1+m]) (hcd : c ≠ d) {ε : ℝ} (hε : 0 < ε) :
    let K (i : ℕ) := ginibreCyclicComplexRowCovariance (n i) (q i) (W i)
    let F (i : ℕ) (p : CrossoverHierarchicalFrameDrivers (n i) (k + 1 + m + 1)) :=
      crossoverHigherRowCorrectionSum (K i) (Real.sqrt (W i)) (e i) (f i) (g i) b c d
        (crossoverHierarchicalFrameHigherDriverReadout (n i) k m (K i) p) / Real.sqrt (W i)
    Tendsto (fun i ↦ crossoverHierarchicalFrameDriverLaw (n i) (q i) (W i) (k + 1 + m + 1)
      {p | ε ≤ |F i p|}) atTop (𝓝 0) := by
  intro K F
  let h := k + 1 + m
  let hK (i : ℕ) := (ginibreCyclicComplexRowCovariance_bounds (hq i) hδ (hBulk i) (hW i) (n i)).1
  let P (i : ℕ) := A[k,n i] × (Z[k,n i] × Z[h,n i])
  let G (i : ℕ) (p : P i) :=
    crossoverHigherRowCorrectionSum (K i) (Real.sqrt (W i)) (e i) (f i) (g i) b c d p / Real.sqrt (W i)
  let R (i : ℕ) := crossoverHierarchicalFrameHigherDriverReadout (n i) k m (K i)
  have hLimit := tendsto_measure_crossoverHigherRowCorrection hδ hδ' hk n q W hq hBulk hW hWide hn hWidth
    e f g b c d hcd hε
  refine hLimit.congr' ?_
  apply Eventually.of_forall
  intro i
  let S : Set (P i) := {p | ε ≤ |G i p|}
  have hG : Measurable (G i) :=
    (measurable_crossoverHigherRowCorrectionSum (K i) (Real.sqrt (W i)) (e i) (f i) (g i) b c d).div_const _
  have hS : MeasurableSet S := measurableSet_le measurable_const (continuous_abs.measurable.comp hG)
  have hPres := measurePreserving_crossoverHierarchicalFrameHigherDriverReadout (n i) k m (q i) (W i) (hK i)
  exact (hPres.measure_preimage hS.nullMeasurableSet).symm

end NHBandPoisson
