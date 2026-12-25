module

public import NHBandPoisson.CrossoverCompactAngularSectorRotation

/-! The angular estimate with sitewise cutoffs can be used in either
the height coordinates or the closed free Haar coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))

def crossoverCompactAngularCutSet {n k : ℕ} (D : Finset J[n]) (q : ℝ) (δ : J[n] → ℝ) :
    Set (J[n] → U[k]) :=
  {x | (∀ i ∉ D, ginibreAngularStepEnergy (x i) < q) ∧
    (∀ i ∈ D, δ i ≤ ginibreAngularStepEnergy (x i))}

def crossoverCompactAngularCutEnvelope {n k : ℕ} (D : Finset J[n]) (W : ℕ)
    (c q G : ℝ) (δ : J[n] → ℝ) (x : J[n] → U[k]) : ℝ≥0∞ :=
  (crossoverCompactAngularCutSet D q δ).indicator (fun y =>
    ENNReal.ofReal ((∏ i, if i ∈ crossoverCompactDamagedPairSet D then
      Real.exp (-c*(W:ℝ)*(ginibreAngularStepEnergy (y ((finRotate (n+1)).symm i)) +
        ginibreAngularStepEnergy (y i)))
      else ‖(crossoverCompactAngularSiteOfIncrements y i).det‖^W) *
      Real.exp (2*G*(∑ i, ginibreAngularStepEnergy (y i))))) x

theorem measurableSet_crossoverCompactAngularCutSet {n k : ℕ} (D : Finset J[n])
    (q : ℝ) (δ : J[n] → ℝ) :
    MeasurableSet (crossoverCompactAngularCutSet (k := k) D q δ) := by
  classical
  rw [show crossoverCompactAngularCutSet (k := k) D q δ =
    ⋂ i, if i ∈ D then {y | δ i ≤ ginibreAngularStepEnergy (y i)}
      else {y | ginibreAngularStepEnergy (y i) < q} by
    ext x
    simp only [crossoverCompactAngularCutSet, mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx i
      by_cases hi : i ∈ D
      · exact (ite_eq_left hi).symm ▸ hx.2 i hi
      · exact (ite_eq_right hi).symm ▸ hx.1 i hi
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · simpa only [ite_eq_right hi, mem_ofPred_eq] using h i
      · simpa only [ite_eq_left hi, mem_ofPred_eq] using h i]
  refine MeasurableSet.iInter fun i => ?_
  have hStep : Measurable (fun x : J[n] → U[k] => ginibreAngularStepEnergy (x i)) :=
    measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)
  split_ifs
  · exact measurableSet_le measurable_const hStep
  · exact measurableSet_lt hStep measurable_const

theorem measurable_crossoverCompactAngularCutEnvelope {n k : ℕ} (D : Finset J[n])
    (W : ℕ) (c q G : ℝ) (δ : J[n] → ℝ) :
    Measurable (crossoverCompactAngularCutEnvelope (k := k) D W c q G δ) := by
  classical
  have hStep (i : J[n]) : Measurable (fun x : J[n] → U[k] => ginibreAngularStepEnergy (x i)) :=
    measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)
  unfold crossoverCompactAngularCutEnvelope
  apply Measurable.indicator _ (measurableSet_crossoverCompactAngularCutSet D q δ)
  apply Measurable.ennreal_ofReal
  apply Measurable.mul
  · apply Finset.measurable_fun_prod
    intro i _
    by_cases hi : i ∈ crossoverCompactDamagedPairSet D
    · simp only [ite_eq_left hi]
      exact (((hStep ((finRotate (n+1)).symm i)).add (hStep i)).const_mul _).exp
    · simp only [ite_eq_right hi]
      exact (continuous_crossoverCompactAngularSiteOfIncrements i).matrix_det.measurable.norm.pow_const _
  · exact ((Finset.measurable_fun_sum _ fun i _ => hStep i).const_mul _).exp

theorem crossoverCompactAngularCutEnvelope_ring {n k : ℕ} (hL : 3 ≤ n+1)
    (D : Finset J[n]) (W : ℕ) (c q G : ℝ) (δ : J[n] → ℝ) (Y : J[n] → U[k]) :
    crossoverCompactAngularCutEnvelope D W c q G δ (ginibreRingAngularIncrement Y) =
      (crossoverCompactAngularCutSet D q δ).indicator
        (fun _ => ENNReal.ofReal (crossoverOrdinaryIntactAngularWeight
          (crossoverCompactDamagedPairSet D) W c Y *
          Real.exp (G*∑ i, ginibreRingAngularGap Y i))) (ginibreRingAngularIncrement Y) := by
  let γ := ginibreRingAngularIncrement Y
  unfold crossoverCompactAngularCutEnvelope
  by_cases hγ : γ ∈ crossoverCompactAngularCutSet D q δ
  · rw [indicator_of_mem hγ, indicator_of_mem hγ]
    have hProd : (∏ i, if i ∈ crossoverCompactDamagedPairSet D then
        Real.exp (-c*(W:ℝ)*(ginibreAngularStepEnergy (γ ((finRotate (n+1)).symm i)) +
          ginibreAngularStepEnergy (γ i)))
        else ‖(crossoverCompactAngularSiteOfIncrements γ i).det‖^W) =
        crossoverOrdinaryIntactAngularWeight (crossoverCompactDamagedPairSet D) W c Y := by
      unfold crossoverOrdinaryIntactAngularWeight
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ginibreRingAngularGap_eq_energies, ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements hL]
    rw [hProd, sum_ginibreRingAngularGap]
    dsimp only [γ]
    ring_nf
  · rw [indicator_of_notMem hγ, indicator_of_notMem hγ]

theorem crossoverCompactClosedAngularCutWeight_eq_increments {n k : ℕ} (hL : 3 ≤ n+1)
    (D : Finset J[n]) (W : ℕ) (c q G : ℝ) (δ : J[n] → ℝ) (x : Fin n → U[k]) :
    crossoverCompactClosedAngularCutWeight D W c q G δ x =
      crossoverCompactAngularCutEnvelope D W c q G δ (ginibreClosedIncrements x) := by
  let γ := ginibreClosedIncrements x
  let Y := ginibreClosedHeightReadout (1 : U[k]) γ
  have hγ : ginibreRingAngularIncrement Y = γ :=
    ginibreCyclicHeightIncrements_readout (1 : U[k]) γ (ginibreOrderedFinProduct_closedIncrements x)
  rw [← show ginibreRingAngularIncrement Y = ginibreClosedIncrements x from hγ,
    crossoverCompactAngularCutEnvelope_ring hL, hγ]
  unfold crossoverCompactClosedAngularCutWeight
  by_cases hx : x ∈ crossoverCompactClosedAngularCutSector D q δ
  · have hx' : γ ∈ crossoverCompactAngularCutSet D q δ := hx
    rw [indicator_of_mem hx, indicator_of_mem hx']
    rfl
  · have hx' : γ ∉ crossoverCompactAngularCutSet D q δ := hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx']

theorem lintegral_crossoverCompactAngularCutEnvelope_height {n k : ℕ} (hL : 3 ≤ n+1)
    (D : Finset J[n]) (W : ℕ) (c q G : ℝ) (δ : J[n] → ℝ) :
    (∫⁻ Y : J[n] → U[k], crossoverCompactAngularCutEnvelope D W c q G δ (ginibreRingAngularIncrement Y)
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))) =
    ∫⁻ x : Fin n → U[k], crossoverCompactClosedAngularCutWeight D W c q G δ x
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1))) := by
  simp_rw [crossoverCompactClosedAngularCutWeight_eq_increments hL]
  exact lintegral_crossoverCompactHaar_height_eq_closedIncrements (k+1) n _
    (measurable_crossoverCompactAngularCutEnvelope D W c q G δ)

end NHBandPoisson
