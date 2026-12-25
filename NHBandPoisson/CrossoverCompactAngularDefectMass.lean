module

public import NHBandPoisson.CrossoverCompactAngularDefectSector
public import NHBandPoisson.GinibreNormalCompressionCore

/-! The exact ordinary angular determinant on the bad-step event
is bounded by the sum of its nonempty sector envelopes. -/

@[expose] public noncomputable section

open MeasureTheory Matrix Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "U[" k "]" => ComplexUnitary (Fin (k + 1))
local notation "J[" n "]" => Fin (n + 1)

def crossoverCompactAngularDefectSet {n k : ℕ} (q : ℝ) (x : J[n] → U[k]) : Finset J[n] := by
  classical
  exact Finset.univ.filter fun i => q ≤ ginibreAngularStepEnergy (x i)

noncomputable def crossoverCompactAngularDefectWeight {n k : ℕ} (W : ℕ) (q : ℝ)
    (x : J[n] → U[k]) : ℝ≥0∞ :=
  {y | (crossoverCompactAngularDefectSet q y).Nonempty}.indicator
    (fun y => ENNReal.ofReal (∏ i, ‖(crossoverCompactAngularSiteOfIncrements y i).det‖^W)) x

noncomputable def crossoverCompactAngularDefectMass (k n W : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → U[k], crossoverCompactAngularDefectWeight W q (ginibreClosedIncrements x)
    ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1)))

theorem measurable_crossoverCompactClosedDefectAngularWeight {n k : ℕ} (hL : 3 ≤ n+1)
    (D : Finset J[n]) (W : ℕ) (c q : ℝ) :
    Measurable (crossoverCompactClosedDefectAngularWeight (k := k) D W c q) := by
  let g := crossoverCompactAngularSectorEnvelope (k := k) D W c q
  have hg : Measurable g := measurable_crossoverCompactAngularSectorEnvelope D W c q
  have hEq : crossoverCompactClosedDefectAngularWeight (k := k) D W c q =
      g ∘ ginibreClosedIncrements := funext (crossoverCompactClosedDefectAngularWeight_eq_increments hL D W c q)
  rw [hEq]
  exact hg.comp (measurable_ginibreClosedIncrements n)

theorem crossoverCompactAngularDefectWeight_le_sector {n k : ℕ} (hL : 3 ≤ n+1)
    (W : ℕ) {c : ℝ} (hc : c ≤ 1/18) (q : ℝ) (x : Fin n → U[k])
    (hD : (crossoverCompactAngularDefectSet q (ginibreClosedIncrements x)).Nonempty) :
    crossoverCompactAngularDefectWeight W q (ginibreClosedIncrements x) ≤
      crossoverCompactClosedDefectAngularWeight
        (crossoverCompactAngularDefectSet q (ginibreClosedIncrements x)) W c q x := by
  classical
  let γ := ginibreClosedIncrements x
  let Y := ginibreClosedHeightReadout (1 : U[k]) γ
  let D := crossoverCompactAngularDefectSet q γ
  have hγ : ginibreRingAngularIncrement Y = γ :=
    ginibreCyclicHeightIncrements_readout (1 : U[k]) γ (ginibreOrderedFinProduct_closedIncrements x)
  have hGap (i : J[n]) :
      ginibreRingAngularGap Y i =
        ginibreAngularStepEnergy (γ ((finRotate (n+1)).symm i)) + ginibreAngularStepEnergy (γ i) := by
    rw [ginibreRingAngularGap_eq_energies, hγ]
  have hSite (i : J[n]) :
      ‖(crossoverCompactAngularSiteOfIncrements γ i).det‖ ≤
        Real.exp (-ginibreRingAngularGap Y i / 18) := by
    rw [← hγ, ← ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements hL,
      ginibreRingRadialAngularFactor, Matrix.det_mul, norm_mul,
      norm_det_complexUnitary_eq_one, mul_one]
    exact norm_det_ginibreRingAngularLower_le hL Y i
  have hMem : γ ∈ {y | ∀ i, i ∈ D ↔ q ≤ ginibreAngularStepEnergy (y i)} := by
    intro i
    simp [D, crossoverCompactAngularDefectSet]
  have hNE : γ ∈ {y | (crossoverCompactAngularDefectSet q y).Nonempty} := hD
  rw [crossoverCompactClosedDefectAngularWeight_eq_increments hL]
  change crossoverCompactAngularDefectWeight W q γ ≤ crossoverCompactAngularSectorEnvelope D W c q γ
  rw [crossoverCompactAngularDefectWeight, crossoverCompactAngularSectorEnvelope,
    indicator_of_mem hNE, indicator_of_mem hMem]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (norm_nonneg ((crossoverCompactAngularSiteOfIncrements γ i).det)) _) ?_
  intro i _
  by_cases hi : i ∈ crossoverCompactDamagedPairSet D
  · simp only [ite_eq_left hi, ← hGap i]
    refine (pow_le_pow_left₀ (norm_nonneg _) (hSite i) W).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hg : 0 ≤ ginibreRingAngularGap Y i := by
      rw [hGap]
      exact add_nonneg (ginibreAngularStepEnergy_nonneg _) (ginibreAngularStepEnergy_nonneg _)
    have h : -ginibreRingAngularGap Y i/18 ≤ -c * ginibreRingAngularGap Y i := by
      have := mul_le_mul_of_nonneg_right hc hg
      linarith
    calc
      (W:ℝ) * (-ginibreRingAngularGap Y i/18) ≤ (W:ℝ) * (-c * ginibreRingAngularGap Y i) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  · simp [hi]

theorem crossoverCompactAngularDefectMass_le_sum {k n W : ℕ} (hL : 3 ≤ n+1)
    {c : ℝ} (hc : c ≤ 1/18) (q : ℝ) :
    crossoverCompactAngularDefectMass k n W q ≤
      ∑ D ∈ (Finset.univ : Finset J[n]).powerset.erase ∅,
      ∫⁻ x : Fin n → U[k], crossoverCompactClosedDefectAngularWeight D W c q x
        ∂Measure.pi (fun _ => complexUnitaryHaar (Fin (k+1))) := by
  classical
  let Γ := (Finset.univ : Finset J[n]).powerset.erase ∅
  let μ := Measure.pi (fun _ : Fin n => complexUnitaryHaar (Fin (k+1)))
  let f (D : Finset J[n]) := crossoverCompactClosedDefectAngularWeight (k := k) D W c q
  change (∫⁻ x : Fin n → U[k], crossoverCompactAngularDefectWeight W q (ginibreClosedIncrements x) ∂μ) ≤
    ∑ D ∈ Γ, ∫⁻ x, f D x ∂μ
  rw [← lintegral_finsetSum Γ (fun D _ => measurable_crossoverCompactClosedDefectAngularWeight hL D W c q)]
  apply lintegral_mono
  intro x
  let D := crossoverCompactAngularDefectSet q (ginibreClosedIncrements x)
  by_cases hD : D.Nonempty
  · have hΓ : D ∈ Γ := Finset.mem_erase.mpr
      ⟨Finset.nonempty_iff_ne_empty.mp hD, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
    exact (crossoverCompactAngularDefectWeight_le_sector hL W hc q x hD).trans
      (Finset.single_le_sum (f := fun A => f A x) (fun _ _ => bot_le) hΓ)
  · change crossoverCompactAngularDefectWeight W q (ginibreClosedIncrements x) ≤ _
    unfold crossoverCompactAngularDefectWeight
    rw [indicator_of_notMem
      (show ginibreClosedIncrements x ∉ {y | (crossoverCompactAngularDefectSet q y).Nonempty} from hD)]
    exact bot_le

end NHBandPoisson
