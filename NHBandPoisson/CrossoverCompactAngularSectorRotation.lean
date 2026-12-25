module

public import NHBandPoisson.CrossoverCompactClosedSectorWeight
public import NHBandPoisson.CrossoverCompactDefectHaarTail
public import NHBandPoisson.GinibreHaarGaussianStep

/-! The angular sector weight is a function of the cyclic increments.
Rotating those increments permits any damaged step to be used as the
cut in the closed Haar integral. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" n "]" => Fin (n+1)
local notation "U[" k "]" => ComplexUnitary (Fin (k+1))
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

def crossoverCompactAngularSiteOfIncrements {n k : ℕ} (x : J[n] → U[k]) (i : J[n]) : M[k] :=
  1 + (1/3 : ℂ) • (((x ((finRotate (n+1)).symm i)).val - 1) + ((x i)⁻¹).val - 1)

def crossoverCompactDamagedPairSet {n : ℕ} (D : Finset (J[n])) : Finset (J[n]) :=
  Finset.univ \ crossoverPositiveRegularEdges D

noncomputable def crossoverCompactAngularSectorEnvelope {n k : ℕ}
    (D : Finset (J[n])) (W : ℕ) (c q : ℝ) (x : J[n] → U[k]) : ℝ≥0∞ := by
  classical
  exact {y | ∀ i, i ∈ D ↔ q ≤ ginibreAngularStepEnergy (y i)}.indicator (fun y =>
    ENNReal.ofReal (∏ i, if i ∈ crossoverCompactDamagedPairSet D then
      Real.exp (-c * (W:ℝ) * (ginibreAngularStepEnergy (y ((finRotate (n+1)).symm i)) +
        ginibreAngularStepEnergy (y i)))
      else ‖(crossoverCompactAngularSiteOfIncrements y i).det‖^W)) x

theorem continuous_crossoverCompactAngularSiteOfIncrements {n k : ℕ} (i : J[n]) :
    Continuous (fun x : J[n] → U[k] => crossoverCompactAngularSiteOfIncrements x i) := by
  unfold crossoverCompactAngularSiteOfIncrements
  have hp : Continuous (fun x : J[n] → U[k] => (x ((finRotate (n+1)).symm i)).val) :=
    continuous_subtype_val.comp (continuous_apply _)
  have hi : Continuous (fun x : J[n] → U[k] => ((x i)⁻¹).val) :=
    continuous_subtype_val.comp (continuous_apply i).inv
  have hConst : Continuous (fun _ : J[n] → U[k] => (1 : M[k])) := continuous_const
  have hSum : Continuous (fun x : J[n] → U[k] =>
      (x ((finRotate (n+1)).symm i)).val - 1 + ((x i)⁻¹).val - 1) :=
    ((hp.sub hConst).add hi).sub hConst
  exact hConst.add (hSum.const_smul (1/3 : ℂ))

set_option maxHeartbeats 2600000 in
theorem measurable_crossoverCompactAngularSectorEnvelope {n k : ℕ}
    (D : Finset (J[n])) (W : ℕ) (c q : ℝ) :
    Measurable (crossoverCompactAngularSectorEnvelope (k := k) D W c q) := by
  classical
  let S : Set (J[n] → U[k]) := {y | ∀ i, i ∈ D ↔ q ≤ ginibreAngularStepEnergy (y i)}
  have hStep (i : J[n]) : Measurable (fun x : J[n] → U[k] => ginibreAngularStepEnergy (x i)) :=
    measurable_ginibreAngularStepEnergy.comp (measurable_pi_apply i)
  have hS : MeasurableSet S := by
    rw [show S = ⋂ i : J[n], {y | i ∈ D ↔ q ≤ ginibreAngularStepEnergy (y i)} by ext y; simp [S]]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ D
    · simpa only [hi, true_iff] using measurableSet_le measurable_const (hStep i)
    · simpa only [hi, false_iff, not_le] using measurableSet_lt (hStep i) measurable_const
  unfold crossoverCompactAngularSectorEnvelope
  apply Measurable.indicator _ hS
  apply Measurable.ennreal_ofReal
  apply Finset.measurable_fun_prod
  intro i _
  by_cases hi : i ∈ crossoverCompactDamagedPairSet D
  · simp only [ite_eq_left hi]
    exact (((hStep ((finRotate (n+1)).symm i)).add (hStep i)).const_mul _).exp
  · simp only [ite_eq_right hi]
    exact (continuous_crossoverCompactAngularSiteOfIncrements i).matrix_det.measurable.norm.pow_const _

theorem ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements {n k : ℕ}
    (hL : 3 ≤ n+1) (Y : J[n] → U[k]) (i : J[n]) :
    ginibreRingRadialAngularFactor Y i =
      crossoverCompactAngularSiteOfIncrements (ginibreRingAngularIncrement Y) i := by
  let p := (finRotate (n+1)).symm i
  have hPrev : ginibreRingAngularIncrement Y p = (Y p)⁻¹ * Y i := by
    unfold ginibreRingAngularIncrement p
    rw [Equiv.apply_symm_apply]
  have hNext : (ginibreRingAngularIncrement Y i)⁻¹ = (Y (finRotate (n+1) i))⁻¹ * Y i := by
    simp [ginibreRingAngularIncrement]
  unfold crossoverCompactAngularSiteOfIncrements
  rw [hPrev,hNext]
  have h := ginibreRingRadialAngularFactor_sub_one_eq hL Y i
  rw [show ((Y p)⁻¹ * Y i).val - 1 + ((Y (finRotate (n + 1) i))⁻¹ * Y i).val - 1 =
    ((Y p)⁻¹ * Y i).val - 1 + (((Y (finRotate (n + 1) i))⁻¹ * Y i).val - 1) by abel]
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

theorem crossoverCompactClosedDefectAngularWeight_eq_increments {n k : ℕ}
    (hL : 3 ≤ n+1) (D : Finset (J[n])) (W : ℕ) (c q : ℝ) (x : Fin n → U[k]) :
    crossoverCompactClosedDefectAngularWeight D W c q x =
      crossoverCompactAngularSectorEnvelope D W c q (ginibreClosedIncrements x) := by
  classical
  let γ := ginibreClosedIncrements x
  let Y := ginibreClosedHeightReadout (1 : U[k]) γ
  have hγ (i : J[n]) : ginibreRingAngularIncrement Y i = γ i :=
    congrFun (ginibreCyclicHeightIncrements_readout (1 : U[k]) γ (ginibreOrderedFinProduct_closedIncrements x)) i
  have hY : ginibreRingAngularIncrement Y = γ := funext hγ
  have hDet (i : J[n]) : ginibreRingRadialAngularFactor Y i = crossoverCompactAngularSiteOfIncrements γ i := by
    rw [ginibreRingRadialAngularFactor_eq_crossoverCompactIncrements hL Y i, hY]
  have hGap (i : J[n]) : ginibreRingAngularGap Y i =
      ginibreAngularStepEnergy (γ ((finRotate (n+1)).symm i)) + ginibreAngularStepEnergy (γ i) := by
    rw [ginibreRingAngularGap_eq_energies, hγ, hγ]
  unfold crossoverCompactClosedDefectAngularWeight crossoverCompactAngularSectorEnvelope
  by_cases hx : x ∈ crossoverCompactClosedDefectSector D q
  · rw [indicator_of_mem hx, indicator_of_mem (show γ ∈ {y | ∀ i, i ∈ D ↔ q ≤ ginibreAngularStepEnergy (y i)} from hx)]
    congr 1
    unfold crossoverOrdinaryIntactAngularWeight crossoverCompactDamagedPairSet
    exact Finset.prod_congr rfl fun i _ => by
      change (if _ then Real.exp (-c * (W:ℝ) * ginibreRingAngularGap Y i) else ‖(ginibreRingRadialAngularFactor Y i).det‖^W) = _
      rw [hGap,hDet]
  · rw [indicator_of_notMem hx, indicator_of_notMem
      (show γ ∉ {y | ∀ i, i ∈ D ↔ q ≤ ginibreAngularStepEnergy (y i)} from hx)]

set_option maxHeartbeats 1900000 in
theorem crossoverCompactAngularSectorEnvelope_rotate {n k : ℕ}
    (s : J[n]) (D : Finset (J[n])) (W : ℕ) (c q : ℝ) (x : J[n] → U[k]) :
    crossoverCompactAngularSectorEnvelope (D.map (finCycle s).symm.toEmbedding) W c q (x ∘ finCycle s) =
      crossoverCompactAngularSectorEnvelope D W c q x := by
  classical
  let e := finCycle s
  let D' := D.map e.symm.toEmbedding
  let p := (finRotate (n+1)).symm
  have hMem (i : J[n]) : i ∈ D' ↔ e i ∈ D := by simp [D']
  have hComm (i : J[n]) : e (p i) = p (e i) := by
    simp only [p, e, finCycle_apply, finRotate_symm_apply]
    abel
  have hPairs (i : J[n]) : i ∈ crossoverCompactDamagedPairSet D' ↔ e i ∈ crossoverCompactDamagedPairSet D := by
    simp only [crossoverCompactDamagedPairSet, crossoverPositiveRegularEdges, Finset.mem_sdiff,
      Finset.mem_univ, true_and, Finset.mem_filter, ← hComm i, hMem, p]
  have hSector : (∀ i, i ∈ D' ↔ q ≤ ginibreAngularStepEnergy ((x ∘ e) i)) ↔
      ∀ i, i ∈ D ↔ q ≤ ginibreAngularStepEnergy (x i) := by
    simp only [Function.comp_apply,hMem]
    exact e.forall_congr_right (q := fun i => i ∈ D ↔ q ≤ ginibreAngularStepEnergy (x i))
  have hSite (i : J[n]) : crossoverCompactAngularSiteOfIncrements (x ∘ e) i =
      crossoverCompactAngularSiteOfIncrements x (e i) := by
    simp only [crossoverCompactAngularSiteOfIncrements, Function.comp_apply, ← hComm i, p]
  let S (T : Finset (J[n])) : Set (J[n] → U[k]) :=
    {y | ∀ i, i ∈ T ↔ q ≤ ginibreAngularStepEnergy (y i)}
  change (S D').indicator _ (x ∘ e) = (S D).indicator _ x
  by_cases hx : x ∈ S D
  · have hx' : x ∘ e ∈ S D' := hSector.mpr hx
    rw [indicator_of_mem hx', indicator_of_mem hx]
    congr 1
    refine (Finset.prod_congr rfl (fun i _ => ?_)).trans (Equiv.prod_comp e _)
    change (if i ∈ crossoverCompactDamagedPairSet D' then _ else _) =
      (if e i ∈ crossoverCompactDamagedPairSet D then _ else _)
    simp only [Function.comp_apply, ← hComm i, hSite i, hPairs i, p]
  · have hx' : x ∘ e ∉ S D' := fun h => hx (hSector.mp h)
    rw [indicator_of_notMem hx', indicator_of_notMem hx]

theorem lintegral_crossoverCompactClosedIncrements_cycle (k n : ℕ) (s : J[n])
    (f : (J[n] → ComplexUnitary (Fin k)) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Fin n → ComplexUnitary (Fin k), f (ginibreClosedIncrements x ∘ finCycle s)
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) =
    ∫⁻ x : Fin n → ComplexUnitary (Fin k), f (ginibreClosedIncrements x)
      ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k)) := by
  cases n with
  | zero =>
    have hs : finCycle s = Equiv.refl (Fin 1) := Equiv.ext fun i => @Subsingleton.elim (Fin 1) inferInstance _ i
    rw [hs]
    rfl
  | succ n =>
    rw [finCycle_eq_finRotate_iterate]
    have hIter (j : ℕ) :
        (∫⁻ x : Fin (n+1) → ComplexUnitary (Fin k),
          f (ginibreClosedIncrements x ∘ (finRotate (n+2))^[j])
          ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k))) =
        ∫⁻ x : Fin (n+1) → ComplexUnitary (Fin k), f (ginibreClosedIncrements x)
          ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k)) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        let g (y : Fin (n+2) → ComplexUnitary (Fin k)) := f (y ∘ (finRotate (n+2))^[j])
        have hg : Measurable g := hf.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
        calc
          _ = ∫⁻ x : Fin (n+1) → ComplexUnitary (Fin k),
              g (ginibreClosedIncrements x ∘ finRotate (n+2))
              ∂Measure.pi (fun _ => complexUnitaryHaar (Fin k)) := by
            apply lintegral_congr
            intro x
            congr 1
            funext i
            simp only [Function.comp_apply, Function.iterate_succ_apply']
          _ = _ := (lintegral_crossoverCompactClosedIncrements_rotate k n g hg).trans ih
    exact hIter s.val

end NHBandPoisson
