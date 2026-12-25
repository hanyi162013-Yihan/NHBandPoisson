module

public import NHBandPoisson.CrossoverCompactDefectSectorPrecision
public import NHBandPoisson.CrossoverCompactDefectHaarTail

/-! A removed increment is incident to two damaged pairs. The
remaining pair action pays the cost of that increment and permits
the closing group coordinate to be eliminated. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l + 1)
local notation "U[" k "]" => ComplexUnitary (Fin k)

set_option maxHeartbeats 1700000 in
theorem two_mul_sum_angularStepEnergy_le_sum_damaged_pairs {l k : ℕ}
    (S : Finset (J[l])) (Y : J[l] → U[k]) :
    2 * (∑ i ∈ S, ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)) ≤
      ∑ i ∈ Finset.univ \ crossoverPositiveRegularEdges S, ginibreRingAngularGap Y i := by
  classical
  let D := Finset.univ \ crossoverPositiveRegularEdges S
  let p := (finRotate (l + 1)).symm
  let a (i : J[l]) := ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)
  let b (i : J[l]) := if i ∈ S then a i else 0
  have hD (i : J[l]) (hi : p i ∈ S ∨ i ∈ S) : i ∈ D := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h
    have hI : p i ∉ S ∧ i ∉ S := by
      simpa only [crossoverPositiveRegularEdges, Finset.mem_filter, Finset.mem_univ, true_and, p] using h
    exact hi.elim hI.1 hI.2
  have hSum : (∑ i, b i) = ∑ i ∈ S, a i := by simp [b, Finset.sum_ite_mem]
  have hPoint (i : J[l]) : b (p i) + b i ≤ if i ∈ D then ginibreRingAngularGap Y i else 0 := by
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi, ginibreRingAngularGap_eq_energies]
      have hB (j : J[l]) : b j ≤ a j := by
        unfold b
        split_ifs
        · exact le_rfl
        · exact ginibreAngularStepEnergy_nonneg _
      exact add_le_add (hB (p i)) (hB i)
    · have hp : p i ∉ S := fun h => hi (hD i (Or.inl h))
      have hI : i ∉ S := fun h => hi (hD i (Or.inr h))
      simp only [b, ite_eq_right hp, ite_eq_right hI, ite_eq_right hi, zero_add, le_rfl]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (J[l]))) fun i _ => hPoint i
  simpa only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_add_distrib, Equiv.sum_comp p b,
    ← two_mul, hSum, D, a] using h

theorem exp_neg_damaged_pairs_le_prod_angularStepEnergy {l k : ℕ}
    (S : Finset (J[l])) (Y : J[l] → U[k]) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(t/2) * (∑ i ∈ Finset.univ \ crossoverPositiveRegularEdges S, ginibreRingAngularGap Y i)) ≤
      ∏ i ∈ S, Real.exp (-t * ginibreAngularStepEnergy (ginibreRingAngularIncrement Y i)) := by
  rw [← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (two_mul_sum_angularStepEnergy_le_sum_damaged_pairs S Y)
    (show 0 ≤ t/2 by positivity)
  linarith only [h]

theorem prod_crossoverCompactDamagedStep_closedIncrements_le {k l : ℕ}
    (S : Finset (Fin l)) (x : Fin l → U[k]) {t δ : ℝ} (ht : 0 ≤ t)
    (hLast : δ ≤ ginibreAngularStepEnergy (ginibreClosedIncrements x (Fin.last l))) :
    (∏ i ∈ insert (Fin.last l) (S.image Fin.castSucc), crossoverCompactDamagedStep k t δ (ginibreClosedIncrements x i)) ≤
      ENNReal.ofReal (Real.exp (-t*δ)) * ∏ i ∈ S, crossoverCompactDamagedStep k t δ (x i) := by
  classical
  have hLast' : Fin.last l ∉ S.image Fin.castSucc := by
    simp only [Finset.mem_image,not_exists]
    intro i hi
    exact Fin.castSucc_ne_last i hi.2
  rw [Finset.prod_insert hLast', Finset.prod_image (fun i _ j _ h => Fin.castSucc_injective _ h)]
  simp only [ginibreClosedIncrements, Fin.snoc_castSucc]
  apply mul_le_mul' _ le_rfl
  let u := ginibreClosedIncrements x (Fin.last l)
  change crossoverCompactDamagedStep k t δ u ≤ _
  unfold crossoverCompactDamagedStep
  rw [indicator_of_mem (show u ∈ {v : U[k] | δ ≤ ginibreAngularStepEnergy v} from hLast), ginibreHaarAngularStep]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonpos_left hLast (neg_nonpos.mpr ht)

end NHBandPoisson
