module

public import NHBandPoisson.PoissonNearestPartitionLaw
public import Mathlib.Order.Setoid.Basic

/-! The full finite-dimensional nearest-atom law sums the density
measures for every partition of the centers into shared locations. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

def nearestFamilyEquality {J : Type*} (a : J → ℂ) (p : State) : Setoid J :=
  Setoid.ker (fun j ↦ nearestAtomAt (a j) p)

theorem nearestPartitionEvent_quotient_eq {J : Type*} (a : J → ℂ) (s : Setoid J) :
    nearestPartitionEvent a (Quotient.mk s) Quotient.out = {p | nearestFamilyEquality a p = s} := by
  ext p
  let q := Quotient.mk s
  let F := nearestPartitionPositions a (Quotient.out : Quotient s → J) p
  change (Injective F ∧ ∀ j, nearestAtomAt (a j) p = F (q j)) ↔ nearestFamilyEquality a p = s
  constructor
  · rintro ⟨hF, h⟩
    apply Setoid.ext
    intro j k
    change nearestAtomAt (a j) p = nearestAtomAt (a k) p ↔ s j k
    rw [h j, h k]
    exact ⟨fun he ↦ Quotient.exact (hF he), fun hr ↦ congrArg F (Quotient.sound hr)⟩
  · intro h
    have hRel (j k : J) : nearestAtomAt (a j) p = nearestAtomAt (a k) p ↔ s j k := Setoid.ext_iff.mp h j k
    refine ⟨fun u v he ↦ ?_, fun j ↦ ?_⟩
    · have h := Quotient.sound ((hRel u.out v.out).mp he)
      exact (Quotient.out_eq u).symm.trans (h.trans (Quotient.out_eq v))
    · exact (hRel j (q j).out).mpr (Quotient.exact (Quotient.out_eq (q j)).symm)

def nearestFamilyStratumMeasure {J : Type*} [Finite J] (a : J → ℂ) (s : Setoid J) :
    Measure (J → ℂ) :=
  letI := Fintype.ofFinite (Quotient s)
  let q := Quotient.mk s
  ((volume : Measure (Quotient s → ℂ)).withDensity (fun z ↦ ENNReal.ofReal (nearestPartitionDensity a q z))).map
    (fun z j ↦ z (q j))

set_option maxHeartbeats 7800000 in
theorem map_restrict_law_nearestFamily_eq_stratumMeasure {J : Type*} [Finite J]
    (a : J → ℂ) (s : Setoid J) :
    (law.restrict {p | nearestFamilyEquality a p = s}).map (fun p j ↦ nearestAtomAt (a j) p) =
      nearestFamilyStratumMeasure a s := by
  letI := Fintype.ofFinite (Quotient s)
  let q := Quotient.mk s
  let r : Quotient s → J := Quotient.out
  let E := nearestPartitionEvent a q r
  let F := nearestPartitionPositions a r
  let G (p : State) (j : J) := nearestAtomAt (a j) p
  let U (z : Quotient s → ℂ) (j : J) := z (q j)
  have hE : MeasurableSet E := measurableSet_nearestPartitionEvent a q r
  have hU : Measurable U := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (q j)
  have hF : Measurable F := measurable_nearestPartitionPositions a r
  have hAE : G =ᵐ[law.restrict E] U ∘ F := by
    filter_upwards [ae_restrict_mem hE] with p hp
    exact funext hp.2
  have hqr : RightInverse r q := Quotient.out_eq
  have hPred : E = {p | nearestFamilyEquality a p = s} := nearestPartitionEvent_quotient_eq a s
  rw [← hPred]
  change (law.restrict E).map G = _
  rw [Measure.map_congr hAE, ← Measure.map_map hU hF,
    map_restrict_law_nearestPartitionPositions_eq_withDensity a q r hqr]
  rfl

set_option maxHeartbeats 8000000 in
theorem map_law_nearestFamily_eq_measureSum {J : Type*} [Finite J] (a : J → ℂ) :
    law.map (fun p j ↦ nearestAtomAt (a j) p) = Measure.sum (nearestFamilyStratumMeasure a) := by
  haveI : Finite (Setoid J) :=
    Finite.of_injective (fun s : Setoid J ↦ {p : J × J | s p.1 p.2})
      (fun s t h ↦ Setoid.ext fun j k ↦ Set.ext_iff.mp h (j, k))
  let E (s : Setoid J) := {p | nearestFamilyEquality a p = s}
  have hE (s : Setoid J) : MeasurableSet (E s) := by
    rw [show E s = nearestPartitionEvent a (Quotient.mk s) Quotient.out from (nearestPartitionEvent_quotient_eq a s).symm]
    exact measurableSet_nearestPartitionEvent a _ _
  have hDis : Pairwise (Disjoint on E) := fun s t h ↦ disjoint_left.mpr fun p hs ht ↦
    h (hs.symm.trans ht)
  have hAll : ⋃ s, E s = univ := by
    refine eq_univ_of_forall fun p ↦ mem_iUnion.mpr ⟨nearestFamilyEquality a p, rfl⟩
  have h := Measure.restrict_iUnion (μ := law) hDis hE
  rw [hAll, Measure.restrict_univ] at h
  have hF : Measurable (fun p j ↦ nearestAtomAt (a j) p) :=
    measurable_pi_iff.mpr fun j ↦ measurable_nearestAtomAt (a j)
  rw [h, Measure.map_sum hF.aemeasurable]
  exact congrArg Measure.sum (funext (map_restrict_law_nearestFamily_eq_stratumMeasure a))

end NHBandPoisson.PlanarPoissonSample
