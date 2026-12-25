module

public import NHBandPoisson.PoissonJointArrivalTails
public import NHBandPoisson.PeriodicNearestProfileCountConditioning

/-! Finite-dimensional radial arrival tails after imposing any
condition on a fixed finite family of Borel window counts. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal Classical

namespace NHBandPoisson.MarkedPoissonSample

theorem law_spectralWindowCountVector_eq_membershipProduct {I : Type*} [Fintype I]
    {B : I → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (T : Set (I → ℕ)) :
    law {x | (fun i ↦ spectralWindowCount (B i) x) ∈ T} =
      planarPoissonWindowCountVectorLaw (fun J : PlanarPoissonSample.WindowMembershipPatterns I ↦
        PlanarPoissonSample.windowMembershipRegion B J.val)
        {k | PlanarPoissonSample.windowCountsOfMembershipCounts k ∈ T} := by
  let F (y : PlanarPoissonSample.State) (i : I) := PlanarPoissonSample.borelWindowCount (B i) y
  have hF : Measurable F := Measurable.of_eval (fun i ↦ PlanarPoissonSample.measurable_borelWindowCount (hB i))
  have hT : MeasurableSet T := MeasurableSet.of_discrete
  change law ((F ∘ forgetLocations) ⁻¹' T) = _
  rw [← Measure.map_apply (hF.comp measurable_forgetLocations) hT,
    ← Measure.map_map hF measurable_forgetLocations, map_law_forgetLocations]
  change PlanarPoissonSample.borelWindowCountVectorLaw B T = _
  rw [PlanarPoissonSample.borelWindowCountVectorLaw_eq_membershipProduct hB hBb,
    Measure.map_apply Measurable.of_discrete hT]
  rfl

open PlanarPoissonSample in
theorem cond_law_radialArrivalGe_eq_membershipProduct {q : ℕ} {I : Type*} [Fintype I]
    {B : Fin q → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (C : Set (Fin q → ℕ)) (r : I → ℕ) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    let E := poissonSpectralCountVectorEvent B C
    let D : Fin q ⊕ I → Set ℂ := Sum.elim B (fun i ↦ radialArea ⁻¹' Iio (t i))
    (cond law E) {x | ∀ i, t i ≤ radialAreaArrival (forgetLocations x) (r i)} =
      (law E)⁻¹ *
        planarPoissonWindowCountVectorLaw (fun J : WindowMembershipPatterns (Fin q ⊕ I) ↦
          windowMembershipRegion D J.val)
          {k | (fun j ↦ windowCountsOfMembershipCounts k (Sum.inl j)) ∈ C ∧
            ∀ i, windowCountsOfMembershipCounts k (Sum.inr i) ≤ r i} := by
  intro E D
  let F (x : State) (i : Fin q ⊕ I) := spectralWindowCount (D i) x
  let T : Set (Fin q ⊕ I → ℕ) := {u | (fun j ↦ u (Sum.inl j)) ∈ C ∧ ∀ i, u (Sum.inr i) ≤ r i}
  have hD : ∀ i, MeasurableSet (D i) := by
    intro i
    cases i with
    | inl i => exact hB i
    | inr i => exact continuous_radialArea.measurable measurableSet_Iio
  have hDb : ∀ i, Bornology.IsBounded (D i) := by
    intro i
    cases i with
    | inl i => exact hBb i
    | inr i =>
      change Bornology.IsBounded (radialArea ⁻¹' Iio (t i))
      rw [radialArea_preimage_Iio (ht i)]
      exact isBounded_ball
  have hE : MeasurableSet E := measurableSet_poissonSpectralCountVectorEvent hB C
  have hTail (i : I) : ∀ᵐ x ∂law, t i ≤ radialAreaArrival (forgetLocations x) (r i) ↔ F x (Sum.inr i) ≤ r i :=
    ae_of_ae_map measurable_forgetLocations.aemeasurable
      (map_law_forgetLocations.symm ▸ ae_radialAreaArrival_ge_iff_count (ht i) (r i))
  have hEvent :
      E ∩ {x | ∀ i, t i ≤ radialAreaArrival (forgetLocations x) (r i)} =ᵐ[law] F ⁻¹' T := by
    filter_upwards [ae_all_iff.mpr hTail] with x hx
    apply propext
    change ((fun j ↦ F x (Sum.inl j)) ∈ C ∧ ∀ i, t i ≤ radialAreaArrival (forgetLocations x) (r i)) ↔
      (fun j ↦ F x (Sum.inl j)) ∈ C ∧ ∀ i, F x (Sum.inr i) ≤ r i
    exact and_congr_right (fun _ ↦ forall_congr' hx)
  rw [cond_apply hE, measure_congr hEvent]
  exact congrArg ((law E)⁻¹ * ·) (law_spectralWindowCountVector_eq_membershipProduct hD hDb T)

end NHBandPoisson.MarkedPoissonSample
