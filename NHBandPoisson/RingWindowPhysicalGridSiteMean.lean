module

public import NHBandPoisson.RingWindowFiniteCircleMean
public import NHBandPoisson.RingWindowMassGridReadout

/-! The physical vector is the lattice evaluation of the finite circle
profile. In particular, all its sites are positive with unit mean. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)

theorem ringWindowFiniteCircleMass_map_sites_eq_physical
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) :
    let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
    μ.map (fun f (j : Fin (k+1)) ↦ f (blockCoordinate j:UnitAddCircle)) =
      (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ)) := by
  intro μ
  let E (f : Profile) (i : Fin (k+1)) := f (blockCoordinate i:UnitAddCircle)
  have hE : Measurable E := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have h := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_gridEval m k hk left hU hBulk hCount
      (id : Fin (k+1) → Fin (k+1)))
  let ν := (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ))
  change (ringWindowScaledMassProbability (W := m+2) k left U : Measure C(unitInterval, ℝ)).map
    (E ∘ ringPeriodicPath) = ν.map id at h
  change (((ringWindowScaledMassProbability (W := m+2) k left U : Measure C(unitInterval, ℝ)).map
    ringPeriodicPath).map E) = ν
  rw [Measure.map_map hE continuous_ringPeriodicPath.measurable,h,Measure.map_id]

theorem ae_ringWindowPhysicalBlockMass_site_pos_le_length
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) :
    ∀ᵐ x ∂(ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ)),
      ∀ j, 0 < x j ∧ x j ≤ ((k+1:ℕ):ℝ) := by
  let L := k+1
  let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
  let E (f : Profile) (j : Fin L) := f (blockCoordinate j:UnitAddCircle)
  let S := {x : Fin L → ℝ | ∀ j, 0 < x j ∧ x j ≤ (L:ℝ)}
  let ν := (ringWindowPhysicalBlockMassProbability (m+2) L left U : Measure (Fin L → ℝ))
  have hS : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ ↦ (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
      (measurableSet_le (measurable_pi_apply _) measurable_const)
  have hE : Measurable E := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have hMap : μ.map E = ν := ringWindowFiniteCircleMass_map_sites_eq_physical m k hk left hU hBulk hCount
  change ∀ᵐ x ∂ν, x ∈ S
  rw [← hMap]
  apply (ae_map_iff hE.aemeasurable hS).mpr
  have hPos : ∀ᵐ f ∂μ, ∀ j, 0 < E f j := ae_all_iff.mpr fun j ↦
    ae_ringWindowFiniteCircleMass_site_pos (W := m+2) k left U j
  filter_upwards [hPos,ae_ringWindowFiniteCircleMass_sum_eq_length (W := m+2) k left U] with f hf hSum
  intro j
  refine ⟨hf j,?_⟩
  change (∑ i, E f i) = (L:ℝ) at hSum
  rw [← hSum]
  exact Finset.single_le_sum (fun i _ ↦ (hf i).le) (Finset.mem_univ j)

theorem integral_ringWindowPhysicalBlockMass_site_eq_one
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1)
    (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U) (j : Fin (k+1)) :
    (∫ x, x j ∂(ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U :
      Measure (Fin (k+1) → ℝ))) = 1 := by
  let μ := ((ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath : Measure Profile)
  let E (f : Profile) (i : Fin (k+1)) := f (blockCoordinate i:UnitAddCircle)
  let F (x : Fin (k+1) → ℝ) := x j
  let ν := (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ))
  have hE : Measurable E := measurable_pi_iff.mpr fun _ ↦ (continuous_eval_const _).measurable
  have hF : Measurable F := measurable_pi_apply _
  have hMap : μ.map E = ν := ringWindowFiniteCircleMass_map_sites_eq_physical m k hk left hU hBulk hCount
  change (∫ x, F x ∂ν) = 1
  rw [← hMap,integral_map hE.aemeasurable hF.aestronglyMeasurable]
  exact integral_ringWindowFiniteCircleMass_site_eq_one m k hk left hU hBulk hCount j

end NHBandPoisson
