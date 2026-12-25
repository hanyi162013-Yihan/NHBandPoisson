module

public import NHBandPoisson.GinibreRankOnePalmWindowMoment

/-! The original right one-point Haar law can be read directly on the
simplex of physical block masses. The lattice-profile law is its image. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal ComplexOrder

namespace NHBandPoisson

variable {l n m : ℕ}
local notation "J" => Fin (l+1)
local notation "R" => Fin 1⊕Fin m

def ginibreRankOneHaarMassMeasure (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    Measure (J→ℝ) :=
  ((complexUnitaryHaar R).withDensity (crossoverRankOneHaarProfileWeight d q a)).map
    (crossoverRankOneSchurBlockMass d)

def ginibreRankOneHaarMassPalm (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    Measure (J→ℝ) :=
  let μ := ginibreRankOneHaarMassMeasure d q a
  (μ univ)⁻¹ • μ

theorem map_ginibreRankOneHaarMassMeasure_eq_lattice (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    (ginibreRankOneHaarMassMeasure d q a).map crossoverRankOneLatticeProfileOfMasses=
      crossoverRankOneHaarLatticeProfileMeasure d q a := by
  unfold ginibreRankOneHaarMassMeasure crossoverRankOneHaarLatticeProfileMeasure
  exact Measure.map_map measurable_crossoverRankOneLatticeProfileOfMasses
    (measurable_crossoverRankOneSchurBlockMass d)

theorem ginibreRankOneHaarMassMeasure_univ (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    ginibreRankOneHaarMassMeasure d q a univ=crossoverRankOneHaarLatticeProfileMeasure d q a univ := by
  rw [← map_ginibreRankOneHaarMassMeasure_eq_lattice,Measure.map_apply
    measurable_crossoverRankOneLatticeProfileOfMasses MeasurableSet.univ,preimage_univ]

theorem map_ginibreRankOneHaarMassPalm_eq_lattice (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    (ginibreRankOneHaarMassPalm d q a).map crossoverRankOneLatticeProfileOfMasses=
      crossoverRankOneHaarLatticePalmMeasure d q a := by
  unfold ginibreRankOneHaarMassPalm crossoverRankOneHaarLatticePalmMeasure
  rw [Measure.map_smul _ measurable_crossoverRankOneLatticeProfileOfMasses.aemeasurable,
    ginibreRankOneHaarMassMeasure_univ,map_ginibreRankOneHaarMassMeasure_eq_lattice]

theorem isProbabilityMeasure_ginibreRankOneHaarMassPalm_of_density_ne_zero
    (l n : ℕ) (a : ℂ) (ha : crossoverRankOneSpectralDensity l n a≠0) :
    let d := crossoverRankOneRingLayout l n
    let p := schurFlagRingPivots d (by omega : 1≤1+n)
    IsProbabilityMeasure (ginibreRankOneHaarMassPalm d p a) := by
  intro d p
  apply (Measure.isProbabilityMeasure_map_iff measurable_crossoverRankOneLatticeProfileOfMasses.aemeasurable).mp
  rw [map_ginibreRankOneHaarMassPalm_eq_lattice]
  exact isProbabilityMeasure_crossoverRankOneHaarLatticePalmMeasure_of_density_ne_zero l n a ha

theorem ae_ginibreRankOneHaarMassPalm_simplex (d : R≃Site (1+n) (l+1))
    (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d)) (a : ℂ) :
    ∀ᵐ x ∂ginibreRankOneHaarMassPalm d q a,(∀ i,0<x i) ∧ ∑ i,x i=1 := by
  unfold ginibreRankOneHaarMassPalm ginibreRankOneHaarMassMeasure
  apply Measure.ae_smul_measure
  have hSet : MeasurableSet {x : J→ℝ | (∀ i,0<x i) ∧ ∑ i,x i=1} := by
    rw [show {x : J→ℝ | (∀ i,0<x i) ∧ ∑ i,x i=1}=
      (⋂ i, {x | 0<x i})∩{x | ∑ i,x i=1} by ext x; simp]
    exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_eq_fun (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i) measurable_const)
  rw [ae_map_iff (measurable_crossoverRankOneSchurBlockMass d).aemeasurable hSet]
  apply (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous _ _))
  filter_upwards [ae_schurFlagRingBlockMass_posDef d (by omega : 0<1+n) (by omega : 1≤1+n)] with u hu
  exact ⟨crossoverRankOneSchurBlockMass_pos d u hu,sum_crossoverRankOneSchurBlockMass d u⟩

end NHBandPoisson
