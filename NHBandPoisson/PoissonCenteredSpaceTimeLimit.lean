module

public import NHBandPoisson.PoissonCenteredSpaceTimeEmpirical
public import Mathlib.Topology.Instances.Real.Lemmas

/-! The joint empirical measure of switch fractions and displacements
converges to uniform time times the fixed mark intensity. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option synthInstance.maxSize 1024

def countableBasisIntersection (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    (U : Finset (countableBasis X)) : Set X :=
  ⋂ u ∈ U, (u : Set X)

theorem isOpen_countableBasisIntersection {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : Finset (countableBasis X)) : IsOpen (countableBasisIntersection X U) :=
  isOpen_biInter_finset fun u _ ↦ isOpen_of_mem_countableBasis u.property

theorem countableBasisIntersection_union {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U V : Finset (countableBasis X)) :
    countableBasisIntersection X (U ∪ V) = countableBasisIntersection X U ∩ countableBasisIntersection X V := by
  ext x
  simp only [countableBasisIntersection,mem_iInter,Finset.mem_union,mem_inter_iff,or_imp,forall_and]

def centeredSpaceTimeRectangles : Set (Set SegmentSwitchMark) :=
  {S | ∃ a b : ℝ, ∃ U : Finset (countableBasis (ℂ × ℂ)),
    S = Ioo a b ×ˢ countableBasisIntersection (ℂ × ℂ) U}

theorem isPiSystem_centeredSpaceTimeRectangles : IsPiSystem centeredSpaceTimeRectangles := by
  intro A hA B hB _
  obtain ⟨a,b,U,rfl⟩ := hA
  obtain ⟨c,d,V,rfl⟩ := hB
  exact ⟨max a c,min b d,U ∪ V,by rw [Set.prod_inter_prod,Ioo_inter_Ioo,countableBasisIntersection_union]⟩

theorem measurableSet_of_mem_centeredSpaceTimeRectangles {S : Set SegmentSwitchMark}
    (hS : S ∈ centeredSpaceTimeRectangles) : MeasurableSet S := by
  obtain ⟨a,b,U,rfl⟩ := hS
  exact measurableSet_Ioo.prod (isOpen_countableBasisIntersection U).measurableSet

theorem exists_centeredSpaceTimeRectangle_in_open {G : Set SegmentSwitchMark}
    (hG : IsOpen G) {x : SegmentSwitchMark} (hx : x ∈ G) :
    ∃ S ∈ centeredSpaceTimeRectangles, S ∈ 𝓝 x ∧ S ⊆ G := by
  have hBasis := Real.isTopologicalBasis_Ioo_rat.prod (isBasis_countableBasis (ℂ × ℂ))
  obtain ⟨S,⟨A,hA,B,hB,rfl⟩,hxS,hSG⟩ := hBasis.exists_subset_of_mem_open hx hG
  simp only [mem_iUnion,mem_singleton_iff] at hA
  obtain ⟨a,b,_,rfl⟩ := hA
  have he : countableBasisIntersection (ℂ × ℂ) {⟨B,hB⟩} = B := by
    simp [countableBasisIntersection]
  refine ⟨Ioo (a:ℝ) b ×ˢ B,⟨(a:ℝ),(b:ℝ),{⟨B,hB⟩},by rw [he]⟩,?_,hSG⟩
  exact (isOpen_Ioo.prod (isOpen_of_mem_countableBasis hB)).mem_nhds hxS

theorem ae_tendsto_poissonCenteredSpaceTimeEmpiricalMeasure :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ poissonCenteredSpaceTimeEmpiricalMeasure r p) atTop
      (𝓝 centeredSwitchSpaceTimeIntensity) := by
  let K := countableBasisIntersection (ℂ × ℂ)
  have hK (U : Finset (countableBasis (ℂ × ℂ))) : MeasurableSet (K U) :=
    (isOpen_countableBasisIntersection U).measurableSet
  filter_upwards [ae_tendsto_poissonCenteredMarkRate_family K hK,
    ae_tendsto_poissonCenteredMarkEmpiricalMeasure,ae_tendsto_radialSpectralPoint_dist_atTop 0,
    ae_map_fst_poissonCenteredLineSwitchMeasure,ae_poissonLineSwitchObservation_measure_eq_count]
    with p hRate hMass hRad hProj hOrig
  have hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop := by
    simpa only [dist_zero_right] using hRad
  refine tendsto_finiteMeasure_of_tendsto_on_piSystem centeredSwitchSpaceTimeIntensity_nonzero ?_
    isPiSystem_centeredSpaceTimeRectangles (fun _ ↦ measurableSet_of_mem_centeredSpaceTimeRectangles)
    (fun _ hG _ hx ↦ exists_centeredSpaceTimeRectangle_in_open hG hx) ?_
  · simpa only [poissonCenteredSpaceTimeEmpiricalMeasure_mass,centeredSwitchSpaceTimeIntensity_mass] using hMass.mass
  · rintro _ ⟨a,b,U,rfl⟩
    apply NNReal.tendsto_coe.mp
    exact tendsto_poissonCenteredSpaceTimeEmpiricalMeasure_real_Ioo hP (hProj.trans hOrig)
      (hK U) (hRate U) a b

end NHBandPoisson.PlanarPoissonSample
