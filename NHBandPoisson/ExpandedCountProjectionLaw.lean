module

public import NHBandPoisson.ExpandedCountProjection
public import NHBandPoisson.DilatedPoissonBorelCounts
public import NHBandPoisson.BorelWindowDilationArea

/-! Joint Borel window counts of a homogeneous planar Poisson process.
Each nonempty pattern gives an independent Poisson variable. Its mean
is the intensity times the area of the corresponding membership region. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

open PlanarPoissonSample

variable {I : Type*} [Fintype I]

def expandedPoissonRegionLaw (p : ℝ) (B : I → Set ℂ) : Measure (I → ℕ) :=
  (Measure.pi (fun J : WindowMembershipPatterns I ↦
    poissonMeasure (p.toNNReal * (volume (windowMembershipRegion B J.val)).toNNReal))).map
      windowCountsOfMembershipCounts

instance (p : ℝ) (B : I → Set ℂ) : IsProbabilityMeasure (expandedPoissonRegionLaw p B) := by
  unfold expandedPoissonRegionLaw
  exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem expandedPoissonRegionLaw_one {B : I → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i)) :
    expandedPoissonRegionLaw 1 B = borelWindowCountVectorLaw B := by
  rw [borelWindowCountVectorLaw_eq_membershipProduct hB hb]
  simp [expandedPoissonRegionLaw, planarPoissonWindowCountVectorLaw]

/-- A dilation pulls each membership region back to the corresponding
region for the pulled-back windows. Its area scales by the intensity. -/
theorem expandedPoissonRegionLaw_eq_map (p : Ioi (0:ℝ)) {B : I → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hb : ∀ i, Bornology.IsBounded (B i)) :
    expandedPoissonRegionLaw p B =
      (proportionalPlanarPoissonLaw p : Measure PlanarVagueMeasure).map
        (planarVagueWindowCountVector B) := by
  let r := inverseSqrtScale p
  let U (i : I) := (fun z : ℂ ↦ (r:ℝ) • z) ⁻¹' (B i)
  have hU (i : I) : MeasurableSet (U i) := measurable_const_smul _ (hB i)
  have hu (i : I) : Bornology.IsBounded (U i) :=
    isBounded_smul_preimage_of_pos r.property (hb i)
  have hr : (((r:ℝ)^2)⁻¹) = (p:ℝ) := by
    change (((Real.sqrt (p:ℝ))⁻¹)^2)⁻¹ = _
    rw [inv_pow, inv_inv, Real.sq_sqrt p.property.le]
  have hA (J : WindowMembershipPatterns I) :
      (volume (windowMembershipRegion U J.val)).toNNReal =
        (p:ℝ).toNNReal * (volume (windowMembershipRegion B J.val)).toNNReal := by
    apply NNReal.eq
    change volume.real ((fun z : ℂ ↦ (r:ℝ) • z) ⁻¹' windowMembershipRegion B J.val) =
      ((p:ℝ).toNNReal:ℝ) * volume.real (windowMembershipRegion B J.val)
    rw [volumeReal_smul_preimage r.property (measurableSet_windowMembershipRegion hB _),
      Real.coe_toNNReal _ p.property.le, hr]
  unfold proportionalPlanarPoissonLaw
  rw [map_dilatedUnitPlanarPoissonLaw_planarVagueWindowCountVector r B hB,
    borelWindowCountVectorLaw_eq_membershipProduct hU hu]
  unfold expandedPoissonRegionLaw planarPoissonWindowCountVectorLaw
  simp_rw [hA]

end NHBandPoisson
