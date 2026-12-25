module

public import NHBandPoisson.PoissonOrderedArrivalLaw

/-! Finite-dimensional upper tails of the arrival times are
expressed through independent Poisson counts of disjoint regions. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem law_jointRadialAreaArrival_ge_countVector {I : Type*} [Fintype I]
    (r : I → ℕ) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    law {x | ∀ i, t i ≤ radialAreaArrival x (r i)} =
      borelWindowCountVectorLaw (fun i ↦ radialArea ⁻¹' Iio (t i)) (univ.pi (fun i ↦ Iic (r i))) := by
  let B (i : I) := radialArea ⁻¹' Iio (t i)
  let F (x : State) (i : I) := borelWindowCount (B i) x
  have hB (i : I) : MeasurableSet (B i) := continuous_radialArea.measurable measurableSet_Iio
  have hF : Measurable F := Measurable.of_eval fun i ↦ measurable_borelWindowCount (hB i)
  have hT : MeasurableSet (univ.pi (fun i ↦ Iic (r i))) :=
    MeasurableSet.univ_pi (fun _ ↦ measurableSet_Iic)
  change law {x | ∀ i, t i ≤ radialAreaArrival x (r i)} = (law.map F) _
  rw [Measure.map_apply hF hT]
  apply measure_congr
  have hA : ∀ᵐ x ∂law, ∀ i, t i ≤ radialAreaArrival x (r i) ↔ F x i ≤ r i :=
    ae_all_iff.mpr fun i ↦ ae_radialAreaArrival_ge_iff_count (ht i) (r i)
  filter_upwards [hA] with x hx
  apply propext
  simp only [mem_preimage, mem_univ_pi, mem_Iic]
  exact forall_congr' hx

theorem law_jointRadialAreaArrival_ge_membershipProduct {I : Type*} [Fintype I]
    (r : I → ℕ) (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) :
    law {x | ∀ i, t i ≤ radialAreaArrival x (r i)} =
      (Measure.pi (fun J : WindowMembershipPatterns I ↦ poissonMeasure
        (radialAreaLebesgue {u | ∀ i, u < t i ↔ i ∈ J.val}).toNNReal))
        {k | ∀ i, windowCountsOfMembershipCounts k i ≤ r i} := by
  let B (i : I) := radialArea ⁻¹' Iio (t i)
  have hB (i : I) : MeasurableSet (B i) := continuous_radialArea.measurable measurableSet_Iio
  have hBb (i : I) : Bornology.IsBounded (B i) := by
    rw [show B i = ball (0 : ℂ) (Real.sqrt (t i / Real.pi)) from radialArea_preimage_Iio (ht i)]
    exact isBounded_ball
  rw [law_jointRadialAreaArrival_ge_countVector r t ht, borelWindowCountVectorLaw_eq_membershipProduct hB hBb,
    Measure.map_apply Measurable.of_discrete (MeasurableSet.univ_pi (fun _ ↦ measurableSet_Iic))]
  have hRates (J : WindowMembershipPatterns I) :
      volume (windowMembershipRegion B J.val) = radialAreaLebesgue {u | ∀ i, u < t i ↔ i ∈ J.val} := by
    have he : windowMembershipRegion B J.val = radialArea ⁻¹' {u | ∀ i, u < t i ↔ i ∈ J.val} := rfl
    have hm : MeasurableSet {u : ℝ | ∀ i, u < t i ↔ i ∈ J.val} := by
      classical
      have hEq : {u : ℝ | ∀ i, u < t i ↔ i ∈ J.val} =
          ⋂ i, (if i ∈ J.val then Iio (t i) else (Iio (t i))ᶜ) := by
        ext u
        simp only [mem_ofPred_eq, mem_iInter]
        apply forall_congr'
        intro i
        by_cases hi : i ∈ J.val <;> simp [hi]
      rw [hEq]
      exact MeasurableSet.iInter fun i ↦ by split <;> first | exact measurableSet_Iio | exact measurableSet_Iio.compl
    rw [radialAreaLebesgue_apply hm, he]
  unfold planarPoissonWindowCountVectorLaw
  simp_rw [hRates]
  congr 1
  ext k
  simp [Pi.le_def]

end NHBandPoisson.PlanarPoissonSample
