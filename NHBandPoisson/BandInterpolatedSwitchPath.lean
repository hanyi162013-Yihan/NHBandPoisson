module

public import NHBandPoisson.BulkGeometricSwitchTimeTests
public import NHBandPoisson.MeasurableNearestTieCount
public import NHBandPoisson.PoissonInterpolatedSwitchPath
public import NHBandPoisson.PoissonSwitchVarianceRealLength

/-! Both matrix views have a continuous interpolant of the centered
cumulative switch count at integer unfolded observation times. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

open PlanarPoissonSample

def bandSegmentSwitchCountAtNat {W L : ℕ} (s : ℝ) (z : ℂ) (j : ℕ) (A : BandMatrix W L) (v : Bool) : ℝ :=
  ((bandSegmentTieTimes s z (j:ℝ) (cutPairView A v)).ncard:ℝ)

theorem measurable_real_ncard_bandSegmentTieTimes {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v : Bool) :
    Measurable (fun A : BandMatrix W L ↦ ((bandSegmentTieTimes s z r (cutPairView A v)).ncard:ℝ)) := by
  have hX (i : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ bandSegmentUnfoldedPoints s z (cutPairView A v) i) :=
    (measurable_pi_apply i).comp ((measurable_unfoldedRingEigenvalues s z).comp (measurable_cutPairView W L v))
  exact (Measurable.of_discrete : Measurable (fun n : ℕ ↦ (n:ℝ))).comp
    (measurable_ncard_nearestTieTimes_inter_Ioo hX r)

theorem measurable_bandSegmentSwitchCountAtNat {W L : ℕ} (s : ℝ) (z : ℂ) (j : ℕ) (v : Bool) :
    Measurable (fun A : BandMatrix W L ↦ bandSegmentSwitchCountAtNat s z j A v) :=
  measurable_real_ncard_bandSegmentTieTimes s z (j:ℝ) v

@[simp] theorem bandSegmentSwitchCountAtNat_zero {W L : ℕ} (s : ℝ) (z : ℂ)
    (A : BandMatrix W L) (v : Bool) : bandSegmentSwitchCountAtNat s z 0 A v = 0 := by
  simp [bandSegmentSwitchCountAtNat,bandSegmentTieTimes]

def bandJointInterpolatedCenteredSwitchPath {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : C(unitInterval, ℝ) :=
  let X (j : ℕ) := bandSegmentSwitchCountAtNat s z (j+1) A v-bandSegmentSwitchCountAtNat s z j A v-4/Real.pi
  ⟨fun t ↦ unitMeshInterpolation r X ((t:ℝ)*(r:ℝ))/Real.sqrt (r:ℝ),
    ((continuous_unitMeshInterpolation r X).comp
      (continuous_subtype_val.mul continuous_const)).div_const _⟩

theorem measurable_bandJointInterpolatedCenteredSwitchPath {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointInterpolatedCenteredSwitchPath (W:=W) (L:=L) s z r) := by
  refine Measurable.of_eval fun v ↦ ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  change Measurable (fun A : BandMatrix W L ↦ unitMeshInterpolation r
    (fun j ↦ bandSegmentSwitchCountAtNat s z (j+1) A v-bandSegmentSwitchCountAtNat s z j A v-4/Real.pi)
    ((t:ℝ)*(r:ℝ))/Real.sqrt (r:ℝ))
  unfold unitMeshInterpolation
  refine (Finset.measurable_fun_sum _ (fun j _ ↦ ?_)).div_const _
  exact (((measurable_bandSegmentSwitchCountAtNat s z (j+1) v).sub
    (measurable_bandSegmentSwitchCountAtNat s z j v)).sub_const _).const_mul _

theorem bandJointInterpolatedCenteredSwitchPath_eq_of_counts {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) (p : State)
    (hCount : ∀ j ≤ r, bandSegmentSwitchCountAtNat s z j A v = poissonLineSwitchCountReal (j:ℝ) p)
    (hUnit : ∀ j : ℕ, poissonLineSwitchCountReal ((j+1:ℕ):ℝ) p-
      poissonLineSwitchCountReal (j:ℝ) p = (poissonUnitSwitchCount (j:ℝ) p:ℝ)) :
    bandJointInterpolatedCenteredSwitchPath s z r A v = poissonInterpolatedCenteredSwitchPath r p := by
  ext t
  change unitMeshInterpolation r
    (fun j ↦ bandSegmentSwitchCountAtNat s z (j+1) A v-bandSegmentSwitchCountAtNat s z j A v-4/Real.pi)
    ((t:ℝ)*(r:ℝ))/Real.sqrt (r:ℝ) =
    unitMeshInterpolation r (fun j ↦ centeredPoissonUnitSwitchCount (j:ℝ) p)
      ((t:ℝ)*(r:ℝ))/Real.sqrt (r:ℝ)
  unfold unitMeshInterpolation
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j+1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
  change unitMeshWeight _ j *
    (bandSegmentSwitchCountAtNat s z (j+1) A v-bandSegmentSwitchCountAtNat s z j A v-4/Real.pi) = _
  rw [hCount (j+1) hj',hCount j ((Nat.le_succ _).trans hj'),hUnit]
  rfl

end NHBandPoisson
