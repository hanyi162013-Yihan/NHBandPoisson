module

public import NHBandPoisson.BulkGrowingRawSwitchMaximum
public import NHBandPoisson.PoissonRawSwitchUpperMaximum

/-! The largest upward deviation of both actual matrix count
profiles converges to the same absolute Gaussian variable. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointRawCenteredSwitchUpperMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  unitDyadicUpperMaximum (bandJointRawCenteredSwitchProfile s z r A v)

theorem measurable_bandJointRawCenteredSwitchUpperMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointRawCenteredSwitchUpperMaximum (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ measurable_unitDyadicUpperMaximum
    (fun m i ↦ measurable_bandJointRawCenteredSwitchProfile_eval s z r v (unitDyadicGrid m i))

theorem bandJointRawCenteredSwitchUpperMaximum_eq_csSup {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointRawCenteredSwitchUpperMaximum s z r A v =
      sSup (range fun t : unitInterval ↦ bandJointRawCenteredSwitchProfile s z r A v t) := by
  apply unitDyadicUpperMaximum_eq_csSup
  · simp [bandJointRawCenteredSwitchProfile,bandSegmentTieTimes,show ((0:unitInterval):ℝ) = 0 by rfl]
  · exact exists_abs_bandJointRawCenteredSwitchProfile_bound s z r A v hFin
  · exact tendsto_bandJointRawCenteredSwitchProfile_dyadicLower s z r A v hFin

def bandJointRawCenteredSwitchUpperMaximumLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointRawCenteredSwitchUpperMaximum s z r)

def poissonDiagonalSwitchUpperMaximumLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonSwitchGaussianLimitLaw.map (fun (x : ℝ) (_ : Bool) ↦ |x|)

theorem exists_tendsto_bandGrowingRawSwitchUpperMaximumLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    (hDensity : ∃ c > (0:ℝ), ∀ n, c ≤ bulkMeanDensityLimit (W n) (z n)) :
    let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ r : ℕ → ℕ, (∀ n, 0 < r n) ∧ Tendsto r atTop atTop ∧
      Tendsto (fun n ↦ (r n:ℝ)/s n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ bandJointRawCenteredSwitchUpperMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchUpperMaximumLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) := unitDyadicUpperMaximum (g v)
  let U (f : C(unitInterval, ℝ)) := max 0 (unitIntervalSupremum f)
  let d (x : ℝ) (_ : Bool) := x
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := U f
  have hU : Continuous U := continuous_const.max continuous_unitIntervalSupremum
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := hd.comp hU
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawCenteredSwitchUpperMaximum _ _ _
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/2,half_pos hε,fun g f hg ↦ ?_⟩
    apply lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).mpr fun v ↦ ?_) (half_lt_self hε)
    rw [dist_comm,Real.dist_eq]
    exact abs_unitDyadicUpperMaximum_sub_le (half_pos hε).le (fun t ↦ (hg v t).le)
  have hEq : poissonSwitchBrownianPathLaw.map T = poissonDiagonalSwitchUpperMaximumLaw := by
    have h := congrArg (fun P : ProbabilityMeasure ℝ ↦ P.map d)
      poissonSwitchBrownianPathLaw_map_nonnegativeSupremum
    have he := congrArg (fun P : ProbabilityMeasure (Bool → ℝ) ↦ (P:Measure (Bool → ℝ))) h
    change ((poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).map U).map d =
      ((poissonSwitchGaussianLimitLaw:Measure ℝ).map (fun x : ℝ ↦ |x|)).map d at he
    rw [Measure.map_map hd.measurable hU.measurable,Measure.map_map hd.measurable continuous_abs.measurable] at he
    exact ProbabilityMeasure.toMeasure_injective he
  intro s
  rw [← hEq]
  exact exists_tendsto_bandGrowingRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

end NHBandPoisson
