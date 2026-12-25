module

public import NHBandPoisson.BulkGrowingRawSwitchReadout
public import NHBandPoisson.PoissonRawSwitchMaximum

/-! The maximal deviation of each actual cumulative matrix count
has the same Brownian absolute supremum limit on the growing mesh. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def bandJointRawCenteredSwitchMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool) : ℝ :=
  unitDyadicAbsSup (bandJointRawCenteredSwitchProfile s z r A v)

theorem measurable_bandJointRawCenteredSwitchMaximum {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) :
    Measurable (bandJointRawCenteredSwitchMaximum (W:=W) (L:=L) s z r) :=
  Measurable.of_eval fun v ↦ measurable_unitDyadicAbsSup
    (fun m i ↦ measurable_bandJointRawCenteredSwitchProfile_eval s z r v (unitDyadicGrid m i))

theorem exists_abs_bandJointRawCenteredSwitchProfile_bound {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    ∃ M : ℝ, ∀ t : unitInterval, |bandJointRawCenteredSwitchProfile s z r A v t| ≤ M := by
  let T := nearestTieTimes (bandSegmentUnfoldedPoints s z (cutPairView A v))
  let F (u : ℝ) := ((T ∩ Ioo 0 u).ncard:ℝ)
  let L₀ := 4/Real.pi
  have hL : 0 ≤ L₀ := by unfold L₀; positivity
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hU (t : unitInterval) : (t:ℝ)*(r:ℝ) ≤ r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 hr
  refine ⟨(F (r:ℝ)+L₀*r)/Real.sqrt (r:ℝ),fun t ↦ ?_⟩
  let u := (t:ℝ)*(r:ℝ)
  have hu : 0 ≤ u := mul_nonneg t.2.1 hr
  have hC : F u ≤ F (r:ℝ) := by
    change ((T ∩ Ioo 0 u).ncard:ℝ) ≤ ((T ∩ Ioo 0 (r:ℝ)).ncard:ℝ)
    exact_mod_cast ncard_le_ncard (inter_subset_inter_right T (Ioo_subset_Ioo_right (hU t))) hFin
  have hC₀ : 0 ≤ F u := Nat.cast_nonneg _
  have hB : |F u-L₀*u| ≤ F (r:ℝ)+L₀*r := abs_le.mpr
    ⟨by linarith [mul_le_mul_of_nonneg_left (hU t) hL],by linarith [mul_nonneg hL hu,mul_nonneg hL hr]⟩
  change |(F u-L₀*u)/Real.sqrt (r:ℝ)| ≤ _
  rw [abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right hB (Real.sqrt_nonneg _)

theorem tendsto_bandJointRawCenteredSwitchProfile_dyadicLower {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) (t : unitInterval) :
    Tendsto (fun m : ℕ ↦ bandJointRawCenteredSwitchProfile s z r A v (unitDyadicLower m t))
      atTop (𝓝 (bandJointRawCenteredSwitchProfile s z r A v t)) := by
  let T := nearestTieTimes (bandSegmentUnfoldedPoints s z (cutPairView A v))
  let F (u : ℝ) := ((T ∩ Ioo 0 u).ncard:ℝ)
  let L₀ := 4/Real.pi
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hU (t : unitInterval) : (t:ℝ)*(r:ℝ) ≤ r := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.2.2 hr
  have hFin' : (T ∩ Ioo 0 ((t:ℝ)*(r:ℝ))).Finite :=
    hFin.subset (inter_subset_inter_right T (Ioo_subset_Ioo_right (hU t)))
  have hC : Tendsto (fun m : ℕ ↦ F ((unitDyadicLower m t:ℝ)*(r:ℝ))) atTop (𝓝 (F ((t:ℝ)*(r:ℝ)))) :=
    tendsto_const_nhds.congr' ((eventually_ncard_inter_Ioo_unitDyadicLower_mul_eq T t hr hFin').mono
      fun _ hm ↦ congrArg (fun x : ℕ ↦ (x:ℝ)) hm.symm)
  exact (hC.sub ((tendsto_unitDyadicLower_mul t (r:ℝ)).const_mul L₀)).div_const _

theorem bandJointRawCenteredSwitchMaximum_eq_csSup {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ)
    (A : BandMatrix W L) (v : Bool)
    (hFin : (bandSegmentTieTimes s z (r:ℝ) (cutPairView A v)).Finite) :
    bandJointRawCenteredSwitchMaximum s z r A v =
      sSup (range fun t : unitInterval ↦ |bandJointRawCenteredSwitchProfile s z r A v t|) :=
  unitDyadicAbsSup_eq_csSup (exists_abs_bandJointRawCenteredSwitchProfile_bound s z r A v hFin)
    (tendsto_bandJointRawCenteredSwitchProfile_dyadicLower s z r A v hFin)

def bandJointRawCenteredSwitchMaximumLaw {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℕ) : ProbabilityMeasure (Bool → ℝ) :=
  observationLaw (matrixLaw W L) (measurable_bandJointRawCenteredSwitchMaximum s z r)

def poissonDiagonalSwitchBrownianSupremumLaw : ProbabilityMeasure (Bool → ℝ) :=
  poissonSwitchBrownianPathLaw.map (fun (f : C(unitInterval, ℝ)) (_ : Bool) ↦ ‖f‖)

set_option maxHeartbeats 9000000 in
theorem exists_tendsto_bandGrowingRawSwitchMaximumLaw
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
      Tendsto (fun n ↦ bandJointRawCenteredSwitchMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
        atTop (𝓝 poissonDiagonalSwitchBrownianSupremumLaw) := by
  let R (g : Bool → unitInterval → ℝ) (v : Bool) := unitDyadicAbsSup (g v)
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := ‖f‖
  have hT : Continuous T := continuous_pi fun _ ↦ continuous_norm
  have hRead (w l : ℕ) (a : ℝ) (b : ℂ) (r : ℕ) :
      Measurable (fun A : BandMatrix w l ↦ R (bandJointRawCenteredSwitchProfile a b r A)) :=
    measurable_bandJointRawCenteredSwitchMaximum _ _ _
  have hStable (ε : ℝ) (hε : 0 < ε) : ∃ η > (0:ℝ),
      ∀ (g : Bool → unitInterval → ℝ) (f : C(unitInterval, ℝ)),
        (∀ v t, |g v t-f t| < η) → dist (T f) (R g) < ε := by
    refine ⟨ε/2,half_pos hε,fun g f hg ↦ ?_⟩
    apply lt_of_le_of_lt ((dist_pi_le_iff (half_pos hε).le).mpr fun v ↦ ?_) (half_lt_self hε)
    rw [dist_comm,Real.dist_eq]
    exact abs_unitDyadicAbsSup_sub_norm_le (half_pos hε).le (fun t ↦ (hg v t).le)
  exact exists_tendsto_bandGrowingRawSwitchReadoutLaw R T hT hRead hStable
    hOrder hδ hδ' W L hW hL hN hScale z hz hDensity

end NHBandPoisson
