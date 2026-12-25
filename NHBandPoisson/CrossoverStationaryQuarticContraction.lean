module

public import NHBandPoisson.CrossoverStationaryQuarticLimit
public import NHBandPoisson.CrossoverGaussianQuarticContraction
public import NHBandPoisson.CrossoverCompactCriticalFilterVariance

/-! The positive-sector quartic constant is its finite covariance
contraction, with explicit critical variance and lag covariance. -/

@[expose] public noncomputable section

open Filter Matrix
open scoped Topology

namespace NHBandPoisson

theorem posSemidef_crossoverStationaryFrameCovariance (I : Type*) [Fintype I] [DecidableEq I]
    {q : ℝ} (hq : 0≤q) (hq' : q<1) :
    (crossoverAdjacentFrameCovariance I (crossoverScalarInfiniteVariance q)
      (crossoverScalarARParameter q*crossoverScalarInfiniteVariance q)).PosSemidef := by
  let δ := 1-q
  have hδ : 0<δ := sub_pos.mpr hq'
  have hδ' : δ≤1 := sub_le_self _ hq
  have hBulk : q≤1-δ := by unfold δ; linarith
  let A (n : ℕ) :=
    let w := crossoverScalarARWeight q (n+1)
    crossoverAdjacentFrameCovariance I (crossoverScalarFilterVariance (n+1) w)
      (crossoverScalarFilterAdjacentCovariance (n+1) w)
  have hVC := tendsto_crossoverScalarAR_unpinned_covariance hδ hδ' hq hBulk
    (fun _ ↦ q) tendsto_const_nhds (Eventually.of_forall fun _ ↦ ⟨hq,hBulk⟩) id tendsto_id
  have hA : Tendsto A atTop
      (𝓝 (crossoverAdjacentFrameCovariance I (crossoverScalarInfiniteVariance q)
        (crossoverScalarARParameter q*crossoverScalarInfiniteVariance q))) :=
    (continuous_crossoverAdjacentFrameCovariance I).continuousAt.tendsto.comp (hVC.1.prodMk_nhds hVC.2)
  apply Matrix.posSemidef_is_closed.mem_of_tendsto hA
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (map_crossoverAdjacentFrameGaussianReadout I hq hδ hδ' hBulk hn 0).1

theorem crossoverStationaryQuarticMean_eq_contraction (k : ℕ) {q : ℝ} (hq : 0≤q) (hq' : q<1) :
    let v := crossoverScalarInfiniteVariance q
    let c := crossoverScalarARParameter q*v
    crossoverStationaryQuarticMean k q=
      crossoverGaussianQuarticContraction (crossoverAdjacentFrameCovariance
        (GinibreHermitianComponent (k+1)) v c) (crossoverAdjacentGaussianQuartic k q) := by
  intro v c
  exact integral_crossoverGaussianQuarticContraction _ (posSemidef_crossoverStationaryFrameCovariance _ hq hq') _

theorem crossoverStationaryQuarticMean_critical_eq_contraction (k : ℕ) :
    let s := Real.sqrt 3
    let v := 3*s/2
    let c := (s-2)*v
    crossoverStationaryQuarticMean k 0=
      crossoverGaussianQuarticContraction (crossoverAdjacentFrameCovariance
        (GinibreHermitianComponent (k+1)) v c) (crossoverAdjacentGaussianQuartic k 0) := by
  intro s v c
  have h := crossoverStationaryQuarticMean_eq_contraction k (q:=0) le_rfl zero_lt_one
  simpa only [crossoverScalarInfiniteVariance_critical,crossoverScalarARParameter_critical,s,v,c] using h

end NHBandPoisson
