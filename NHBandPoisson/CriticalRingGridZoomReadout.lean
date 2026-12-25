module

public import NHBandPoisson.CriticalRingCircleBrownianTwoSided
public import NHBandPoisson.UnitDyadicInterpolationLinearMap

/-! Sample the two sides of a short circle arc at rounded ring sites
and interpolate the observations on its dyadic time grid. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

def criticalRingZoomRadius (m : ℕ) : unitInterval :=
  ⟨((2:ℝ)^(m+2))⁻¹,by positivity,inv_le_one_of_one_le₀
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))⟩

theorem criticalRingZoomRadius_pos (m : ℕ) : 0 < (criticalRingZoomRadius m:ℝ) := by
  change 0 < ((2:ℝ)^(m+2))⁻¹
  positivity

theorem tendsto_criticalRingZoomRadius_nhdsGT :
    Tendsto (fun m ↦ (criticalRingZoomRadius m:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall criticalRingZoomRadius_pos⟩
  change Tendsto (fun m : ℕ ↦ ((2:ℝ)^(m+2))⁻¹) atTop (𝓝 0)
  exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
    (tendsto_add_atTop_nat 2)).inv_tendsto_atTop

def criticalRingZoomGridSite (L : ℕ) [NeZero L] (m : ℕ) (i : Fin (2^m+1)) : Fin L :=
  quadraticRingLowerSite L (NeZero.pos L) (unitIntervalScaledTime (criticalRingZoomRadius m) (unitDyadicGrid m i))

def dyadicMassIncrementReadout (m : ℕ) (t : Fin (2^m+1) → UnitAddCircle) (f : Profile) : Segment :=
  unitDyadicGridInterpolateCLM m (fun i ↦ (f (t i)-f 0)/Real.sqrt (criticalRingZoomRadius m:ℝ))

theorem continuous_dyadicMassIncrementReadout (m : ℕ) (t : Fin (2^m+1) → UnitAddCircle) :
    Continuous (dyadicMassIncrementReadout m t) :=
  (unitDyadicGridInterpolateCLM m).continuous.comp (continuous_pi fun i ↦
    ((continuous_eval_const (t i)).sub (continuous_eval_const (0:UnitAddCircle))).div_const _)

theorem tendsto_dyadicMassIncrementReadout {m : ℕ}
    {t : ℕ → Fin (2^m+1) → UnitAddCircle} {u : Fin (2^m+1) → UnitAddCircle}
    (ht : ∀ i, Tendsto (fun n ↦ t n i) atTop (𝓝 (u i)))
    {f : ℕ → Profile} {g : Profile} (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n ↦ dyadicMassIncrementReadout m (t n) (f n)) atTop
      (𝓝 (dyadicMassIncrementReadout m u g)) := by
  apply ((unitDyadicGridInterpolateCLM m).continuous.tendsto _).comp
  apply tendsto_pi_nhds.mpr
  intro i
  have h₁ := continuous_eval.continuousAt.tendsto.comp (hf.prodMk_nhds (ht i))
  have h₀ := (continuous_eval_const (0:UnitAddCircle)).continuousAt.tendsto.comp hf
  exact (h₁.sub h₀).div_const _

def criticalRingGridZoomPath (L : ℕ) [NeZero L] (m : ℕ) (f : Profile) : Segment × Segment :=
  (dyadicMassIncrementReadout m (fun i ↦ (blockCoordinate (criticalRingZoomGridSite L m i):UnitAddCircle)) f,
    dyadicMassIncrementReadout m (fun i ↦ -(blockCoordinate (criticalRingZoomGridSite L m i):UnitAddCircle)) f)

theorem continuous_criticalRingGridZoomPath (L : ℕ) [NeZero L] (m : ℕ) :
    Continuous (criticalRingGridZoomPath L m) :=
  (continuous_dyadicMassIncrementReadout _ _).prodMk (continuous_dyadicMassIncrementReadout _ _)

def criticalRingGridZoomLaw (P : ProbabilityMeasure Profile) (L : ℕ) [NeZero L] (m : ℕ) :
    ProbabilityMeasure (Profile × (Segment × Segment)) :=
  P.map (fun f ↦ (f,criticalRingGridZoomPath L m f))

def dyadicSegmentApproximation (m : ℕ) : Segment →L[ℝ] Segment :=
  (unitDyadicGridInterpolateCLM m).comp (unitDyadicPathEvalCLM m)

theorem tendsto_dyadicSegmentApproximation_of_tendsto {f : ℕ → Segment} {g : Segment}
    (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun m ↦ dyadicSegmentApproximation m (f m)) atTop (𝓝 g) := by
  let A := dyadicSegmentApproximation
  have hDist (m : ℕ) (x y : Segment) : dist (A m x) (A m y) ≤ dist x y := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (norm_unitDyadicGridInterpolateCLM_le m _).trans (norm_unitDyadicPathEvalCLM_le m _)
  have hg : Tendsto (fun m ↦ A m g) atTop (𝓝 g) := tendsto_unitDyadicGridInterpolateCLM_eval g
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hR := (tendsto_iff_dist_tendsto_zero.mp h).add (tendsto_iff_dist_tendsto_zero.mp hg)
  rw [zero_add] at hR
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦
    (dist_triangle (A m (f m)) (A m g) g).trans (add_le_add (hDist m (f m) g) le_rfl)) hR

def dyadicCircleZoomApproximation (m : ℕ) (p : Profile × (Segment × Segment)) :
    Profile × (Segment × Segment) :=
  (p.1,dyadicSegmentApproximation m p.2.1,dyadicSegmentApproximation m p.2.2)

theorem continuous_dyadicCircleZoomApproximation (m : ℕ) :
    Continuous (dyadicCircleZoomApproximation m) :=
  continuous_fst.prodMk (((dyadicSegmentApproximation m).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
    ((dyadicSegmentApproximation m).continuous.comp (continuous_snd.comp continuous_snd)))

theorem tendsto_dyadicCircleZoomApproximation_of_tendsto
    {p : ℕ → Profile × (Segment × Segment)} {q : Profile × (Segment × Segment)}
    (h : Tendsto p atTop (𝓝 q)) :
    Tendsto (fun m ↦ dyadicCircleZoomApproximation m (p m)) atTop (𝓝 q) := by
  have hF : Tendsto (fun m ↦ (p m).1) atTop (𝓝 q.1) := continuous_fst.continuousAt.tendsto.comp h
  have hL : Tendsto (fun m ↦ (p m).2.1) atTop (𝓝 q.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp h
  have hR : Tendsto (fun m ↦ (p m).2.2) atTop (𝓝 q.2.2) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp h
  exact hF.prodMk_nhds ((tendsto_dyadicSegmentApproximation_of_tendsto hL).prodMk_nhds
    (tendsto_dyadicSegmentApproximation_of_tendsto hR))

theorem dyadicMassIncrementReadout_arc (m : ℕ) (forward : Bool) (f : Profile) :
    dyadicMassIncrementReadout m (fun i ↦
      unitIntervalCircleArc 0 (if forward then (criticalRingZoomRadius m:ℝ) else -(criticalRingZoomRadius m:ℝ))
        (unitDyadicGrid m i)) f =
      dyadicSegmentApproximation m
        (circleMassBrownianZoomPath 0 (if forward then (criticalRingZoomRadius m:ℝ) else -(criticalRingZoomRadius m:ℝ)) f) := by
  let r := (criticalRingZoomRadius m:ℝ)
  let h := if forward then r else -r
  have habs : |h| = r := by cases forward <;> simp [h,abs_of_pos (show 0 < r from criticalRingZoomRadius_pos m)]
  apply congrArg (unitDyadicGridInterpolateCLM m)
  funext i
  change (f (unitIntervalCircleArc 0 h (unitDyadicGrid m i))-f 0)/Real.sqrt r =
    (Real.sqrt |h|)⁻¹*(f (unitIntervalCircleArc 0 h (unitDyadicGrid m i))-f 0)
  rw [habs,div_eq_inv_mul]

end NHBandPoisson
