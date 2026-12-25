module

public import NHBandPoisson.CriticalRingGridZoomReadout
public import NHBandPoisson.FullSequenceLabelCoupling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! A diagonal choice gives shrinking physical arcs whose dyadic
observation grid grows and whose cells still contain increasingly
many sites. The resulting paths have the centered Brownian limit. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)
local notation "ZoomSpace" => Profile × (Segment × Segment)

def criticalRingInterpolatedZoomLaw (P : ProbabilityMeasure Profile) (j : ℕ) :
    ProbabilityMeasure ZoomSpace :=
  (centeredCircleMassZoomJointLaw P 0 (criticalRingZoomRadius j:ℝ)).map (dyadicCircleZoomApproximation j)

theorem tendsto_criticalRingGridZoomLaw_fixed
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) [∀ n, NeZero (L n)]
    (P : ℕ → ProbabilityMeasure Profile) {Q : ProbabilityMeasure Profile}
    (hP : Tendsto P atTop (𝓝 Q)) (j : ℕ) :
    Tendsto (fun n ↦ criticalRingGridZoomLaw (P n) (L n) j) atTop
      (𝓝 (criticalRingInterpolatedZoomLaw Q j)) := by
  let h := criticalRingZoomRadius j
  let T (n : ℕ) (i : Fin (2^j+1)) := (blockCoordinate (criticalRingZoomGridSite (L n) j i):UnitAddCircle)
  let U (i : Fin (2^j+1)) := unitIntervalCircleArc 0 (h:ℝ) (unitDyadicGrid j i)
  let V (i : Fin (2^j+1)) := unitIntervalCircleArc 0 (-(h:ℝ)) (unitDyadicGrid j i)
  let F (n : ℕ) (f : Profile) := (f,criticalRingGridZoomPath (L n) j f)
  let A (f : Profile) := (f,circleMassBrownianZoomPath 0 (h:ℝ) f,circleMassBrownianZoomPath 0 (-(h:ℝ)) f)
  let G (f : Profile) := (f,dyadicMassIncrementReadout j U f,dyadicMassIncrementReadout j V f)
  have hF (n : ℕ) : Measurable (F n) :=
    (continuous_id.prodMk (continuous_criticalRingGridZoomPath (L n) j)).measurable
  have hA : Measurable A :=
    (continuous_id.prodMk ((continuous_circleMassBrownianZoomPath 0 (h:ℝ)).prodMk
      (continuous_circleMassBrownianZoomPath 0 (-(h:ℝ))))).measurable
  have hG : Measurable G :=
    (continuous_id.prodMk ((continuous_dyadicMassIncrementReadout j U).prodMk
      (continuous_dyadicMassIncrementReadout j V))).measurable
  have hInv : Tendsto (fun n ↦ ((L n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)
  have hT (i : Fin (2^j+1)) : Tendsto (fun n ↦ T n i) atTop (𝓝 (U i)) := by
    let t := unitIntervalScaledTime h (unitDyadicGrid j i)
    have ht : Tendsto (fun n ↦ quadraticRingSiteTime (criticalRingZoomGridSite (L n) j i)) atTop (𝓝 t) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun n ↦ dist_quadraticRingLowerSiteTime_le (L n) (NeZero.pos _) t) hInv)
    have hc : Continuous (fun s : unitInterval ↦ ((s:ℝ):UnitAddCircle)) :=
      (AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val
    have he : U i = ((t:ℝ):UnitAddCircle) := by
      change (0:UnitAddCircle)+(((h:ℝ)*(unitDyadicGrid j i:ℝ):ℝ):UnitAddCircle) = _
      rw [zero_add]
      rfl
    rw [he]
    exact (hc.tendsto t).comp ht
  have hV (i : Fin (2^j+1)) : Tendsto (fun n ↦ -(T n i)) atTop (𝓝 (V i)) := by
    have he : V i = -(U i) := by
      change (0:UnitAddCircle)+(((-(h:ℝ))*(unitDyadicGrid j i:ℝ):ℝ):UnitAddCircle) =
        -(0+(((h:ℝ)*(unitDyadicGrid j i:ℝ):ℝ):UnitAddCircle))
      rw [zero_add,zero_add,neg_mul,AddCircle.coe_neg]
    rw [he]
    exact (hT i).neg
  have hRead (f : Profile) (u : ℕ → Profile) (hu : Tendsto u atTop (𝓝 f)) :
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (G f)) :=
    hu.prodMk_nhds ((tendsto_dyadicMassIncrementReadout hT hu).prodMk_nhds
      (tendsto_dyadicMassIncrementReadout hV hu))
  have hResult := tendsto_probabilityMeasure_map_of_ae_movingReadout P Q hF hG hP (ae_of_all _ hRead)
  have hEq : Q.map G = criticalRingInterpolatedZoomLaw Q j := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Q : Measure Profile).map G =
      ((Q : Measure Profile).map A).map (dyadicCircleZoomApproximation j)
    rw [Measure.map_map (continuous_dyadicCircleZoomApproximation j).measurable hA]
    congr 1
    funext f
    change (f,dyadicMassIncrementReadout j U f,dyadicMassIncrementReadout j V f) =
      (f,dyadicSegmentApproximation j (circleMassBrownianZoomPath 0 (h:ℝ) f),
        dyadicSegmentApproximation j (circleMassBrownianZoomPath 0 (-(h:ℝ)) f))
    have hPlus := dyadicMassIncrementReadout_arc j true f
    have hMinus := dyadicMassIncrementReadout_arc j false f
    change dyadicMassIncrementReadout j U f =
      dyadicSegmentApproximation j (circleMassBrownianZoomPath 0 (h:ℝ) f) at hPlus
    change dyadicMassIncrementReadout j V f =
      dyadicSegmentApproximation j (circleMassBrownianZoomPath 0 (-(h:ℝ)) f) at hMinus
    rw [hPlus,hMinus]
  rw [hEq] at hResult
  exact hResult

theorem tendsto_criticalRingInterpolatedZoomLaw
    (Q : ProbabilityMeasure Profile) (a : ℝ)
    (hQ : Tendsto (centeredCircleMassZoomJointLaw Q 0) (𝓝[>] (0:ℝ))
      (𝓝 (centeredCircleMassZoomLimitLaw Q a 0))) :
    Tendsto (criticalRingInterpolatedZoomLaw Q) atTop (𝓝 (centeredCircleMassZoomLimitLaw Q a 0)) := by
  let R := centeredCircleMassZoomLimitLaw Q a 0
  have hId : R.map id = R := ProbabilityMeasure.toMeasure_injective Measure.map_id
  have h := tendsto_probabilityMeasure_map_of_ae_movingReadout
    (fun n ↦ centeredCircleMassZoomJointLaw Q 0 (criticalRingZoomRadius n:ℝ)) R
    (fun n ↦ (continuous_dyadicCircleZoomApproximation n).measurable) measurable_id
    (hQ.comp tendsto_criticalRingZoomRadius_nhdsGT)
    (ae_of_all _ fun _ _ h ↦ tendsto_dyadicCircleZoomApproximation_of_tendsto h)
  rwa [hId] at h

theorem exists_tendsto_criticalRingGridZoomLaw_diagonal
    (L : ℕ → ℕ) (hL : Tendsto L atTop atTop) [∀ n, NeZero (L n)]
    (P : ℕ → ProbabilityMeasure Profile) {Q : ProbabilityMeasure Profile}
    (hP : Tendsto P atTop (𝓝 Q)) (a : ℝ)
    (hQ : Tendsto (centeredCircleMassZoomJointLaw Q 0) (𝓝[>] (0:ℝ))
      (𝓝 (centeredCircleMassZoomLimitLaw Q a 0))) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun n ↦ (criticalRingZoomRadius (j n):ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (L n:ℝ)*(criticalRingZoomRadius (j n):ℝ)/(2:ℝ)^(j n)) atTop atTop ∧
      Tendsto (fun n ↦ criticalRingGridZoomLaw (P n) (L n) (j n)) atTop
        (𝓝 (centeredCircleMassZoomLimitLaw Q a 0)) := by
  let X := ProbabilityMeasure ZoomSpace
  let : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  let F (j n : ℕ) : X := criticalRingGridZoomLaw (P n) (L n) j
  let G (j : ℕ) : X := criticalRingInterpolatedZoomLaw Q j
  let ε (j : ℕ) := (criticalRingZoomRadius j:ℝ)
  let M (j n : ℕ) := (L n:ℝ)*ε j/(2:ℝ)^j
  have hStage (j : ℕ) : ∀ᶠ n in atTop, dist (G j) (F j n) < ε j ∧ (j:ℝ)+1 ≤ M j n := by
    have hF := Metric.tendsto_nhds.mp (tendsto_criticalRingGridZoomLaw_fixed L hL P hP j)
      (ε j) (criticalRingZoomRadius_pos j)
    have hM : Tendsto (M j) atTop atTop := by
      have hC : 0 < ε j/(2:ℝ)^j := div_pos (criticalRingZoomRadius_pos j) (by positivity)
      simpa only [M,mul_div_assoc,Function.comp_apply] using
        (tendsto_natCast_atTop_atTop.comp hL).atTop_mul_const hC
    filter_upwards [hF,hM.eventually_ge_atTop ((j:ℝ)+1)] with n hF' hn
    exact ⟨by simpa only [F,G,dist_comm] using hF',hn⟩
  obtain ⟨j,hj,h⟩ := exists_tendsto_diagonal hStage
  have hε : Tendsto (fun n ↦ ε (j n)) atTop (𝓝 0) :=
    (tendsto_criticalRingZoomRadius_nhdsGT.mono_right nhdsWithin_le_nhds).comp hj
  have hM : Tendsto (fun n ↦ M (j n) n) atTop atTop := by
    refine tendsto_atTop_mono' atTop (h.mono fun _ hn ↦ hn.2) ?_
    exact tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      (tendsto_natCast_atTop_atTop.comp hj)
  have hD : Tendsto (fun n ↦ dist (G (j n)) (F (j n) n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) (h.mono fun _ hn ↦ hn.1.le) hε
  exact ⟨j,hj,hε,hM,((tendsto_criticalRingInterpolatedZoomLaw Q a hQ).comp hj).congr_dist hD⟩

end NHBandPoisson
