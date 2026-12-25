module

public import NHBandPoisson.PositiveContinuousPathLog
public import NHBandPoisson.CriticalRingWindowMesoscopicLogPathLimit

/-! The physical log-mass path along an arc has the same marginal
law at every starting site in the finite periodic experiment. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

def circleRingMesoscopicLogPath {L : ℕ} (W : ℝ) (b : Fin L) (u : UnitAddCircle) (f : Profile) : Segment :=
  circleRingMesoscopicMassPath W b u (positiveContinuousPathLog f)

theorem measurable_circleRingMesoscopicLogPath {L : ℕ} (W : ℝ) (b : Fin L) (u : UnitAddCircle) :
    Measurable (circleRingMesoscopicLogPath W b u) :=
  (continuous_circleRingMesoscopicMassPath _ _ _).measurable.comp measurable_positiveContinuousPathLog

theorem circleRingMesoscopicLogPath_apply_of_pos {L : ℕ} (W : ℝ) (b : Fin L) (u : UnitAddCircle)
    (f : Profile) (hf : ∀ t, 0 < f t) (s : unitInterval) :
    circleRingMesoscopicLogPath W b u f s = (Real.sqrt W/Real.sqrt (b.val:ℝ))*
      (Real.log (f (u+(((quadraticRingSiteTime b:ℝ)*(s:ℝ)):UnitAddCircle)))-Real.log (f u)) := by
  change (Real.sqrt W/Real.sqrt (b.val:ℝ))*
    (positiveContinuousPathLog f (u+(((quadraticRingSiteTime b:ℝ)*(s:ℝ)):UnitAddCircle))-
      positiveContinuousPathLog f u) = _
  rw [positiveContinuousPathLog_apply_of_pos _ hf,positiveContinuousPathLog_apply_of_pos _ hf]

theorem circleRingMesoscopicLogPath_translate {L : ℕ} (W : ℝ) (b : Fin L)
    (u v : UnitAddCircle) (f : Profile) :
    circleRingMesoscopicLogPath W b u (circleMassTranslate v f) =
      circleRingMesoscopicLogPath W b (u+v) f := by
  unfold circleRingMesoscopicLogPath
  rw [positiveContinuousPathLog_circleMassTranslate,circleRingMesoscopicMassPath_translate]

theorem circleRingMesoscopicLogPath_at_zero {L : ℕ} (W : ℝ) (b : Fin L) (u : UnitAddCircle) (f : Profile) :
    circleRingMesoscopicLogPath W b u f 0 = 0 := by
  change (Real.sqrt W/Real.sqrt (b.val:ℝ))*((positiveContinuousPathLog f)
    (u+(((quadraticRingSiteTime b:ℝ)*(0:ℝ)):UnitAddCircle))-(positiveContinuousPathLog f) u) = 0
  rw [mul_zero,AddCircle.coe_zero,add_zero,sub_self,mul_zero]

theorem positive_ringPeriodicPath_of_loop (f : Segment) (hLoop : f 1 = f 0)
    (hPos : ∀ t, 0 < f t) (u : UnitAddCircle) : 0 < ringPeriodicPath f u := by
  let v : Ico (0:ℝ) (0+1) := AddCircle.equivIco 1 0 u
  have hv : (v:ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using v.property
  let t : unitInterval := ⟨v,⟨hv.1,hv.2.le⟩⟩
  have hu : ((t:ℝ):UnitAddCircle) = u := AddCircle.coe_equivIco
  rw [← hu,ringPeriodicPath_apply_coe_of_loop f hLoop]
  exact hPos t

theorem ae_ringWindowScaledMassProbability_path_pos {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) :
    ∀ᵐ f ∂(ringWindowScaledMassProbability (W := W) k left U : Measure Segment), ∀ t, 0 < f t := by
  let A := ringScaledBlockMassPath (k+1) (Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ)))
  have hA : Measurable A := (continuous_ringScaledBlockMassPath (Nat.succ_pos _) _).measurable
  have hS : MeasurableSet {f : Segment | ∀ t, 0 < f t} := isOpen_positiveContinuousPaths.measurableSet
  rw [ringWindowScaledMassProbability_eq_map,ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hA.aemeasurable hS).mpr
    (ae_of_all _ fun f t ↦ ringScaledBlockMassPath_pos (Nat.succ_pos _) _ f t)

def ringWindowCircleMesoscopicLogPathProbability {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) (u : UnitAddCircle) : ProbabilityMeasure Segment :=
  ((ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath).map
    (circleRingMesoscopicLogPath (W:ℝ) b u)

set_option maxHeartbeats 10400000 in
theorem ringWindowCircleMesoscopicLogPathProbability_eq_origin
    {W : ℕ} (hW : 0 < W) (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) (hb : 0 < b.val) :
    ringWindowCircleMesoscopicLogPathProbability (W := W) k left U b 0 =
      ringWindowMesoscopicLogPathProbability (W := W) k left U b := by
  let L := k+1
  let P := (ringWindowLogMassProbability (W := W) k left U : Measure Segment)
  let a := Real.sqrt ((L:ℝ)/(W:ℝ))
  let A := ringScaledBlockMassPath L a
  let T := criticalRingMassZoomPath (quadraticRingSiteTime b)
  let F := circleRingMesoscopicLogPath (W:ℝ) b 0
  have hA : Measurable A := (continuous_ringScaledBlockMassPath (Nat.succ_pos k) _).measurable
  have hF : Measurable F := measurable_circleRingMesoscopicLogPath _ _ _
  have hR : Measurable ringPeriodicPath := continuous_ringPeriodicPath.measurable
  have hLoop : ∀ᵐ f ∂P, A f 1 = A f 0 := by
    have h := ae_ringWindowScaledMassProbability_one_eq_zero (W := W) k left U
    rw [ringWindowScaledMassProbability_eq_map,ProbabilityMeasure.toMeasure_map] at h
    let E : Set Segment := {f | f 1 = f 0}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun (continuous_eval_const (1:unitInterval)).measurable (continuous_eval_const (0:unitInterval)).measurable
    exact (ae_map_iff hA.aemeasurable hE).mp h
  rw [ringWindowCircleMesoscopicLogPathProbability,ringWindowScaledMassProbability_eq_map]
  apply ProbabilityMeasure.toMeasure_injective
  change ((P.map A).map ringPeriodicPath).map F = P.map T
  rw [Measure.map_map hR hA,Measure.map_map hF (hR.comp hA)]
  apply Measure.map_congr
  filter_upwards [hLoop] with f hf
  have hPos : ∀ t, 0 < A f t := ringScaledBlockMassPath_pos (Nat.succ_pos k) _ f
  have hCirc : ∀ u, 0 < ringPeriodicPath (A f) u := positive_ringPeriodicPath_of_loop _ hf hPos
  ext s
  let t := unitIntervalScaledTime (quadraticRingSiteTime b) s
  change circleRingMesoscopicLogPath (W:ℝ) b 0 (ringPeriodicPath (A f)) s = T f s
  rw [circleRingMesoscopicLogPath_apply_of_pos _ _ _ _ hCirc,zero_add,
    show (((quadraticRingSiteTime b:ℝ)*(s:ℝ)):UnitAddCircle) = ((t:ℝ):UnitAddCircle) from rfl,
    ringPeriodicPath_apply_coe_of_loop _ hf,ringPeriodicPath_zero_eval_of_loop _ hf]
  change (Real.sqrt (W:ℝ)/Real.sqrt (b.val:ℝ))*
    (Real.log (ringScaledBlockMassPath L a f t)-Real.log (ringScaledBlockMassPath L a f 0)) =
      criticalRingMassZoomPath (quadraticRingSiteTime b) f s
  rw [log_ringScaledBlockMassPath_sub (Nat.succ_pos k),criticalRingMassZoomPath_apply,← mul_assoc]
  rw [mesoscopicScale_mul_widthFactor (Nat.cast_pos.mpr (Nat.succ_pos k)) (Nat.cast_pos.mpr hW) (Nat.cast_pos.mpr hb)]
  rfl

theorem ringWindowCircleMesoscopicLogPathProbability_eq_origin_at_site
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1) (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (b i : Fin (k+1)) (hb : 0 < b.val) :
    ringWindowCircleMesoscopicLogPathProbability (W := m+2) k left U b (blockCoordinate i:UnitAddCircle) =
      ringWindowMesoscopicLogPathProbability (W := m+2) k left U b := by
  let A := circleMassTranslate (blockCoordinate i:UnitAddCircle)
  let P := (ringWindowScaledMassProbability (W := m+2) k left U).map ringPeriodicPath
  let F := circleRingMesoscopicLogPath ((m+2:ℕ):ℝ) b 0
  let G := circleRingMesoscopicLogPath ((m+2:ℕ):ℝ) b (blockCoordinate i:UnitAddCircle)
  have hA : Measurable A := (continuous_circleMassTranslate _).measurable
  have hF : Measurable F := measurable_circleRingMesoscopicLogPath _ _ _
  have hP : (P : Measure Profile).map A = P := congrArg ProbabilityMeasure.toMeasure
    (ringWindowFiniteCircleMassLaw_map_translate m k hk left hU hBulk hCount i)
  have hRead : F ∘ A = G := funext fun f ↦ by
    unfold F A G
    rw [Function.comp_apply,circleRingMesoscopicLogPath_translate,zero_add]
  rw [← ringWindowCircleMesoscopicLogPathProbability_eq_origin (show 0 < m+2 by omega) k left U b hb]
  apply ProbabilityMeasure.toMeasure_injective
  change (P : Measure Profile).map G = (P : Measure Profile).map F
  rw [← hRead,← Measure.map_map hF hA,hP]

end NHBandPoisson
