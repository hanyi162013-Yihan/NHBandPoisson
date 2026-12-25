module

public import NHBandPoisson.CriticalRingWindowJointMesoscopicMassPathLimit
public import NHBandPoisson.CriticalRingCircleBrownianTwoSided
public import NHBandPoisson.RingWindowFiniteCircleSymmetry

/-! The physically normalized mesoscopic mass readout can be moved
around the circle by translation of the sampled profile. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

def circleRingMesoscopicMassPath {L : ℕ} (W : ℝ) (b : Fin L) (u : UnitAddCircle) (f : Profile) : Segment :=
  (Real.sqrt W/Real.sqrt (b.val:ℝ)) •
    (f.comp (unitIntervalCircleArc u (quadraticRingSiteTime b:ℝ))-ContinuousMap.const unitInterval (f u))

theorem continuous_circleRingMesoscopicMassPath {L : ℕ} (W : ℝ) (b : Fin L) (u : UnitAddCircle) :
    Continuous (circleRingMesoscopicMassPath W b u) := by
  let T : Profile →L[ℝ] Segment := (Real.sqrt W/Real.sqrt (b.val:ℝ)) •
    (ContinuousMap.compCLM ℝ ℝ (unitIntervalCircleArc u (quadraticRingSiteTime b:ℝ))-
      (ContinuousLinearMap.const ℝ unitInterval).comp (ContinuousMap.evalCLM ℝ u))
  exact T.continuous

def circleRingMesoscopicMassJointLaw {L : ℕ} (P : ProbabilityMeasure Profile)
    (W : ℝ) (b : Fin L) (u : UnitAddCircle) : ProbabilityMeasure (Profile × Segment) :=
  P.map (fun f ↦ (f,circleRingMesoscopicMassPath W b u f))

theorem circleRingMesoscopicMassPath_translate {L : ℕ} (W : ℝ) (b : Fin L)
    (u v : UnitAddCircle) (f : Profile) :
    circleRingMesoscopicMassPath W b u (circleMassTranslate v f) =
      circleRingMesoscopicMassPath W b (u+v) f := by
  ext s
  let a := (Real.sqrt W/Real.sqrt (b.val:ℝ))
  let t : UnitAddCircle := (((quadraticRingSiteTime b:ℝ)*(s:ℝ)):UnitAddCircle)
  change a*(f ((u+t)+v)-f (u+v)) = a*(f ((u+v)+t)-f (u+v))
  rw [add_right_comm u t v]

theorem circleRingMesoscopicMassJointLaw_map_translate {L : ℕ} (P : ProbabilityMeasure Profile)
    (W : ℝ) (b : Fin L) (u : UnitAddCircle) (hP : P.map (circleMassTranslate u) = P) :
    (circleRingMesoscopicMassJointLaw P W b 0).map (Prod.map (circleMassTranslate (-u)) id) =
      circleRingMesoscopicMassJointLaw P W b u := by
  let F (s : UnitAddCircle) (f : Profile) := (f,circleRingMesoscopicMassPath W b s f)
  let A := circleMassTranslate u
  let K := Prod.map (circleMassTranslate (-u)) (id : Segment → Segment)
  have hF (s : UnitAddCircle) : Measurable (F s) :=
    (continuous_id.prodMk (continuous_circleRingMesoscopicMassPath _ _ _)).measurable
  have hA : Measurable A := (continuous_circleMassTranslate _).measurable
  have hK : Measurable K := (continuous_circleMassTranslate _).measurable.prodMap measurable_id
  have hP' : (P : Measure Profile).map A = P := congrArg ProbabilityMeasure.toMeasure hP
  have hRead : K ∘ F 0 ∘ A = F u := by
    funext f
    have hInv : circleMassTranslate (-u) (A f) = f := by
      ext s
      change f ((s+(-u))+u) = f s
      rw [add_assoc,neg_add_cancel,add_zero]
    change (circleMassTranslate (-u) (A f),circleRingMesoscopicMassPath W b 0 (A f)) =
      (f,circleRingMesoscopicMassPath W b u f)
    rw [hInv,circleRingMesoscopicMassPath_translate,zero_add]
  apply ProbabilityMeasure.toMeasure_injective
  change ((P : Measure Profile).map (F 0)).map K = (P : Measure Profile).map (F u)
  rw [← hP',Measure.map_map (hF 0) hA,Measure.map_map hK ((hF 0).comp hA),hRead,hP']

theorem ringPeriodicPath_zero_eval_of_loop (f : Segment) (hf : f 1 = f 0) :
    ringPeriodicPath f 0 = f 0 := by
  have h := ringPeriodicPath_apply_coe_of_loop f hf (0:unitInterval)
  rw [show (((0:unitInterval):ℝ):UnitAddCircle) = 0 from AddCircle.coe_zero (1:ℝ)] at h
  exact h

theorem ringMesoscopicMassPath_eq_circle_of_loop {L : ℕ} (W : ℝ) (b : Fin L)
    (f : Segment) (hf : f 1 = f 0) :
    ringMesoscopicMassPath W b f = circleRingMesoscopicMassPath W b 0 (ringPeriodicPath f) := by
  ext s
  let a := (Real.sqrt W/Real.sqrt (b.val:ℝ))
  let t := unitIntervalScaledTime (quadraticRingSiteTime b) s
  change a*(f t-f 0) = a*(ringPeriodicPath f (0+((t:ℝ):UnitAddCircle))-ringPeriodicPath f 0)
  rw [zero_add,ringPeriodicPath_zero_eval_of_loop f hf,ringPeriodicPath_apply_coe_of_loop f hf t]

theorem ringWindowMassMesoscopicPathProbability_map_periodic
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) :
    (ringWindowMassMesoscopicPathProbability (W := W) k left U b).map (Prod.map ringPeriodicPath id) =
      circleRingMesoscopicMassJointLaw
        ((ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath) (W:ℝ) b 0 := by
  let P := (ringWindowScaledMassProbability (W := W) k left U : Measure Segment)
  let F (f : Segment) := (f,ringMesoscopicMassPath (W:ℝ) b f)
  let G (f : Profile) := (f,circleRingMesoscopicMassPath (W:ℝ) b 0 f)
  let S := Prod.map ringPeriodicPath (id : Segment → Segment)
  have hF : Measurable F := (continuous_id.prodMk (continuous_ringMesoscopicMassPath _ _)).measurable
  have hG : Measurable G := (continuous_id.prodMk (continuous_circleRingMesoscopicMassPath _ _ _)).measurable
  have hS : Measurable S := continuous_ringPeriodicPath.measurable.prodMap measurable_id
  apply ProbabilityMeasure.toMeasure_injective
  change (P.map F).map S = (P.map ringPeriodicPath).map G
  rw [Measure.map_map hS hF,Measure.map_map hG continuous_ringPeriodicPath.measurable]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := W) k left U] with f hf
  exact congrArg (fun x ↦ (ringPeriodicPath f,x)) (ringMesoscopicMassPath_eq_circle_of_loop _ _ f hf)

theorem map_ringMesoscopicMass_limit_periodic (R : ProbabilityMeasure Segment)
    (hLoop : ∀ᵐ f ∂(R : Measure Segment), f 1 = f 0) :
    ((R.prod criticalRingLocalBrownianLaw).map (criticalRingMassBrownianZoomReadout 1)).map
      (Prod.map ringPeriodicPath id) = circleMassBrownianZoomLimitLaw (R.map ringPeriodicPath) 1 0 := by
  let B := criticalRingLocalBrownianLaw
  let F := Prod.map ringPeriodicPath (id : Segment → Segment)
  let G := criticalRingMassBrownianZoomReadout 1
  let H := circleMassBrownianZoomReadout 1 0
  have hF : Measurable F := continuous_ringPeriodicPath.measurable.prodMap measurable_id
  have hG : Measurable G := (continuous_criticalRingMassBrownianZoomReadout _).measurable
  have hH : Measurable H := (continuous_circleMassBrownianZoomReadout _ _).measurable
  have hProd := ProbabilityMeasure.map_prod_map R B continuous_ringPeriodicPath.measurable measurable_id
  rw [show B.map id = B from ProbabilityMeasure.toMeasure_injective Measure.map_id] at hProd
  change ((R.prod B).map G).map F = ((R.map ringPeriodicPath).prod B).map H
  rw [hProd]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hF hG,Measure.map_map hH hF]
  apply Measure.map_congr
  let A : Set Segment := {f | f 1 = f 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (continuous_eval_const (1:unitInterval)).measurable
    (continuous_eval_const (0:unitInterval)).measurable
  have hAE : ∀ᵐ p ∂((R : Measure Segment).prod (B : Measure Segment)), p.1 ∈ A :=
    (Measure.ae_prod_iff_ae_ae (hA.preimage measurable_fst)).mpr
      (hLoop.mono fun _ hf ↦ ae_of_all _ fun _ ↦ hf)
  filter_upwards [hAE] with p hp
  change (ringPeriodicPath p.1,(1*p.1 0) • p.2) = (ringPeriodicPath p.1,(1*ringPeriodicPath p.1 0) • p.2)
  rw [ringPeriodicPath_zero_eval_of_loop p.1 hp]

end NHBandPoisson
