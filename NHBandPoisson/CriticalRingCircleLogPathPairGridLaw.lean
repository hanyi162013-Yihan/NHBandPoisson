module

public import NHBandPoisson.CriticalRingWindowCircleMesoscopicLogPath
public import NHBandPoisson.MesoscopicBrownianBranchMarginals

/-! Evaluation of two local log paths at their grid times gives
the corresponding vector of common-scale physical log chords. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Profile" => C(UnitAddCircle, ℝ)
local notation "Segment" => C(unitInterval, ℝ)

def ringWindowCircleMesoscopicLogPathPairProbability {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) (u v : UnitAddCircle) : ProbabilityMeasure (Segment × Segment) :=
  ((ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath).map
    (fun f ↦ (circleRingMesoscopicLogPath (W:ℝ) b u f,circleRingMesoscopicLogPath (W:ℝ) b v f))

theorem ringWindowCircleMesoscopicLogPathPairProbability_map_fst {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) (u v : UnitAddCircle) :
    (ringWindowCircleMesoscopicLogPathPairProbability (W := W) k left U b u v).map Prod.fst =
      ringWindowCircleMesoscopicLogPathProbability (W := W) k left U b u := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ringWindowCircleMesoscopicLogPathPairProbability,ringWindowCircleMesoscopicLogPathProbability,
    ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map measurable_fst ((measurable_circleRingMesoscopicLogPath _ _ _).prodMk
    (measurable_circleRingMesoscopicLogPath _ _ _))

theorem ringWindowCircleMesoscopicLogPathPairProbability_map_snd {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) (u v : UnitAddCircle) :
    (ringWindowCircleMesoscopicLogPathPairProbability (W := W) k left U b u v).map Prod.snd =
      ringWindowCircleMesoscopicLogPathProbability (W := W) k left U b v := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ringWindowCircleMesoscopicLogPathPairProbability,ringWindowCircleMesoscopicLogPathProbability,
    ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map measurable_snd ((measurable_circleRingMesoscopicLogPath _ _ _).prodMk
    (measurable_circleRingMesoscopicLogPath _ _ _))

set_option maxHeartbeats 8500000 in
theorem circleRingMesoscopicLogPath_grid_apply (k : ℕ) (W : ℝ)
    (b i j : Fin (k+1)) (hb : 0 < b.val) (hj : j.val ≤ b.val) (f : Segment)
    (hLoop : f 1 = f 0) (hPos : ∀ t, 0 < f t) :
    circleRingMesoscopicLogPath W b (blockCoordinate i:UnitAddCircle) (ringPeriodicPath f)
      (mesoscopicGridTime b hb j hj) = (Real.sqrt W/Real.sqrt (b.val:ℝ))*
      (Real.log (f (quadraticRingSiteTime (i+j)))-Real.log (f (quadraticRingSiteTime i))) := by
  have hf : ∀ t, 0 < ringPeriodicPath f t := positive_ringPeriodicPath_of_loop _ hLoop hPos
  have hT := congrArg (fun t : unitInterval ↦ ((t:ℝ):UnitAddCircle))
    (unitIntervalScaledTime_mesoscopicGridTime b hb j hj)
  change (((quadraticRingSiteTime b:ℝ)*(mesoscopicGridTime b hb j hj:ℝ)):UnitAddCircle) =
    (blockCoordinate j:UnitAddCircle) at hT
  rw [circleRingMesoscopicLogPath_apply_of_pos _ _ _ _ hf,hT,← coe_blockCoordinate_add]
  have hRead (a : Fin (k+1)) : ringPeriodicPath f (blockCoordinate a:UnitAddCircle) = f (quadraticRingSiteTime a) := by
    change ringPeriodicPath f (((quadraticRingSiteTime a:ℝ)):UnitAddCircle) = _
    exact ringPeriodicPath_apply_coe_of_loop f hLoop (quadraticRingSiteTime a)
  rw [hRead,hRead]

set_option maxHeartbeats 10400000 in
theorem ringWindowCircleMesoscopicLogPathPairProbability_map_grid_eval {ι : Type*} [Fintype ι]
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1) (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (b i j : Fin (k+1)) (hb : 0 < b.val) (a : ι → Fin (k+1)) (ha : ∀ t, (a t).val ≤ b.val)
    (branch : ι → Bool) :
    (ringWindowCircleMesoscopicLogPathPairProbability (W := m+2) k left U b
      (blockCoordinate i:UnitAddCircle) (blockCoordinate j:UnitAddCircle)).map
        (ringBranchEuclideanEval branch (fun t ↦ mesoscopicGridTime b hb (a t) (ha t))) =
      (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U).map
        (ringPhysicalCommonScaleArcLogMassVector ((m+2:ℕ):ℝ) b.val
          (fun t ↦ if branch t then j else i) a) := by
  let W : ℝ := (m+2:ℕ)
  let μ := (ringWindowScaledMassProbability (W := m+2) k left U : Measure Segment)
  let P := (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ))
  let F (f : Profile) := (circleRingMesoscopicLogPath W b (blockCoordinate i:UnitAddCircle) f,
    circleRingMesoscopicLogPath W b (blockCoordinate j:UnitAddCircle) f)
  let E := ringBranchEuclideanEval branch (fun t ↦ mesoscopicGridTime b hb (a t) (ha t))
  let J := ringPhysicalCommonScaleArcLogMassVector W b.val (fun t ↦ if branch t then j else i) a
  let V (f : Segment) (d : Fin (k+1)) := f (quadraticRingSiteTime d)
  have hV : Measurable V := Measurable.of_eval fun d ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime d)
  have hR := continuous_ringPeriodicPath.measurable
  have hF : Measurable F := (measurable_circleRingMesoscopicLogPath _ _ _).prodMk
    (measurable_circleRingMesoscopicLogPath _ _ _)
  have hE := E.continuous.measurable
  have hJ : Measurable J := measurable_ringPhysicalCommonScaleArcLogMassVector _ _ _ _
  have hP : μ.map V = P := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical m k hk left hU hBulk hCount)
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.map ringPeriodicPath).map F).map E = P.map J
  rw [Measure.map_map hF hR,Measure.map_map hE (hF.comp hR),← hP,Measure.map_map hJ hV]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := m+2) k left U,
    ae_ringWindowScaledMassProbability_path_pos (W := m+2) k left U] with f hLoop hPos
  ext t
  change E (F (ringPeriodicPath f)) t = J (V f) t
  rw [show E = ringBranchEuclideanEval branch (fun t ↦ mesoscopicGridTime b hb (a t) (ha t)) from rfl,
    ringBranchEuclideanEval_apply]
  change (if branch t then (F (ringPeriodicPath f)).2 else (F (ringPeriodicPath f)).1)
      (mesoscopicGridTime b hb (a t) (ha t)) =
    (Real.sqrt W/Real.sqrt (b.val:ℝ))*
      (Real.log (f (quadraticRingSiteTime ((if branch t then j else i)+a t)))-
        Real.log (f (quadraticRingSiteTime (if branch t then j else i))))
  cases branch t
  · exact circleRingMesoscopicLogPath_grid_apply k W b i (a t) hb (ha t) f hLoop hPos
  · exact circleRingMesoscopicLogPath_grid_apply k W b j (a t) hb (ha t) f hLoop hPos

end NHBandPoisson
