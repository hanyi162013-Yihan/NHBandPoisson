module

public import NHBandPoisson.CriticalRingCircleLogPathPairGridLaw
public import NHBandPoisson.FiniteBrownianBranchMarginals

/-! The evaluations of a family of circular log paths at lattice
times are common-scale logarithmic chords of the physical block masses. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

local notation "Segment" => C(unitInterval, ℝ)
local notation "Profile" => C(UnitAddCircle, ℝ)

def ringWindowCircleMesoscopicLogPathFamilyProbability {J : Type*} [Fintype J]
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1))
    (u : J → UnitAddCircle) : ProbabilityMeasure (J → Segment) :=
  ((ringWindowScaledMassProbability (W := W) k left U).map ringPeriodicPath).map
    (fun f j ↦ circleRingMesoscopicLogPath (W:ℝ) b (u j) f)

theorem ringWindowCircleMesoscopicLogPathFamilyProbability_map_eval {J : Type*} [Fintype J]
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) (u : J → UnitAddCircle) (j : J) :
    (ringWindowCircleMesoscopicLogPathFamilyProbability (W := W) k left U b u).map (Function.eval j) =
      ringWindowCircleMesoscopicLogPathProbability (W := W) k left U b (u j) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ringWindowCircleMesoscopicLogPathFamilyProbability,ringWindowCircleMesoscopicLogPathProbability,
    ProbabilityMeasure.toMeasure_map]
  exact Measure.map_map (measurable_pi_apply j) (Measurable.of_eval
    fun i ↦ measurable_circleRingMesoscopicLogPath _ _ (u i))

set_option maxHeartbeats 10400000 in
theorem ringWindowCircleMesoscopicLogPathFamilyProbability_map_grid_eval
    {I J : Type*} [Fintype I] [Fintype J]
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1) (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (b : Fin (k+1)) (i : J → Fin (k+1)) (hb : 0 < b.val)
    (a : I → Fin (k+1)) (ha : ∀ t, (a t).val ≤ b.val) (branch : I → J) :
    (ringWindowCircleMesoscopicLogPathFamilyProbability (W := m+2) k left U b
      (fun j ↦ (blockCoordinate (i j):UnitAddCircle))).map
        (ringFamilyEuclideanEval branch (fun t ↦ mesoscopicGridTime b hb (a t) (ha t))) =
      (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U).map
        (ringPhysicalCommonScaleArcLogMassVector ((m+2:ℕ):ℝ) b.val (i ∘ branch) a) := by
  let W : ℝ := (m+2:ℕ)
  let μ := (ringWindowScaledMassProbability (W := m+2) k left U : Measure Segment)
  let P := (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U : Measure (Fin (k+1) → ℝ))
  let F (f : Profile) (j : J) := circleRingMesoscopicLogPath W b (blockCoordinate (i j):UnitAddCircle) f
  let E := ringFamilyEuclideanEval branch (fun t ↦ mesoscopicGridTime b hb (a t) (ha t))
  let G := ringPhysicalCommonScaleArcLogMassVector W b.val (i ∘ branch) a
  let V (f : Segment) (d : Fin (k+1)) := f (quadraticRingSiteTime d)
  have hV : Measurable V := Measurable.of_eval fun d ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime d)
  have hR := continuous_ringPeriodicPath.measurable
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_circleRingMesoscopicLogPath _ _
    (blockCoordinate (i j):UnitAddCircle)
  have hE := E.continuous.measurable
  have hG : Measurable G := measurable_ringPhysicalCommonScaleArcLogMassVector _ _ _ _
  have hP : μ.map V = P := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_map_siteEval_eq_physical m k hk left hU hBulk hCount)
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ.map ringPeriodicPath).map F).map E = P.map G
  rw [Measure.map_map hF hR,Measure.map_map hE (hF.comp hR),← hP,Measure.map_map hG hV]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := m+2) k left U,
    ae_ringWindowScaledMassProbability_path_pos (W := m+2) k left U] with f hLoop hPos
  ext t
  exact circleRingMesoscopicLogPath_grid_apply k W b (i (branch t)) (a t) hb (ha t) f hLoop hPos

end NHBandPoisson
