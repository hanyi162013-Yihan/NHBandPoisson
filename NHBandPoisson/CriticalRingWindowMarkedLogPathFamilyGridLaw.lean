module

public import NHBandPoisson.CriticalRingCircleLogPathFamilyGridLaw
public import NHBandPoisson.CriticalRingWindowProfileArcLogMassChordVector

/-! Keep the entire mass profile while evaluating the logarithmic
increments on finitely many circular arcs. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

local notation "Segment" => C(unitInterval, ℝ)

def ringWindowMassMesoscopicLogPathFamilyProbability {J : Type*} [Fintype J]
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1))
    (u : J → UnitAddCircle) : ProbabilityMeasure (Segment × (J → Segment)) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,fun j ↦ circleRingMesoscopicLogPath (W:ℝ) b (u j) (ringPeriodicPath f)))

theorem ringWindowMassMesoscopicLogPathFamilyProbability_map_fst {J : Type*} [Fintype J]
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) (u : J → UnitAddCircle) :
    (ringWindowMassMesoscopicLogPathFamilyProbability (W := W) k left U b u).map Prod.fst =
      ringWindowScaledMassProbability (W := W) k left U := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ringWindowMassMesoscopicLogPathFamilyProbability,ProbabilityMeasure.toMeasure_map]
  let F (f : Segment) := (f,fun j ↦ circleRingMesoscopicLogPath (W:ℝ) b (u j) (ringPeriodicPath f))
  have hF : Measurable F := measurable_id.prodMk (Measurable.of_eval fun j ↦
    (measurable_circleRingMesoscopicLogPath _ _ (u j)).comp continuous_ringPeriodicPath.measurable)
  change ((_ : Measure Segment).map F).map Prod.fst = _
  rw [Measure.map_map measurable_fst hF]
  exact Measure.map_id

theorem ringWindowMassMesoscopicLogPathFamilyProbability_map_snd {J : Type*} [Fintype J]
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) (u : J → UnitAddCircle) :
    (ringWindowMassMesoscopicLogPathFamilyProbability (W := W) k left U b u).map Prod.snd =
      ringWindowCircleMesoscopicLogPathFamilyProbability (W := W) k left U b u := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ringWindowMassMesoscopicLogPathFamilyProbability,ringWindowCircleMesoscopicLogPathFamilyProbability,
    ProbabilityMeasure.toMeasure_map]
  let F f := fun j ↦ circleRingMesoscopicLogPath (W:ℝ) b (u j) f
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_circleRingMesoscopicLogPath _ _ (u j)
  have hR := continuous_ringPeriodicPath.measurable
  let G (f : Segment) := (f,F (ringPeriodicPath f))
  have hG : Measurable G := measurable_id.prodMk (hF.comp hR)
  change ((_ : Measure Segment).map G).map Prod.snd = ((_ : Measure Segment).map ringPeriodicPath).map F
  rw [Measure.map_map measurable_snd hG,Measure.map_map hF hR]
  rfl

set_option maxHeartbeats 10500000 in
theorem ringWindowMassMesoscopicLogPathFamilyProbability_map_grid_eval_eq_rescale
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {W : ℕ} (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) (i : J → Fin (k+1))
    (hb : 0 < b.val) (a : I → Fin (k+1)) (ha : ∀ t, (a t).val ≤ b.val)
    (hPos : ∀ t, 0 < (a t).val) (branch : I → J) :
    (ringWindowMassMesoscopicLogPathFamilyProbability (W := W) k left U b
      (fun j ↦ (blockCoordinate (i j):UnitAddCircle))).map
        (Prod.map id (ringFamilyEuclideanEval branch (fun t ↦ mesoscopicGridTime b hb (a t) (ha t)))) =
    (ringWindowMassProfileArcLogMassChordVectorProbability (W := W) k left U (i ∘ branch) a).map
      (Prod.map id (gaussianDiagonalMap (fun t ↦ Real.sqrt (((a t).val:ℝ)/(b.val:ℝ))))) := by
  let μ := (ringWindowScaledMassProbability (W := W) k left U : Measure Segment)
  let F (f : Segment) := (f,fun j ↦ circleRingMesoscopicLogPath (W:ℝ) b
    (blockCoordinate (i j):UnitAddCircle) (ringPeriodicPath f))
  let E := ringFamilyEuclideanEval branch (fun t ↦ mesoscopicGridTime b hb (a t) (ha t))
  let Z := ringPathScaledArcLogMassChordVector k (W:ℝ) (i ∘ branch) a
  let G (f : Segment) := (f,Z f)
  let D := gaussianDiagonalMap (fun t ↦ Real.sqrt (((a t).val:ℝ)/(b.val:ℝ)))
  have hF : Measurable F := measurable_id.prodMk (Measurable.of_eval fun j ↦
    (measurable_circleRingMesoscopicLogPath _ _ (blockCoordinate (i j):UnitAddCircle)).comp
      continuous_ringPeriodicPath.measurable)
  have hG : Measurable G := measurable_id.prodMk (measurable_ringPathScaledArcLogMassChordVector _ _ _ _)
  have hE : Measurable (Prod.map id E (α₁ := Segment)) := measurable_id.prodMap E.continuous.measurable
  have hD : Measurable (Prod.map id D (α₁ := Segment)) := measurable_id.prodMap D.continuous.measurable
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map F).map (Prod.map id E) = (μ.map G).map (Prod.map id D)
  rw [Measure.map_map hE hF,Measure.map_map hD hG]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := W) k left U,
    ae_ringWindowScaledMassProbability_path_pos (W := W) k left U] with f hf hPosF
  let x (j : Fin (k+1)) := f (quadraticRingSiteTime j)
  have hRead : E (F f).2 = ringPhysicalCommonScaleArcLogMassVector (W:ℝ) b.val (i ∘ branch) a x := by
    ext t
    exact circleRingMesoscopicLogPath_grid_apply k (W:ℝ) b (i (branch t)) (a t) hb (ha t) f hf hPosF
  have hScale := congrFun (ringPhysicalCommonScaleArcLogMassVector_eq_rescale (b := b.val)
    (W:ℝ) (i ∘ branch) a hPos) x
  change (f,E (F f).2) = (f,D (Z f))
  exact congrArg (fun y ↦ (f,y)) (hRead.trans hScale)

end NHBandPoisson
