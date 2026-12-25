module

public import NHBandPoisson.CriticalRingWindowJointDisjointMesoscopicLogPaths
public import NHBandPoisson.SpatialMesoscopicMassPathTransform

/-! Convert the independent mesoscopic log paths into mass differences
using the full profile evaluated at the limiting starting sites. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Segment" => C(unitInterval, ℝ)

variable {J : Type*} [Fintype J]

def ringWindowMassMesoscopicMassPathFamilyProbability {W : ℕ} (k : ℕ) (left : Bool)
    (U : Set ℂ) (b : Fin (k+1)) (u : J → UnitAddCircle) : ProbabilityMeasure (Segment × (J → Segment)) :=
  (ringWindowScaledMassProbability (W := W) k left U).map
    (fun f ↦ (f,fun j ↦ circleRingMesoscopicMassPath (W:ℝ) b (u j) (ringPeriodicPath f)))

def ringMesoscopicMassPathFamilyFromLog (η : ℝ) (u : J → UnitAddCircle)
    (p : Segment × (J → Segment)) : Segment × (J → Segment) :=
  (p.1,fun j ↦ (ringPeriodicPath p.1 (u j)) •
    (p.2 j*(expSubOneQuotient.comp (η • p.2 j))))

omit [Fintype J] in
theorem continuous_ringMesoscopicMassPathFamilyFromLog_joint :
    Continuous (fun q : (ℝ × (J → UnitAddCircle)) × (Segment × (J → Segment)) ↦
      ringMesoscopicMassPathFamilyFromLog q.1.1 q.1.2 q.2) := by
  let X := (ℝ × (J → UnitAddCircle)) × (Segment × (J → Segment))
  have hη : Continuous (fun q : X ↦ q.1.1) := continuous_fst.comp continuous_fst
  have hp : Continuous (fun q : X ↦ q.2.1) := continuous_fst.comp continuous_snd
  refine hp.prodMk (continuous_pi fun j ↦ ?_)
  have hU : Continuous (fun q : X ↦ q.1.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_fst)
  have hZ : Continuous (fun q : X ↦ q.2.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  have hF : Continuous (fun q : X ↦ ringPeriodicPath q.2.1 (q.1.2 j)) :=
    continuous_eval.comp ((continuous_ringPeriodicPath.comp hp).prodMk hU)
  have hExp : Continuous (fun q : X ↦ expSubOneQuotient.comp (q.1.1 • q.2.2 j)) :=
    (expSubOneQuotient.continuous_postcomp (X := unitInterval)).comp (hη.smul hZ)
  exact hF.smul (hZ.mul hExp)

omit [Fintype J] in
theorem continuous_ringMesoscopicMassPathFamilyFromLog (η : ℝ) (u : J → UnitAddCircle) :
    Continuous (ringMesoscopicMassPathFamilyFromLog η u) := by
  have h : Continuous (fun p : Segment × (J → Segment) ↦ ((η,u),p)) := continuous_const.prodMk continuous_id
  exact continuous_ringMesoscopicMassPathFamilyFromLog_joint.comp h

omit [Fintype J] in
theorem ringMesoscopicMassPathFamilyFromLog_zero (u : J → UnitAddCircle)
    (p : Segment × (J → Segment)) :
    ringMesoscopicMassPathFamilyFromLog 0 u p = (p.1,fun j ↦ ringPeriodicPath p.1 (u j) • p.2 j) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  ext t
  simp [ringMesoscopicMassPathFamilyFromLog]

theorem ringWindowMassMesoscopicMassPathFamilyProbability_eq_map {W : ℕ} (hW : 0 < W)
    (k : ℕ) (left : Bool) (U : Set ℂ) (b : Fin (k+1)) (hb : 0 < b.val)
    (i : J → Fin (k+1)) :
    ringWindowMassMesoscopicMassPathFamilyProbability (W := W) k left U b
        (fun j ↦ (blockCoordinate (i j):UnitAddCircle)) =
      (ringWindowMassMesoscopicLogPathFamilyProbability (W := W) k left U b
        (fun j ↦ (blockCoordinate (i j):UnitAddCircle))).map
        (ringMesoscopicMassPathFamilyFromLog (Real.sqrt ((b.val:ℝ)/(W:ℝ)))
          (fun j ↦ (blockCoordinate (i j):UnitAddCircle))) := by
  let μ := (ringWindowScaledMassProbability (W := W) k left U : Measure Segment)
  let u (j : J) := (blockCoordinate (i j):UnitAddCircle)
  let η := Real.sqrt ((b.val:ℝ)/(W:ℝ))
  let F (f : Segment) := (f,fun j ↦ circleRingMesoscopicLogPath (W:ℝ) b (u j) (ringPeriodicPath f))
  let D := ringMesoscopicMassPathFamilyFromLog η u
  have hF : Measurable F := measurable_id.prodMk (Measurable.of_eval fun j ↦
    (measurable_circleRingMesoscopicLogPath _ _ (u j)).comp continuous_ringPeriodicPath.measurable)
  have hD : Measurable D := (continuous_ringMesoscopicMassPathFamilyFromLog η u).measurable
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map (fun f ↦ (f,fun j ↦ circleRingMesoscopicMassPath (W:ℝ) b (u j) (ringPeriodicPath f))) =
    (μ.map F).map D
  rw [Measure.map_map hD hF]
  apply Measure.map_congr
  filter_upwards [ae_ringWindowScaledMassProbability_one_eq_zero (W := W) k left U,
    ae_ringWindowScaledMassProbability_path_pos (W := W) k left U] with f hLoop hPos
  have hPos' := positive_ringPeriodicPath_of_loop f hLoop hPos
  refine Prod.ext rfl (funext fun j ↦ ?_)
  exact congrArg Prod.snd (spatialMesoscopicMassPathPoint_logPath (Nat.cast_pos.mpr hW)
    b (i j) hb (ringPeriodicPath f) hPos').symm

def ringMassMesoscopicBrownianFamilyLaw (u : J → UnitAddCircle) (Q : ProbabilityMeasure Segment) :
    ProbabilityMeasure (Segment × (J → Segment)) :=
  (Q.prod (criticalRingLocalBrownianFamilyLaw J)).map (fun p ↦
    (p.1,fun j ↦ ringPeriodicPath p.1 (u j) • p.2 j))

set_option maxHeartbeats 15500000 in
theorem tendsto_ringWindowMassDisjointMesoscopicMassPathFamilyProbability_of_profileLimit
    {J : Type*} [Fintype J] [DecidableEq J]
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop)
    (hWidth : Tendsto (fun n ↦ ((m n+2:ℕ):ℝ)) atTop atTop)
    {A₀ A : ℝ} (hA₀ : 0 < A₀) (hA : 0 < A)
    (hLower : ∀ᶠ n in atTop, A₀ ≤ ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ))
    (hUpper : ∀ᶠ n in atTop, ((k n+1:ℕ):ℝ)/((m n+2:ℕ):ℝ) ≤ A)
    (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) (hr' : ∀ n, r n ≤ 1)
    (hRadius : Tendsto (fun n ↦ ((k n+1:ℕ):ℝ)*(r n)^2) atTop (𝓝 0))
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hSub : ∀ n, ∀ z ∈ U n, ‖z‖ ≤ r n)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    (left : ℕ → Bool) (b : ∀ n, Fin (k n+1)) (hb : ∀ n, 0 < (b n).val)
    (hBlock : Tendsto (fun n ↦ (b n).val) atTop atTop)
    (hRate : Tendsto (fun n ↦ ((b n).val:ℝ)/((m n+2:ℕ):ℝ)) atTop (𝓝 0))
    (i : ∀ n, J → Fin (k n+1))
    (hDisjoint : ∀ᶠ n in atTop, Pairwise (fun a c ↦ Disjoint (ringArcBonds (i n a) (b n))
      (ringArcBonds (i n c) (b n)))) 
    (u : J → UnitAddCircle)
    (hu : ∀ j, Tendsto (fun n ↦ (blockCoordinate (i n j):UnitAddCircle)) atTop (𝓝 (u j)))
    {Q : ProbabilityMeasure Segment}
    (hQ : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) (left n) (U n))
      atTop (𝓝 Q)) :
    Tendsto (fun n ↦ ringWindowMassMesoscopicMassPathFamilyProbability (W := m n+2) (k n) (left n) (U n)
      (b n) (fun j ↦ (blockCoordinate (i n j):UnitAddCircle)))
      atTop (𝓝 (ringMassMesoscopicBrownianFamilyLaw u Q)) := by
  let P (n : ℕ) := ringWindowMassMesoscopicLogPathFamilyProbability (W := m n+2) (k n) (left n) (U n)
    (b n) (fun j ↦ (blockCoordinate (i n j):UnitAddCircle))
  let η (n : ℕ) := Real.sqrt (((b n).val:ℝ)/((m n+2:ℕ):ℝ))
  let s (n : ℕ) (j : J) := (blockCoordinate (i n j):UnitAddCircle)
  have hP : Tendsto P atTop (𝓝 (Q.prod (criticalRingLocalBrownianFamilyLaw J))) :=
    tendsto_ringWindowMassDisjointMesoscopicLogPathFamilyProbability_of_profileLimit
      m k hk hK hWidth hA₀ hA hLower hUpper r hr hr' hRadius U hU hSub hCount left b hb hBlock hRate i hDisjoint hQ
  have hη : Tendsto η atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Function.comp_def,η] using (Real.continuous_sqrt.tendsto 0).comp hRate
  have hs : Tendsto s atTop (𝓝 u) := tendsto_pi_nhds.mpr hu
  have hT := (continuous_probabilityMeasure_map_of_joint_continuous
    (continuous_ringMesoscopicMassPathFamilyFromLog_joint (J := J))).continuousAt.tendsto.comp
      ((hη.prodMk_nhds hs).prodMk_nhds hP)
  have hD : ringMesoscopicMassPathFamilyFromLog 0 u =
      (fun p : Segment × (J → Segment) ↦ (p.1,fun j ↦ ringPeriodicPath p.1 (u j) • p.2 j)) :=
    funext (ringMesoscopicMassPathFamilyFromLog_zero u)
  change Tendsto (fun n ↦ (P n).map (ringMesoscopicMassPathFamilyFromLog (η n) (s n)))
    atTop (𝓝 ((Q.prod (criticalRingLocalBrownianFamilyLaw J)).map (ringMesoscopicMassPathFamilyFromLog 0 u))) at hT
  rw [hD] at hT
  exact hT.congr fun n ↦ (ringWindowMassMesoscopicMassPathFamilyProbability_eq_map
    (by omega : 0 < m n+2) (k n) (left n) (U n) (b n) (hb n) (i n)).symm

end NHBandPoisson
