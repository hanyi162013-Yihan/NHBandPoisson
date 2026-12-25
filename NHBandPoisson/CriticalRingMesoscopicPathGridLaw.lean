module

public import NHBandPoisson.CriticalRingMesoscopicTimeGrid
public import NHBandPoisson.CriticalRingLocalBrownianMarginals
public import NHBandPoisson.CriticalRingWindowMicroscopicMassTangent
public import NHBandPoisson.CriticalRingWindowMassIncrements

/-! Evaluating the mesoscopic log path on its grid gives exactly
the normalized logarithmic differences of the physical block masses. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

local notation "Path" => C(unitInterval, ℝ)

theorem mesoscopicScale_mul_widthFactor {L W b : ℝ} (hL : 0 < L) (hW : 0 < W) (hb : 0 < b) :
    (Real.sqrt W/Real.sqrt b)*Real.sqrt (L/W) = (Real.sqrt (b/L))⁻¹ := by
  rw [Real.sqrt_div hL.le,Real.sqrt_div hb.le,inv_div]
  field_simp [(Real.sqrt_pos.mpr hW).ne',(Real.sqrt_pos.mpr hb).ne']

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
theorem ringPathEuclideanEval_comp_mesoscopicZoom_eq_physical
    {W k : ℕ} (hW : 0 < W) (b : Fin (k+1)) (hb : 0 < b.val)
    (j : ι → Fin (k+1)) (hj : ∀ i, (j i).val ≤ b.val) :
    let a := Real.sqrt (((k+1:ℕ):ℝ)/(W:ℝ))
    let V (f : Path) (i : Fin (k+1)) := f (quadraticRingSiteTime i)
    (ringPathEuclideanEval (fun i ↦ mesoscopicGridTime b hb (j i) (hj i))) ∘
      criticalRingMassZoomPath (quadraticRingSiteTime b) =
      ringPhysicalMesoscopicLogMassVector (W:ℝ) b.val 0 j ∘ V ∘ ringScaledBlockMassPath (k+1) a := by
  intro a V
  let L := k+1
  let T := criticalRingMassZoomPath (quadraticRingSiteTime b)
  let A := ringScaledBlockMassPath L a
  have hL : 0 < L := Nat.succ_pos _
  funext f
  ext i
  change ringPathEuclideanEval (fun i ↦ mesoscopicGridTime b hb (j i) (hj i)) (T f) i =
    (Real.sqrt (W:ℝ)/Real.sqrt (b.val:ℝ))*
      (Real.log (A f (quadraticRingSiteTime (0+j i)))-Real.log (A f (quadraticRingSiteTime (0:Fin L))))
  rw [ringPathEuclideanEval_apply,show T = criticalRingMassZoomPath (quadraticRingSiteTime b) from rfl,
    criticalRingMassZoomPath_apply,unitIntervalScaledTime_mesoscopicGridTime,zero_add,
    quadraticRingSiteTime_zero_eq,show A = ringScaledBlockMassPath L a from rfl,
    log_ringScaledBlockMassPath_sub hL,← mul_assoc]
  have hScale := mesoscopicScale_mul_widthFactor (Nat.cast_pos.mpr hL)
    (Nat.cast_pos.mpr hW) (Nat.cast_pos.mpr hb)
  change (Real.sqrt ((b.val:ℝ)/(L:ℝ)))⁻¹*(f (quadraticRingSiteTime (j i))-f 0) =
    (Real.sqrt (W:ℝ)/Real.sqrt (b.val:ℝ)*Real.sqrt ((L:ℝ)/(W:ℝ)))*(f (quadraticRingSiteTime (j i))-f 0)
  rw [hScale]

set_option maxHeartbeats 10600000 in
theorem ringWindowMesoscopicLogPathProbability_map_grid_eval
    (m k : ℕ) (hk : 4 ≤ k+1) (left : Bool) {U : Set ℂ} (hU : MeasurableSet U)
    (hBulk : ∀ z ∈ U, ‖z‖ ≤ 1) (hCount : 0 < (expectedSpectrum (matrixLaw (m+2) (k+1))).real U)
    (b : Fin (k+1)) (hb : 0 < b.val) (j : ι → Fin (k+1)) (hj : ∀ i, (j i).val ≤ b.val) :
    (ringWindowMesoscopicLogPathProbability (W := m+2) k left U b).map
      (ringPathEuclideanEval (fun i ↦ mesoscopicGridTime b hb (j i) (hj i))) =
      (ringWindowPhysicalBlockMassProbability (m+2) (k+1) left U).map
        (ringPhysicalMesoscopicLogMassVector ((m+2:ℕ):ℝ) b.val 0 j) := by
  let W := m+2
  let L := k+1
  let P := (ringWindowLogMassProbability (W := W) k left U : Measure Path)
  let Z := (ringWindowPhysicalBlockMassProbability W L left U : Measure (Fin L → ℝ))
  let a := Real.sqrt ((L:ℝ)/(W:ℝ))
  let A := ringScaledBlockMassPath L a
  let V (f : Path) (i : Fin L) := f (quadraticRingSiteTime i)
  let J := ringPhysicalMesoscopicLogMassVector (W:ℝ) b.val (0:Fin L) j
  let T := criticalRingMassZoomPath (quadraticRingSiteTime b)
  let E := ringPathEuclideanEval (fun i ↦ mesoscopicGridTime b hb (j i) (hj i))
  have hL : 0 < L := Nat.succ_pos _
  have hA : Measurable A := (continuous_ringScaledBlockMassPath hL _).measurable
  have hV : Measurable V := Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (quadraticRingSiteTime i)
  have hJ : Measurable J := measurable_ringPhysicalMesoscopicLogMassVector _ _ _ _
  have hT : Measurable T := (continuous_criticalRingMassZoomPath _).measurable
  have hE : Measurable E := E.continuous.measurable
  have hP : (P.map A).map V = Z := by
    have h := congrArg ProbabilityMeasure.toMeasure
      (ringWindowScaledMassProbability_map_siteEval_eq_physical m k hk left hU hBulk hCount)
    rw [ringWindowScaledMassProbability_eq_map] at h
    exact h
  have hRead : E ∘ T = J ∘ V ∘ A :=
    ringPathEuclideanEval_comp_mesoscopicZoom_eq_physical (by dsimp [W]; omega) b hb j hj
  apply ProbabilityMeasure.toMeasure_injective
  change (P.map T).map E = Z.map J
  rw [Measure.map_map hE hT,hRead,← hP,Measure.map_map hV hA,Measure.map_map hJ (hV.comp hA)]

end NHBandPoisson
