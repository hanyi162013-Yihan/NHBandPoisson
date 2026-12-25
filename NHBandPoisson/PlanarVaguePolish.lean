module

public import NHBandPoisson.PlanarVagueSecondCountable
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! The countable rational test coordinates realize planar locally finite
measures as a closed subspace of a countable product of real lines. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology CompactlySupported

namespace NHBandPoisson.PlanarVagueMeasure

set_option maxHeartbeats 2500000 in
theorem cauchySeq_testIntegral_of_tendsto_vagueCoordinates {p : ℕ → PlanarVagueMeasure}
    {y : VagueTestIndex → ℝ} (h : Tendsto (vagueCoordinates ∘ p) atTop (𝓝 y))
    (f : C_c(ℂ, ℝ)) : CauchySeq (fun n ↦ testIntegral f (p n)) := by
  have hCoordinate (n : ℕ) (P : MvPolynomial (Fin 2) ℚ) :
      Tendsto (fun a ↦ testIntegral (rationalPlanarVagueTest n P) (p a))
        atTop (𝓝 (y (n, P))) :=
    tendsto_pi_nhds.mp h (n, P)
  obtain ⟨R, _, hSupport⟩ := f.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℂ)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hF : Function.support (f : ℂ → ℝ) ⊆ closedBall (0 : ℂ) (n : ℝ) :=
    subset_closure.trans (hSupport.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall hn.le)))
  let K := closedBall (0 : ℂ) ((n : ℝ) + 1)
  have hFK : Function.support (f : ℂ → ℝ) ⊆ K := hF.trans (closedBall_subset_closedBall (by linarith))
  let C := |y (n + 1, 1)| + 1
  have hC : 0 < C := by positivity
  have hY : y (n + 1, 1) < C := by dsimp only [C]; linarith [le_abs_self (y (n + 1, 1))]
  have hCut : Tendsto (fun a ↦ testIntegral (planarRadiusCutoff (n + 1)) (p a)) atTop (𝓝 (y (n + 1, 1))) := by
    simpa only [rationalPlanarVagueTest_one] using hCoordinate (n + 1) 1
  have hMass : ∀ᶠ a in atTop, (p a).measure.real K ≤ C := by
    filter_upwards [(tendsto_order.mp hCut).2 C hY] with a ha
    have hBound := measureReal_closedBall_le_testIntegral_cutoff (p a) (n + 1)
    rw [Nat.cast_add, Nat.cast_one] at hBound
    exact hBound.trans ha.le
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let η := ε / (4 * C)
  have hη : 0 < η := by unfold η; positivity
  have hηC : η * C = ε / 4 := by unfold η; field_simp [hC.ne']
  obtain ⟨P, hNear⟩ := exists_rationalPlanarVagueTest_uniformApproximation f n hF hη
  let g := rationalPlanarVagueTest n P
  have hG : Function.support (g : ℂ → ℝ) ⊆ K := support_rationalPlanarVagueTest_subset n P
  have hApprox (m : PlanarVagueMeasure) :
      |testIntegral f m - testIntegral g m| ≤ η * m.measure.real K :=
    abs_testIntegral_sub_le_uniformApprox (isCompact_closedBall _ _) m f g hFK hG
      (fun w ↦ by rw [abs_sub_comm]; exact hNear w)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hMass
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp (hCoordinate n P).cauchySeq (ε / 4) (by positivity)
  refine ⟨max N M, fun a ha b hb ↦ ?_⟩
  have hA := (hApprox (p a)).trans (mul_le_mul_of_nonneg_left (hN a ((le_max_left _ _).trans ha)) hη.le)
  have hB := (hApprox (p b)).trans (mul_le_mul_of_nonneg_left (hN b ((le_max_left _ _).trans hb)) hη.le)
  have hGDiff := hM a ((le_max_right _ _).trans ha) b ((le_max_right _ _).trans hb)
  rw [Real.dist_eq] at hGDiff ⊢
  rw [abs_sub_comm] at hB
  have hFirst := abs_sub_le (testIntegral f (p a)) (testIntegral g (p a)) (testIntegral f (p b))
  have hSecond := abs_sub_le (testIntegral g (p a)) (testIntegral g (p b)) (testIntegral f (p b))
  linarith only [hA, hB, hGDiff, hFirst, hSecond, hηC, hε]

set_option maxHeartbeats 2600000 in
theorem exists_tendsto_of_tendsto_vagueCoordinates {p : ℕ → PlanarVagueMeasure}
    {y : VagueTestIndex → ℝ} (h : Tendsto (vagueCoordinates ∘ p) atTop (𝓝 y)) :
    ∃ q : PlanarVagueMeasure, Tendsto p atTop (𝓝 q) := by
  choose l hl using fun f ↦ cauchySeq_tendsto_of_complete (cauchySeq_testIntegral_of_tendsto_vagueCoordinates h f)
  let Λ : C_c(ℂ, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀
    { toFun := l
      map_add' := fun f g ↦ tendsto_nhds_unique (hl (f + g)) (by
        have hfg (n : ℕ) : testIntegral (f + g) (p n) = testIntegral f (p n) + testIntegral g (p n) :=
          map_add (CompactlySupportedContinuousMap.integralPositiveLinearMap (p n).measure) f g
        simpa only [hfg] using (hl f).add (hl g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hl (c • f)) (by
        have hcf (n : ℕ) : testIntegral (c • f) (p n) = c • testIntegral f (p n) :=
          map_smul (CompactlySupportedContinuousMap.integralPositiveLinearMap (p n).measure) c f
        simpa only [hcf, RingHom.id_apply] using (hl f).const_smul c) }
    (by
      intro f hf
      change 0 ≤ l f
      exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hl f)
        (fun n ↦ integral_nonneg (μ := (p n).measure) hf))
  let q : PlanarVagueMeasure := ⟨RealRMK.rieszMeasure Λ, inferInstance⟩
  refine ⟨q, tendsto_iff_testIntegral.mpr fun f ↦ ?_⟩
  have hRep : testIntegral f q = l f := RealRMK.integral_rieszMeasure Λ f
  rw [hRep]
  exact hl f

theorem isClosed_range_vagueCoordinates : IsClosed (range vagueCoordinates) := by
  apply IsSeqClosed.isClosed
  intro u y hU hY
  choose p hp using hU
  have h : Tendsto (vagueCoordinates ∘ p) atTop (𝓝 y) := hY.congr fun n ↦ (hp n).symm
  obtain ⟨q, hq⟩ := exists_tendsto_of_tendsto_vagueCoordinates h
  exact ⟨q, tendsto_nhds_unique ((continuous_vagueCoordinates.tendsto q).comp hq) h⟩

theorem isClosedEmbedding_vagueCoordinates : Topology.IsClosedEmbedding vagueCoordinates :=
  ⟨isEmbedding_vagueCoordinates, isClosed_range_vagueCoordinates⟩

instance : IsCompletelyMetrizableSpace PlanarVagueMeasure :=
  isClosedEmbedding_vagueCoordinates.IsCompletelyMetrizableSpace

end NHBandPoisson.PlanarVagueMeasure
