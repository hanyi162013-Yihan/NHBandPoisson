module

public import NHBandPoisson.PoissonNearestPartitionReadout
public import NHBandPoisson.PoissonExclusionWindowTransfer

/-! For a fixed partition of the centers, the law of the distinct
group positions has density given by the competitor disk union. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

variable {I J : Type*} [Fintype I]

def nearestPartitionDensity (a : J → ℂ) (q : J → I) : (I → ℂ) → ℝ :=
  (nearestPartitionEligible a q).indicator (fun z ↦
    Real.exp (-volume.real (⋃ j, ball (a j) (dist (z (q j)) (a j)))))

theorem measurable_nearestPartitionDensity [Countable J] (a : J → ℂ) (q : J → I) :
    Measurable (nearestPartitionDensity a q) := by
  have hM : Measurable (fun z : I → ℂ ↦ volume (Prod.mk z ⁻¹' nearestPartitionForbidden a q)) :=
    measurable_measure_prodMk_left (isOpen_nearestPartitionForbidden a q).measurableSet
  simp only [nearestPartitionDensity, ← nearestPartitionForbidden_section]
  exact (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hM).neg)).indicator
    (measurableSet_nearestPartitionEligible a q)

theorem nearestPartitionDensity_nonneg (a : J → ℂ) (q : J → I) (z : I → ℂ) :
    0 ≤ nearestPartitionDensity a q z := by
  by_cases hz : z ∈ nearestPartitionEligible a q
  · rw [nearestPartitionDensity, indicator_of_mem hz]
    exact Real.exp_nonneg _
  · rw [nearestPartitionDensity, indicator_of_notMem hz]

theorem nearestPartitionDensity_le_one (a : J → ℂ) (q : J → I) (z : I → ℂ) :
    nearestPartitionDensity a q z ≤ 1 := by
  by_cases hz : z ∈ nearestPartitionEligible a q
  · rw [nearestPartitionDensity, indicator_of_mem hz, ← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr measureReal_nonneg
  · rw [nearestPartitionDensity, indicator_of_notMem hz]
    exact zero_le_one

theorem nearestPartitionForbidden_subset_ball {a : J → ℂ} {q : J → I} {z : I → ℂ} {K R : ℝ}
    (hK : ∀ j, ‖a j‖ ≤ K) (hR : ∀ i, z i ∈ ball 0 R) :
    Prod.mk z ⁻¹' nearestPartitionForbidden a q ⊆ ball 0 (R + 2*K + 1) := by
  rw [nearestPartitionForbidden_section]
  intro w hw
  obtain ⟨j, hj⟩ := mem_iUnion.mp hw
  have h1 := dist_triangle w (a j) (0 : ℂ)
  have h2 := dist_triangle (z (q j)) (0 : ℂ) (a j)
  rw [dist_zero_right, dist_zero_right] at h1
  rw [dist_zero_right, dist_zero_left] at h2
  have hz : ‖z (q j)‖ < R := mem_ball_zero_iff.mp (hR (q j))
  exact mem_ball_zero_iff.mpr (by linarith only [h1, h2, hz, hK j, mem_ball.mp hj])

set_option maxHeartbeats 15500000 in
theorem real_nearestPartition_mem_eq_integral_of_boundedCenters [Countable J]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q)
    (hCenters : Bornology.IsBounded (range a)) {B : Set (I → ℂ)} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    law.real (nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B) =
      ∫ z in B, nearestPartitionDensity a q z := by
  obtain ⟨K, hK₀, hK⟩ := hCenters.subset_ball_lt 0 (0 : ℂ)
  have hNorm (j : J) : ‖a j‖ ≤ K := (mem_ball_zero_iff.mp (hK (mem_range_self j))).le
  obtain ⟨R, hR, hBR⟩ := hBb.subset_ball_lt 0 (0 : I → ℂ)
  let D := ball (0 : ℂ) (R + 2*K + 1)
  have hDR : R ≤ R + 2*K + 1 := by linarith only [hK₀]
  have hParts z (hz : z ∈ B) i : z i ∈ ball (0 : ℂ) R :=
    mem_ball.mpr ((dist_le_pi_dist z (0 : I → ℂ) i).trans_lt (mem_ball.mp (hBR hz)))
  have hBD : B ⊆ univ.pi (fun _ ↦ D) := fun z hz ↦
    mem_pi.mpr fun i _ ↦ ball_subset_ball hDR (hParts z hz i)
  have hGuard z (hz : z ∈ B) : Prod.mk z ⁻¹' nearestPartitionForbidden a q ⊆ D :=
    nearestPartitionForbidden_subset_ball hNorm (hParts z hz)
  have hD : MeasurableSet D := measurableSet_ball
  have hDb : Bornology.IsBounded D := isBounded_ball
  let σ := (volume : Measure ℂ).restrict D
  letI : IsFiniteMeasure σ := ⟨by
    change volume.restrict D univ < ∞
    rw [Measure.restrict_apply_univ]
    exact FinitePlanarPoisson.boundedWindow_volume_lt_top hDb⟩
  have hPos : σ univ ≠ 0 := by
    change volume.restrict D univ ≠ 0
    rw [Measure.restrict_apply_univ]
    exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self (hR.trans_le hDR)⟩).ne'
  let E := nearestPartitionEligible a q
  let G := nearestPartitionForbidden a q
  let Q := nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B
  have hE : MeasurableSet E := measurableSet_nearestPartitionEligible a q
  have hG : MeasurableSet G := (isOpen_nearestPartitionForbidden a q).measurableSet
  have hQ : MeasurableSet Q := (measurableSet_nearestPartitionEvent a q r).inter ((measurable_nearestPartitionPositions a r) hB)
  let f := FinitePlanarPoisson.competitorFreeTupleCount (B ∩ E) G
  have hf : Measurable f := FinitePlanarPoisson.measurable_competitorFreeTupleCount (hB.inter hE) hG
  have hTransfer : (∫ p, f p ∂FinitePlanarPoisson.stateLaw σ) = law.real Q := by
    apply integral_windowReadout_eq_measureReal_of_ae_indicator hD hDb hQ hf
    have hGood : ∀ᵐ p ∂law, ∀ j, Injective (fun k ↦ dist (radialSpectralPoint p k) (a j)) ∧
        Tendsto (fun k ↦ dist (radialSpectralPoint p k) (a j)) atTop atTop :=
      ae_all_iff.mpr fun j ↦ (ae_distinct_radialSpectralPoint_distances (a j)).and
        (ae_tendsto_radialSpectralPoint_dist_atTop (a j))
    filter_upwards [ae_atoms_eq_sum_radialSpectralPoint, ae_distinct_radialSpectralPoint_distances 0, hGood]
      with p hAtoms hZero hp x hConf
    have hI : Injective (radialSpectralPoint p) := fun i j h ↦ hZero (congrArg (fun w : ℂ ↦ dist w 0) h)
    exact competitorFreeTupleCount_eq_indicator_nearestPartition a q r hqr p x B D hBD hGuard
      hI hAtoms hConf (fun j ↦ (hp j).1) (fun j ↦ (hp j).2)
  change law.real Q = _
  rw [← hTransfer]
  have h := FinitePlanarPoisson.integral_competitorFreeTupleCount σ hPos (hB.inter hE) hG
  change (∫ p, f p ∂FinitePlanarPoisson.stateLaw σ) = _ at h
  rw [h, nearestPartitionDensity, setIntegral_indicator hE]
  change (∫ z in B ∩ E, Real.exp (-σ.real (Prod.mk z ⁻¹' G)) ∂
    Measure.pi (fun _ : I ↦ (volume : Measure ℂ).restrict D)) = _
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict (hB.inter hE),
    inter_eq_left.mpr (inter_subset_left.trans hBD), ← volume_pi]
  apply setIntegral_congr_fun (hB.inter hE)
  intro z hz
  have hM : MeasurableSet (Prod.mk z ⁻¹' G) := hG.preimage measurable_prodMk_left
  change Real.exp (-((volume.restrict D) (Prod.mk z ⁻¹' G)).toReal) =
    Real.exp (-(volume (⋃ j, ball (a j) (dist (z (q j)) (a j)))).toReal)
  rw [Measure.restrict_apply hM, inter_eq_left.mpr (hGuard z hz.1), nearestPartitionForbidden_section]

theorem real_nearestPartition_mem_eq_integral [Finite J] (a : J → ℂ) (q : J → I) (r : I → J)
    (hqr : RightInverse r q) {B : Set (I → ℂ)} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    law.real (nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B) =
      ∫ z in B, nearestPartitionDensity a q z :=
  real_nearestPartition_mem_eq_integral_of_boundedCenters a q r hqr (finite_range a).isBounded hB hBb

end NHBandPoisson.PlanarPoissonSample
