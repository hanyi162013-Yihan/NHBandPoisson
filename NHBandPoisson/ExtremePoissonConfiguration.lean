module

public import NHBandPoisson.RadialAreaPoissonProcess
public import NHBandPoisson.LocallyFiniteVagueSecondCountable
public import NHBandPoisson.WeakObservationLawStability

/-! The negative logarithm of positive planar radial area takes the unit
planar Poisson process to the real extreme-value Poisson process. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

abbrev ExtremeCoordinateProcess := LocallyFiniteBorelObservation ℝ

def logRadialExtremeCoordinate (z : ℂ) : ℝ := -Real.log (radialArea z)

theorem measurable_logRadialExtremeCoordinate : Measurable logRadialExtremeCoordinate :=
  (Real.measurable_log.comp continuous_radialArea.measurable).neg

theorem radialArea_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < radialArea z := by
  unfold radialArea
  exact mul_pos Real.pi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))

theorem radialArea_le_exp_neg_of_le_extremeCoordinate {a : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h : a ≤ logRadialExtremeCoordinate z) : radialArea z ≤ Real.exp (-a) := by
  apply (Real.log_le_iff_le_exp (radialArea_pos_of_ne_zero hz)).mp
  exact le_neg_of_le_neg h

def extremeCoordinateConfiguration (p : PlanarVagueMeasure) : ExtremeCoordinateProcess := by
  let S : Set ℂ := ({0} : Set ℂ)ᶜ
  let μ := (p.measure.restrict S).map logRadialExtremeCoordinate
  refine ⟨μ, ⟨fun x ↦ ?_⟩⟩
  use Ioo (x - 1) (x + 1)
  refine ⟨Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  change ((p.measure.restrict S).map logRadialExtremeCoordinate) (Ioo (x - 1) (x + 1)) < ⊤
  rw [Measure.map_apply measurable_logRadialExtremeCoordinate measurableSet_Ioo,
    Measure.restrict_apply (measurable_logRadialExtremeCoordinate measurableSet_Ioo)]
  have hSub : (logRadialExtremeCoordinate ⁻¹' Ioo (x - 1) (x + 1)) ∩ S ⊆
      radialArea ⁻¹' Iic (Real.exp (-(x - 1))) := by
    intro z hz
    exact radialArea_le_exp_neg_of_le_extremeCoordinate (by simpa [S] using hz.2) hz.1.1.le
  apply (measure_mono hSub).trans_lt
  rw [radialArea_preimage_Iic (Real.exp_pos _).le]
  exact (isCompact_closedBall (x := (0 : ℂ)) (r := Real.sqrt (Real.exp (-(x - 1)) / Real.pi))).measure_lt_top

theorem extremeCoordinateConfiguration_measure (p : PlanarVagueMeasure) :
    (extremeCoordinateConfiguration p).measure =
      (p.measure.restrict (({0} : Set ℂ)ᶜ)).map logRadialExtremeCoordinate := rfl

theorem exists_bounds_on_realCompactTest (f : C_c(ℝ, ℝ)) :
    ∃ a b : ℝ, ∀ x, f x ≠ 0 → a ≤ x ∧ x ≤ b := by
  obtain ⟨R, _, hR⟩ := f.hasCompactSupport.isBounded.subset_ball_lt 0 (0 : ℝ)
  refine ⟨-R, R, fun x hx ↦ ?_⟩
  have h := hR (subset_tsupport _ hx)
  rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at h
  exact ⟨h.1.le, h.2.le⟩

def extremeCoordinateTestFunction (f : C_c(ℝ, ℝ)) (z : ℂ) : ℝ :=
  if z = 0 then 0 else f (logRadialExtremeCoordinate z)

theorem continuous_extremeCoordinateTestFunction (f : C_c(ℝ, ℝ)) : Continuous (extremeCoordinateTestFunction f) := by
  let g := extremeCoordinateTestFunction f
  obtain ⟨a, b, hBounds⟩ := exists_bounds_on_realCompactTest f
  change Continuous g
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    have hNear : ∀ᶠ w in 𝓝 (0 : ℂ), radialArea w < Real.exp (-b) := by
      have hT := continuous_radialArea.continuousAt (x := (0 : ℂ))
      exact hT.eventually (gt_mem_nhds (by simpa [radialArea] using Real.exp_pos (-b)))
    have hEq : g =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hNear] with w hw
      by_cases hw₀ : w = 0
      · simp [g, extremeCoordinateTestFunction, hw₀]
      · change (if w = 0 then 0 else f (logRadialExtremeCoordinate w)) = 0
        rw [ite_eq_right hw₀]
        by_contra hF
        have h := (Real.log_lt_iff_lt_exp (radialArea_pos_of_ne_zero hw₀)).mpr hw
        exact (hBounds _ hF).2.not_gt (lt_neg_of_lt_neg h)
    have h0 : g 0 = 0 := by simp [g, extremeCoordinateTestFunction]
    change Tendsto g (𝓝 (0 : ℂ)) (𝓝 (g 0))
    rw [h0]
    exact tendsto_const_nhds.congr' hEq.symm
  · have hNear : ∀ᶠ w in 𝓝 z, w ≠ 0 := isOpen_ne.mem_nhds hz
    have hEq : (fun w ↦ f (logRadialExtremeCoordinate w)) =ᶠ[𝓝 z] g :=
      hNear.mono fun _ hw ↦ (ite_eq_right hw).symm
    have hCoord : ContinuousAt logRadialExtremeCoordinate z :=
      ((Real.continuousAt_log (radialArea_pos_of_ne_zero hz).ne').comp continuous_radialArea.continuousAt).neg
    have hF := (f.continuous.continuousAt.comp hCoord).congr' hEq
    change Tendsto g (𝓝 z) (𝓝 (g z))
    rw [show g z = f (logRadialExtremeCoordinate z) from ite_eq_right hz]
    exact hF

theorem hasCompactSupport_extremeCoordinateTestFunction (f : C_c(ℝ, ℝ)) :
    HasCompactSupport (extremeCoordinateTestFunction f) := by
  let g := extremeCoordinateTestFunction f
  obtain ⟨a, b, hBounds⟩ := exists_bounds_on_realCompactTest f
  have hSupp : support g ⊆ radialArea ⁻¹' Iic (Real.exp (-a)) := by
    intro z hz
    have hz₀ : z ≠ 0 := fun h ↦ hz (by simp [g, extremeCoordinateTestFunction, h])
    exact radialArea_le_exp_neg_of_le_extremeCoordinate hz₀
      (hBounds _ (by simpa [g, extremeCoordinateTestFunction, hz₀] using hz)).1
  have hK : IsCompact (radialArea ⁻¹' Iic (Real.exp (-a))) := by
    rw [radialArea_preimage_Iic (Real.exp_pos _).le]
    exact isCompact_closedBall (x := (0 : ℂ)) (r := Real.sqrt (Real.exp (-a) / Real.pi))
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hSupp hK.isClosed)

def pullbackExtremeCoordinateTest (f : C_c(ℝ, ℝ)) : C_c(ℂ, ℝ) :=
  ⟨⟨extremeCoordinateTestFunction f, continuous_extremeCoordinateTestFunction f⟩,
    hasCompactSupport_extremeCoordinateTestFunction f⟩

theorem pullbackExtremeCoordinateTest_apply (f : C_c(ℝ, ℝ)) (z : ℂ) :
    pullbackExtremeCoordinateTest f z = if z = 0 then 0 else f (logRadialExtremeCoordinate z) := rfl

theorem testIntegral_extremeCoordinateConfiguration (p : PlanarVagueMeasure) (f : C_c(ℝ, ℝ)) :
    testIntegral f (extremeCoordinateConfiguration p) =
      PlanarVagueMeasure.testIntegral (pullbackExtremeCoordinateTest f) p := by
  change (∫ x, f x ∂(extremeCoordinateConfiguration p).measure) =
    ∫ z, pullbackExtremeCoordinateTest f z ∂p.measure
  have hf : Measurable (f : ℝ → ℝ) := f.continuous.measurable
  rw [extremeCoordinateConfiguration_measure,
    integral_map measurable_logRadialExtremeCoordinate.aemeasurable hf.aestronglyMeasurable,
    ← integral_indicator (measurableSet_singleton (0 : ℂ)).compl]
  apply integral_congr_ae
  exact ae_of_all _ fun z ↦ by by_cases hz : z = 0 <;> simp [pullbackExtremeCoordinateTest_apply, hz]

theorem continuous_extremeCoordinateConfiguration : Continuous extremeCoordinateConfiguration := by
  apply continuous_iff_testIntegral.mpr
  intro f
  change Continuous (fun p ↦ testIntegral f (extremeCoordinateConfiguration p))
  simp_rw [testIntegral_extremeCoordinateConfiguration]
  exact PlanarVagueMeasure.continuous_testIntegral _

def extremeCoordinatePoissonLaw : ProbabilityMeasure ExtremeCoordinateProcess :=
  unitPlanarPoissonLaw.map extremeCoordinateConfiguration

theorem extremeCoordinatePoissonLaw_innerRegular :
    (extremeCoordinatePoissonLaw : Measure ExtremeCoordinateProcess).InnerRegularWRT IsCompact IsOpen :=
  innerRegular_probabilityMeasure_map_continuous unitPlanarPoissonLaw continuous_extremeCoordinateConfiguration
    unitPlanarPoissonLaw_innerRegular

end NHBandPoisson
