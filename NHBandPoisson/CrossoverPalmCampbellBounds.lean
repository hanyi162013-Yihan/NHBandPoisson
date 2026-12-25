module

public import NHBandPoisson.CrossoverPalmMassAsymptotics
public import NHBandPoisson.PlanarVagueMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-! A compactly supported pin test compares Palm masses in centered
and translated disks in the stationary Campbell formula. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal CompactlySupported Topology

namespace NHBandPoisson

theorem measurable_crossover_shiftedDiskMass (μ : Measure ℂ) [SFinite μ] (R : ℝ) :
    Measurable (fun y : ℂ ↦ μ.real (closedBall (-y) R)) := by
  let A : Set (ℂ × ℂ) := {p | dist p.2 (-p.1)≤R}
  have hA : MeasurableSet A :=
    measurableSet_le ((continuous_snd.dist continuous_fst.neg).measurable) measurable_const
  have hF : Measurable (A.indicator (fun _ ↦ (1:ℝ≥0∞))) := measurable_const.indicator hA
  have hEq (y : ℂ) : μ.real (closedBall (-y) R)=
      (∫⁻ z,(A.indicator (fun _ ↦ (1:ℝ≥0∞))) (y,z) ∂μ).toReal := by
    have hEq₁ : (fun z ↦ (A.indicator (fun _ ↦ (1:ℝ≥0∞))) (y,z))=
        (closedBall (-y) R).indicator (fun _ ↦ (1:ℝ≥0∞)) := by
      funext z
      by_cases hz : z∈closedBall (-y) R <;> simp [A,mem_closedBall] at hz ⊢ <;> simp [hz]
    rw [hEq₁,lintegral_indicator measurableSet_closedBall,lintegral_const,Measure.restrict_apply_univ,
      one_mul,Measure.real]
  simp_rw [hEq]
  exact (hF.lintegral_prod_right' (ν:=μ)).ennreal_toReal

theorem integrable_crossover_pinTest_shiftedDiskMass (μ : Measure ℂ) [IsLocallyFiniteMeasure μ]
    (f : C_c(ℂ,ℝ)) {r : ℝ} (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0) (R : ℝ) :
    Integrable (fun y ↦ f y*μ.real (closedBall (-y) R)) (volume : Measure ℂ) := by
  let M := μ.real (closedBall (0:ℂ) (R+r))
  have hF : Integrable f (volume : Measure ℂ) := f.integrable
  have hMeas := f.continuous.measurable.mul (measurable_crossover_shiftedDiskMass μ R)
  refine (hF.norm.const_mul M).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  by_cases hy : ‖y‖≤r
  · have hSub : closedBall (-y) R⊆closedBall (0:ℂ) (R+r) :=
      closedBall_subset_closedBall' (by rw [dist_zero_right,norm_neg]; linarith)
    have hM := measureReal_mono (μ:=μ) hSub (isCompact_closedBall _ _).measure_lt_top.ne
    rw [norm_mul,Real.norm_of_nonneg measureReal_nonneg,mul_comm M]
    exact mul_le_mul_of_nonneg_left hM (norm_nonneg _)
  · simp [hSupport y (lt_of_not_ge hy)]

theorem crossover_pinTest_shiftedDiskMass_bounds
    (μ : Measure ℂ) [IsLocallyFiniteMeasure μ] (f : C_c(ℂ,ℝ)) (hf : ∀ y,0≤f y)
    (hOne : (∫ y : ℂ,f y)=1) {r R : ℝ}
    (hSupport : ∀ z : ℂ,r<‖z‖ → f z=0) :
    (∫ y,f y*μ.real (closedBall (-y) (R-(r+1))))≤μ.real (ball (0:ℂ) R) ∧
      μ.real (ball (0:ℂ) R)≤∫ y,f y*μ.real (closedBall (-y) (R+(r+1))) := by
  let C := μ.real (ball (0:ℂ) R)
  have hB : μ (ball (0:ℂ) R)≠⊤ := (measure_mono ball_subset_closedBall |>.trans_lt
    (isCompact_closedBall _ _).measure_lt_top).ne
  have hF : Integrable f (volume : Measure ℂ) := f.integrable
  have hConst : (∫ y : ℂ,f y*C)=C := by rw [integral_mul_const,hOne,one_mul]
  have hLower (y : ℂ) : f y*μ.real (closedBall (-y) (R-(r+1)))≤f y*C := by
    by_cases hy : ‖y‖≤r
    · have hSub : closedBall (-y) (R-(r+1))⊆ball (0:ℂ) R := by
        intro z hz
        rw [mem_closedBall] at hz
        rw [mem_ball]
        have hD := dist_triangle z (-y) (0:ℂ)
        rw [dist_zero_right (-y),norm_neg] at hD
        linarith
      exact mul_le_mul_of_nonneg_left (measureReal_mono hSub hB) (hf y)
    · simp [hSupport y (lt_of_not_ge hy)]
  have hUpper (y : ℂ) : f y*C≤f y*μ.real (closedBall (-y) (R+(r+1))) := by
    by_cases hy : ‖y‖≤r
    · have hSub : ball (0:ℂ) R⊆closedBall (-y) (R+(r+1)) := by
        intro z hz
        rw [mem_ball] at hz
        rw [mem_closedBall]
        have hD := dist_triangle z 0 (-y)
        rw [dist_zero_left,norm_neg] at hD
        linarith
      exact mul_le_mul_of_nonneg_left
        (measureReal_mono hSub (isCompact_closedBall _ _).measure_lt_top.ne) (hf y)
    · simp [hSupport y (lt_of_not_ge hy)]
  exact ⟨(integral_mono (integrable_crossover_pinTest_shiftedDiskMass μ f hSupport _)
    (hF.mul_const C) hLower).trans_eq hConst,
    hConst.symm.trans_le (integral_mono (hF.mul_const C)
      (integrable_crossover_pinTest_shiftedDiskMass μ f hSupport _) hUpper)⟩

end NHBandPoisson
