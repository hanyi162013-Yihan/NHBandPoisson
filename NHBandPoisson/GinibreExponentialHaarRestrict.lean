module

public import NHBandPoisson.GinibreExponentialHaarMeasure
public import NHBandPoisson.GinibreFiniteProductDensity

/-! Exponential charts identify local Haar measures with density-weighted Lebesgue measures. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set Filter
open scoped ENNReal Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "V" => (F × F → ℝ)

theorem continuous_ginibreHermitianCoordinateExp : Continuous (@ginibreHermitianCoordinateExp k) := by
  have h : Continuous (fun x : V ↦ ginibreMatrixExponential (ginibreCoordinateImaginaryMatrix k x)) := by
    open scoped Matrix.Norms.Operator in
      exact (NormedSpace.exp_continuous : Continuous (ginibreMatrixExponential (k:=k))).comp
        (ginibreCoordinateImaginaryMatrix k).continuous
  exact h.subtype_mk _

theorem measurable_ginibreHermitianCoordinateExp : Measurable (@ginibreHermitianCoordinateExp k) :=
  continuous_ginibreHermitianCoordinateExp.measurable

def ginibreNormalizedExponentialDensity (x : V) : ℝ≥0∞ :=
  (ginibreCayleyUnitaryMeasure k univ)⁻¹*ENNReal.ofReal (ginibreExponentialChartDensity x)

def ginibreLocalExponentialDensity (r : ℝ) (x : V) : ℝ≥0∞ :=
  (Metric.ball (0:V) r).indicator ginibreNormalizedExponentialDensity x

theorem exists_ginibreLocalExponentialDensity (k₀ : ℕ) :
    ∃ r : ℝ, 0<r ∧ InjOn (@ginibreHermitianCoordinateExp k₀) (Metric.ball 0 r) ∧
      Measurable (@ginibreLocalExponentialDensity k₀ r) ∧
      MeasurableSet (ginibreHermitianCoordinateExp '' Metric.ball (0 : Fin k₀ × Fin k₀ → ℝ) r) ∧
      IsFiniteMeasure ((volume : Measure (Fin k₀ × Fin k₀ → ℝ)).withDensity
        (ginibreLocalExponentialDensity r)) ∧
      Measure.map ginibreHermitianCoordinateExp (volume.withDensity (ginibreLocalExponentialDensity r)) =
        (complexUnitaryHaar (Fin k₀)).restrict (ginibreHermitianCoordinateExp '' Metric.ball 0 r) := by
  let E := @ginibreHermitianCoordinateExp k₀
  let P := @ginibreExponentialChartDensity k₀
  let a := (ginibreCayleyUnitaryMeasure k₀ univ)⁻¹
  have ha : a≠⊤ := ENNReal.inv_ne_top.mpr (ginibreCayleyUnitaryMeasure_univ_ne_zero k₀)
  obtain ⟨r,hr,hInj,hArea⟩ := exists_ginibreExponentialChart_haar k₀
  have hDiff : ∀ᶠ x in 𝓝 (0 : Fin k₀ × Fin k₀ → ℝ), ContinuousAt P x :=
    (contDiffAt_ginibreExponentialChartDensity (k:=k₀)).eventually (by norm_num) |>.mono
      (fun _ h ↦ h.continuousAt)
  obtain ⟨s,hs,hCont⟩ := Metric.eventually_nhds_iff_ball.mp hDiff
  let R := min r s
  let B := Metric.ball (0 : Fin k₀ × Fin k₀ → ℝ) R
  let ρ := @ginibreLocalExponentialDensity k₀ R
  let μ₀ := (volume : Measure (Fin k₀ × Fin k₀ → ℝ)).withDensity ρ
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hSub : B ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
  have hIm : MeasurableSet (E '' B) := (hArea B hB hSub).1
  have hNorm : ContinuousOn (@ginibreNormalizedExponentialDensity k₀) B := by
    intro x hx
    have hP : ContinuousAt P x := hCont x (Metric.ball_subset_ball (min_le_right _ _) hx)
    exact ((ENNReal.continuous_const_mul ha).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp hP)).continuousWithinAt
  have hρ : Measurable ρ := by
    classical
    exact hNorm.measurable_piecewise continuous_zero.continuousOn hB
  have hDensity (t : Set (Fin k₀ × Fin k₀ → ℝ)) (ht : MeasurableSet t) :
      μ₀ t=a*∫⁻ x in t ∩ B, ENNReal.ofReal (P x) := by
    change (volume.withDensity (B.indicator (fun x ↦ a*ENNReal.ofReal (P x)))) t=_
    rw [withDensity_indicator hB,withDensity_apply _ ht,Measure.restrict_restrict ht,
      lintegral_const_mul' _ _ ha]
  have hFin : IsFiniteMeasure μ₀ := by
    constructor
    rw [hDensity univ MeasurableSet.univ,univ_inter,← (hArea B hB hSub).2]
    exact measure_ne_top _ _ |>.lt_top
  refine ⟨R,lt_min hr hs,hInj.mono hSub,hρ,hIm,hFin,?_⟩
  change Measure.map E μ₀=(complexUnitaryHaar (Fin k₀)).restrict (E '' B)
  apply Measure.ext
  intro t ht
  rw [Measure.map_apply measurable_ginibreHermitianCoordinateExp ht,Measure.restrict_apply ht,
    hDensity _ (measurable_ginibreHermitianCoordinateExp ht)]
  have h := (hArea (E ⁻¹' t ∩ B) ((measurable_ginibreHermitianCoordinateExp ht).inter hB)
    (inter_subset_right.trans hSub)).2
  rw [← h]
  congr 1
  exact Set.image_preimage_inter E B t

end NHBandPoisson
