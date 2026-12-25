module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Prod

/-! Normalize measurable families of nonnegative densities. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]

noncomputable def densityPartition (μ : Measure X) (D : Z × X → ℝ≥0∞) (z : Z) : ℝ≥0∞ :=
  ∫⁻ x, D (z, x) ∂μ

noncomputable def normalizedDensityMeasure (μ : Measure X) (D : Z × X → ℝ≥0∞)
    (a : X) (z : Z) : Measure X := by
  classical
  exact if densityPartition μ D z = 0 then Measure.dirac a
    else (densityPartition μ D z)⁻¹ • μ.withDensity (fun x ↦ D (z,x))

omit [MeasurableSpace Z] in
theorem isProbabilityMeasure_normalizedDensityMeasure {μ : Measure X} {D : Z × X → ℝ≥0∞}
    (a : X) {z : Z} (hz : densityPartition μ D z ≠ ∞) :
    IsProbabilityMeasure (normalizedDensityMeasure μ D a z) := by
  classical
  unfold normalizedDensityMeasure
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel h hz

theorem measurable_normalizedDensityMeasure {μ : Measure X} [SFinite μ]
    {D : Z × X → ℝ≥0∞} (hD : Measurable D) (a : X) :
    Measurable (normalizedDensityMeasure μ D a) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hZ : Measurable (densityPartition μ D) := hD.lintegral_prod_right'
  have hset : MeasurableSet {z | densityPartition μ D z = 0} := measurableSet_eq_fun hZ measurable_const
  unfold normalizedDensityMeasure
  simp_rw [apply_ite (fun ν : Measure X ↦ ν S), Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ hS]
  have hI : Measurable (fun z ↦ ∫⁻ x in S, D (z, x) ∂μ) := hD.lintegral_prod_right'
  exact Measurable.ite hset measurable_const (hZ.inv.mul hI)

theorem lintegral_normalizedDensityMeasure {μ : Measure X} {D : Z × X → ℝ≥0∞}
    (a : X) {z : Z} (hD : Measurable D) (hz : densityPartition μ D z ≠ 0)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂normalizedDensityMeasure μ D a z) =
      (densityPartition μ D z)⁻¹ * ∫⁻ x, D (z,x) * F x ∂μ := by
  classical
  have hDz : Measurable (fun x ↦ D (z,x)) := hD.comp (measurable_const.prodMk measurable_id)
  rw [normalizedDensityMeasure, ite_eq_right hz, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ hDz hF]
  rfl

theorem lintegral_density_eq_partition_mul {μ : Measure X} {D : Z × X → ℝ≥0∞}
    (a : X) {z : Z} (hD : Measurable D) (hz : densityPartition μ D z ≠ ∞)
    {F : X → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, D (z,x) * F x ∂μ) =
      densityPartition μ D z * ∫⁻ x, F x ∂normalizedDensityMeasure μ D a z := by
  classical
  by_cases h : densityPartition μ D z = 0
  · let G (x : X) := D (z,x)
    have hG : Measurable G := hD.comp (measurable_const.prodMk measurable_id)
    have hE := (lintegral_eq_zero_iff hG).mp h
    rw [h, zero_mul]
    apply (lintegral_eq_zero_iff (hG.mul hF)).mpr
    filter_upwards [hE] with x hx
    change G x * F x = 0
    simp only [hx, Pi.zero_apply, zero_mul]
  · rw [lintegral_normalizedDensityMeasure a hD h hF, ← mul_assoc,
      ENNReal.mul_inv_cancel h hz, one_mul]

end NHBandPoisson
