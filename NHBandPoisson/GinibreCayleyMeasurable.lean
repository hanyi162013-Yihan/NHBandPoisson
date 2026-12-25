module

public import NHBandPoisson.GinibreCayleyDomainMeasure
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Measurability of the Cayley coordinates and their density. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F
local notation "V" => (F × F → ℝ)

theorem ginibreMeasurable_matrix_inv_of_continuous
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : X → M} (hA : Continuous A) : Measurable (fun x ↦ (A x)⁻¹) := by
  have h := hA.matrix_det.measurable.inv.smul hA.matrix_adjugate.measurable
  change Measurable (fun x ↦ ((A x).det)⁻¹ • (A x).adjugate) at h
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact h

theorem ginibreMeasurable_matrix_mul {X : Type*} [MeasurableSpace X] {A B : X → M}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun x ↦ A x*B x) := by
  change Measurable (fun x i j ↦ (A x*B x) i j)
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun a _ ↦
    ((measurable_pi_iff.mp (measurable_pi_iff.mp hA i)) a).mul
      ((measurable_pi_iff.mp (measurable_pi_iff.mp hB a)) j)

theorem continuous_ginibreCayleyDenominator_coords :
    Continuous (fun x : V ↦ ginibreCayleyDenominator (ginibreHermitianCoordinateMap k x)) := by
  exact continuous_const.sub ((continuous_const_smul Complex.I).comp (ginibreHermitianCoordinateMap k).continuous)

theorem continuous_ginibreCayleyNumerator_coords :
    Continuous (fun x : V ↦ ginibreCayleyNumerator (ginibreHermitianCoordinateMap k x)) := by
  exact continuous_const.add ((continuous_const_smul Complex.I).comp (ginibreHermitianCoordinateMap k).continuous)

theorem measurable_ginibreCayleyCoordinateUnitary :
    Measurable (@ginibreCayleyCoordinateUnitary k) := by
  apply Measurable.subtype_mk
  exact ginibreMeasurable_matrix_mul continuous_ginibreCayleyNumerator_coords.measurable
    (ginibreMeasurable_matrix_inv_of_continuous continuous_ginibreCayleyDenominator_coords)

theorem measurable_ginibreCayleyCoordinateTranslation (u : U) :
    Measurable (ginibreCayleyCoordinateTranslation u) := by
  have hP : Continuous (fun x : V ↦ ginibreCayleyTranslationP u (ginibreHermitianCoordinateMap k x)) :=
    (continuous_const.mul continuous_ginibreCayleyNumerator_coords).sub continuous_ginibreCayleyDenominator_coords
  have hQ := ginibreMeasurable_matrix_inv_of_continuous (continuous_ginibreCayleyTranslationQ_coords u)
  have hF := (measurable_const (a:=(-Complex.I))).smul (ginibreMeasurable_matrix_mul hP.measurable hQ)
  exact (ginibreHermitianCoordinateReadout k).continuous.measurable.comp hF

def ginibreCayleyCoordinateDensity (x : V) : ℝ≥0∞ :=
  ENNReal.ofReal (ginibreCayleyDensity (ginibreHermitianCoordinateMap k x))

theorem measurable_ginibreCayleyCoordinateDensity :
    Measurable (@ginibreCayleyCoordinateDensity k) :=
  ENNReal.measurable_ofReal.comp
    (((continuous_ginibreCayleyDenominator_coords (k:=k)).matrix_det.norm.pow (2*k)).measurable.inv)

def ginibreCayleyCoordinateMeasure (k₀ : ℕ) : Measure (Fin k₀ × Fin k₀ → ℝ) :=
  volume.withDensity (@ginibreCayleyCoordinateDensity k₀)

def ginibreCayleyUnitaryMeasure (k₀ : ℕ) : Measure (ComplexUnitary (Fin k₀)) :=
  Measure.map (@ginibreCayleyCoordinateUnitary k₀) (ginibreCayleyCoordinateMeasure k₀)

end NHBandPoisson
