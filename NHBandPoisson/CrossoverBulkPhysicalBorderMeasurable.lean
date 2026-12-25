module

public import NHBandPoisson.CrossoverBulkPhysicalSampledComparison
public import NHBandPoisson.CrossoverCenterPhysicalBorderMeasurable
public import NHBandPoisson.GinibreGramRadialIntegrability

/-! Measurability of the calibrated bulk border with its exact radial
shift allows a bounded test of it under the tilted reference law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "J" => Fin (l+1)
local notation "U" => ComplexUnitary F
local notation "X" => GinibreHermitianComponent (k+1)→RingIncrements (l+1)

theorem measurable_crossoverBulkPhysicalBorderDeterminant_joint
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω→X} {y : Ω→J→U} {R : Ω→J→M}
    (hx : Measurable x) (hy : Measurable y) (hR : Measurable R) (W : ℝ)
    (a : ℂ) (ha : ‖a‖^2<1) (z : F→ℂ) {D B : Ω→M} (hD : Measurable D) (hB : Measurable B) :
    Measurable (fun ω ↦ crossoverBulkPhysicalBorderDeterminant a z (x ω) (y ω) (R ω) W (D ω) (B ω)) := by
  let R' (ω : Ω) (i : J) := R ω i-ginibreRingRadialShift z (y ω) i
  have hR' : Measurable R' := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp hR).sub ((measurable_ginibreRingRadialShift z i).comp hy)
  let r : ℝ := 1-‖a‖^2
  let s : ℂ := Real.sqrt ((3/2)*r)
  have hs : s≠0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ha))).ne'
  exact measurable_crossoverPhysicalCalibratedBorderDeterminant_joint hx hy hR' W a (r:ℂ) s hs hD hB

end NHBandPoisson
