module

public import NHBandPoisson.GinibreWeightedExponentialTails
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The Gaussian comparison form of a Hermitian contraction has
fixed moments and subexponential tails at the stated normalization. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem abs_hermitianEigenvalue_le_l2OpNorm
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (i : I) :
    |hA.eigenvalues i|≤‖A‖ := by
  let U := hA.eigenvectorUnitary
  let d (j : I) := (hA.eigenvalues j:ℂ)
  have h : ‖A‖=‖d‖ := by
    rw [hA.spectral_theorem]
    change ‖(U:Matrix I I ℂ)*diagonal d*(star U:ComplexUnitary I)‖=‖d‖
    rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,Matrix.l2_opNorm_diagonal]
  rw [h]
  simpa only [d,Complex.norm_real,Real.norm_eq_abs] using (norm_le_pi_norm d i)

theorem lintegral_ginibreCenteredHermitianQuadratic_contraction_moment_le [Nonempty I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (hContract : ‖A‖≤1) (m : ℕ) :
    let s := 2*Real.sqrt (Fintype.card I:ℝ)
    (∫⁻ x : I→ℂ,ENNReal.ofReal (|ginibreCenteredHermitianQuadratic A x/s|^m)
      ∂Measure.pi (fun _ : I ↦ circularGaussian (1/2)))≤
        (m.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2))) :=
  lintegral_ginibreCenteredHermitianQuadratic_moment_le A hA
    (fun i ↦ (abs_hermitianEigenvalue_le_l2OpNorm A hA i).trans hContract) m

set_option maxHeartbeats 4300000 in
theorem measure_abs_ginibreCenteredHermitianQuadratic_ge_le
    (A : Matrix I I ℂ) (hA : A.IsHermitian) (hContract : ‖A‖≤1) {t : ℝ} (ht : 0≤t) :
    let N := (Fintype.card I:ℝ)
    (Measure.pi (fun _ : I ↦ circularGaussian (1/2))) {x | N*t≤|ginibreCenteredHermitianQuadratic A x|}≤
      2*ENNReal.ofReal (Real.exp (-N*min (t^2) t/8)) := by
  intro N
  let μ := Measure.pi (fun _ : I ↦ circularGaussian (1/2))
  let ν := Measure.pi (fun _ : I ↦ ProbabilityTheory.gammaMeasure 1 1)
  let T := ginibreCenteredHermitianQuadratic A
  let F (x : I→ℝ) := ∑ i,hA.eigenvalues i*(x i-1)
  let B : Set ℝ := {y | N*t≤|y|}
  have hB : MeasurableSet B := measurableSet_le measurable_const continuous_abs.measurable
  have hT := measurable_ginibreCenteredHermitianQuadratic A
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i).sub_const _).const_mul _
  have he : μ.map T=ν.map F := map_ginibreCenteredHermitianQuadratic_eq_weightedGamma A hA
  change μ (T ⁻¹' B)≤_
  rw [← Measure.map_apply hT hB,he,Measure.map_apply hF hB]
  exact measure_abs_weighted_centeredGammaOne_ge_le hA.eigenvalues
    (fun i ↦ (abs_hermitianEigenvalue_le_l2OpNorm A hA i).trans hContract) ht

end NHBandPoisson
