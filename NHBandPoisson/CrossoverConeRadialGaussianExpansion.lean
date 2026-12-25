module

public import NHBandPoisson.CrossoverConeWeylRadialLaw

/-! Completing the square gives a finite signed Gaussian expansion of
the radial law with coefficients independent of time. -/

@[expose] public noncomputable section

open ProbabilityTheory

namespace NHBandPoisson

def crossoverConeWeylFrequency {k : ℕ} (i : Fin k) : ℝ :=
  (i.val : ℝ) - ginibreWeylFrequencyCenter k

def crossoverConeWeylGaussianCoefficient {k : ℕ} (x : Fin k → ℝ)
    (σ π : Equiv.Perm (Fin k)) : ℝ :=
  (((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) * ((↑(Equiv.Perm.sign π) : ℤ) : ℝ)) *
    Real.exp (∑ i, crossoverConeWeylFrequency (π i) * x (σ i)) /
      ((k.factorial : ℝ) * crossoverConeWeylDenominator x)

theorem crossoverGaussianPDF_exp_mul_eq_shift {T : ℝ} (hT : 0 < T)
    (m r y : ℝ) :
    gaussianPDFReal m T.toNNReal y * Real.exp (r * y) =
      Real.exp (r * m + T * r ^ 2 / 2) * gaussianPDFReal (m + T * r) T.toNNReal y := by
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ hT.le]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem crossoverConeWeylGaussianProduct_shift {k : ℕ} {T : ℝ} (hT : 0 < T)
    (m y : Fin k → ℝ) (π : Equiv.Perm (Fin k)) :
    (∏ i, gaussianPDFReal (m i) T.toNNReal (y i)) *
        Real.exp (∑ i, crossoverConeWeylFrequency (π i) * y i) =
      Real.exp ((∑ i, crossoverConeWeylFrequency (π i) * m i) +
        T * ginibreWeylZeroEnergy k / 2) *
      ∏ i, gaussianPDFReal (m i + T * crossoverConeWeylFrequency (π i)) T.toNNReal (y i) := by
  rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [crossoverGaussianPDF_exp_mul_eq_shift hT]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_add_distrib]
  congr 2
  rw [← Finset.sum_div, ← Finset.mul_sum]
  congr 2
  exact congrArg (T * ·) (Equiv.sum_comp π (fun i ↦ crossoverConeWeylFrequency i ^ 2))

set_option maxHeartbeats 8500000 in
theorem crossoverConeWeylRadialDensity_eq_gaussianExpansion {k : ℕ} {T : ℝ}
    (hT : 0 < T) (x y : Fin k → ℝ) :
    crossoverConeWeylRadialDensity T x y =
      ∑ σ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin k),
        crossoverConeWeylGaussianCoefficient x σ π *
          ∏ i, gaussianPDFReal (x (σ i) + T * crossoverConeWeylFrequency (π i)) T.toNNReal (y i) := by
  let c (σ : Equiv.Perm (Fin k)) : ℝ := (↑(Equiv.Perm.sign σ) : ℤ)
  have hAlt : crossoverConeGaussianAlternant T x y =
      ∑ σ, c σ * (∏ i, gaussianPDFReal (x (σ i)) T.toNNReal (y i)) := by
    unfold crossoverConeGaussianAlternant
    rw [← Matrix.det_transpose]
    simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.of_apply, c]
  have hWeyl : crossoverConeWeylDenominator y =
      ∑ π, c π * Real.exp (∑ i, crossoverConeWeylFrequency (π i) * y i) := by
    unfold crossoverConeWeylDenominator
    simp only [Matrix.det_apply', Matrix.of_apply, ← Real.exp_sum, crossoverConeWeylFrequency, c]
  unfold crossoverConeWeylRadialDensity
  rw [hAlt, hWeyl, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  let G := ∏ i, gaussianPDFReal (x (σ i)) T.toNNReal (y i)
  let V := ∑ i, crossoverConeWeylFrequency (π i) * y i
  let K := Real.exp (-T * ginibreWeylZeroEnergy k / 2)
  let D := (k.factorial : ℝ) * crossoverConeWeylDenominator x
  let S := ∑ i, crossoverConeWeylFrequency (π i) * x (σ i)
  let P := ∏ i, gaussianPDFReal (x (σ i) + T * crossoverConeWeylFrequency (π i)) T.toNNReal (y i)
  change K / D * (c σ * G * (c π * Real.exp V)) = _
  have hMul : G * Real.exp V = Real.exp (S + T * ginibreWeylZeroEnergy k / 2) * P :=
    crossoverConeWeylGaussianProduct_shift hT (fun i ↦ x (σ i)) y π
  have hCancel : K * Real.exp (S + T * ginibreWeylZeroEnergy k / 2) = Real.exp S := by
    unfold K
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (c σ * c π) / D * (K * (G * Real.exp V)) := by ring
    _ = (c σ * c π) / D * (K * Real.exp (S + T * ginibreWeylZeroEnergy k / 2)) * P := by
      rw [hMul]
      ring
    _ = _ := by
      rw [hCancel]
      change (c σ * c π) / D * Real.exp S * P = (c σ * c π * Real.exp S) / D * P
      ring

end NHBandPoisson
