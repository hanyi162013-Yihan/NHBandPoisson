module

public import NHBandPoisson.CrossoverArcOrdinarySourceMultiplier
public import NHBandPoisson.CrossoverSpatialPinEnergy
public import NHBandPoisson.GinibreHermitianFrobeniusPairing
public import NHBandPoisson.GinibreRingRadialReplacement

/-! At the spectral origin, the exact ordinary-coordinate determinant
and pin exponent have the combined log used in the spatial comparison. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ
local notation "I" => J × F

theorem ginibreRingOrdinaryRedistributedFactor_spatial_eq_reference_mul
    (z : F → ℂ) (D : M) (a : J → ℂ) (ε : ℝ) (hz : Matrix.diagonal z = D)
    (R : J → M) (Y : J → ComplexUnitary F) (i : J)
    (hR : IsUnit (R i).det) (hY : IsUnit (ginibreRingAngularLower Y i).det) :
    let z₀ (j : F) := (ε : ℂ) * (z j - a i)
    let D₀ := D - a i • (1 : M)
    let Q := (R i)⁻¹ * D₀ * (ginibreRingAngularLower Y i)⁻¹ * D₀ᴴ * (Y i).valᴴ
    ginibreRingOrdinaryRedistributedFactor z₀ R Y i =
      (ginibreRingRadialAngularFactor Y i).det * (R i).det *
        ((1 : M) + ((ε ^ 2 : ℝ) : ℂ) • Q).det := by
  intro z₀ D₀ Q
  have hDiag : Matrix.diagonal z₀ = (ε : ℂ) • D₀ := by
    unfold z₀ D₀
    rw [← hz]
    ext p q
    by_cases h : p = q
    · subst q
      simp [Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, Matrix.smul_apply, smul_eq_mul]
  have hShift : ginibreRingRadialShift z₀ Y i =
      ((ε ^ 2 : ℝ) : ℂ) • (D₀ * (ginibreRingAngularLower Y i)⁻¹ * D₀ᴴ * (Y i).valᴴ) := by
    unfold ginibreRingRadialShift
    rw [hDiag, Matrix.conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      pow_two, Complex.ofReal_mul]
  have hFactor : R i + ginibreRingRadialShift z₀ Y i = R i * ((1 : M) + ((ε ^ 2 : ℝ) : ℂ) • Q) := by
    rw [hShift, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    unfold Q
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv _ hR, Matrix.one_mul]
  rw [ginibreRingOrdinaryRedistributedFactor_eq_radialShift z₀ R Y i hY, hFactor, Matrix.det_mul, mul_assoc]

theorem ginibreSpatialMeanCost_ring_scaled_eq_trace_sum
    (V : Matrix I F ℂ) (B : M) (a : J → ℂ) (ε : ℝ) :
    let F₀ (i : J) := Vᴴ * ginibreRingAmplitudeBlock i * V
    let C (i : J) := flagConstraintCovariance (ginibreRingAmplitudeActive i) V
    let B₀ (i : J) := B - a i • (1 : M)
    let T (i : J) := ((B₀ i)ᴴ * F₀ i * B₀ i * (C i)⁻¹).trace
    ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (fun i => (ε : ℂ) • B₀ i) = ε ^ 2 * (∑ i, T i).re ∧
    ((∑ i, T i).re : ℂ) = ∑ i, T i := by
  intro F₀ C B₀ T
  have hTerm (i : J) :
      ((((ε : ℂ) • B₀ i)ᴴ) * F₀ i * ((ε : ℂ) • B₀ i) * (C i)⁻¹).trace.re = ε ^ 2 * (T i).re := by
    simp only [T, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, pow_two]
    simp [Complex.mul_re, Complex.mul_im]
  constructor
  · unfold ginibreSpatialMeanCost
    simp only [hTerm, F₀, C, Complex.re_sum, Finset.mul_sum]
  · have hNorm (i : J) : (((T i).re : ℝ) : ℂ) = T i := by
      apply ginibreHermitian_trace_mul_eq_ofReal_re
      · have he : (ginibreRingAmplitudeBlock (k := k + 1) i).IsHermitian := by
          rw [ginibreRingAmplitudeBlock, Matrix.isHermitian_diagonal_iff]
          intro j
          split_ifs <;> simp
        unfold Matrix.IsHermitian F₀
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, he.eq, Matrix.mul_assoc]
      · apply Matrix.IsHermitian.inv
        have hΛ : (ginibreRingAmplitudeActive (k := k + 1) i).IsHermitian := by
          rw [ginibreRingAmplitudeActive, Matrix.isHermitian_diagonal_iff]
          intro j
          unfold ginibreRingOrdinaryWeight
          split_ifs <;> simp
        unfold Matrix.IsHermitian C flagConstraintCovariance
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hΛ.eq, Matrix.mul_assoc]
    simp only [Complex.re_sum, Complex.ofReal_sum, hNorm]

set_option maxHeartbeats 2200000 in
theorem exp_spatialOrdinarySourceLog_mul_reference_eq_pin_weighted
    (n W : ℕ) (z : F → ℂ) (B D : M) (a : J → ℂ) (ε : ℝ) (hz : Matrix.diagonal z = D)
    (V : Matrix I F ℂ) (R : J → M) (Y : J → ComplexUnitary F)
    (hR : ∀ i, IsUnit (R i).det) (hY : ∀ i, IsUnit (ginibreRingAngularLower Y i).det) :
    let z₀ (i : J) (j : F) := (ε : ℂ) * (z j - a i)
    let D₀ (i : J) := D - a i • (1 : M)
    let B₀ (i : J) := B - a i • (1 : M)
    let C (i : J) := flagConstraintCovariance (ginibreRingAmplitudeActive i) V
    let Q (i : J) := (R i)⁻¹ * D₀ i * (ginibreRingAngularLower Y i)⁻¹ * (D₀ i)ᴴ * (Y i).valᴴ
    let T (i : J) := ((B₀ i)ᴴ * (Vᴴ * ginibreRingAmplitudeBlock i * V) * B₀ i * (C i)⁻¹).trace
    let J₀ := ∏ i, ((ginibreRingRadialAngularFactor Y i).det * (R i).det) ^ n
    let X := ginibreSpatialMeanCost ginibreRingAmplitudeBlock ginibreRingAmplitudeActive V
      (fun i => (ε : ℂ) • B₀ i)
    (∀ i, ‖((ε ^ 2 : ℝ) : ℂ) • Q i‖ ≤ 1 / 2) →
    Complex.exp (crossoverArcOrdinarySourceLog n W (ε ^ 2) Q T) * J₀ =
      (∏ i : J, (ginibreRingOrdinaryRedistributedFactor (z₀ i) R Y i) ^ n) *
        (Real.exp (-(W : ℝ) * X) : ℂ) := by
  intro z₀ D₀ B₀ C Q T J₀ X hSmall
  obtain ⟨hX, hT⟩ := ginibreSpatialMeanCost_ring_scaled_eq_trace_sum V B a ε
  have hPin : Complex.exp (-(W : ℂ) * ((ε ^ 2 : ℝ) : ℂ) * (∑ i, T i)) =
      (Real.exp (-(W : ℝ) * X) : ℂ) := by
    rw [← hT, ← Complex.ofReal_natCast W, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_exp]
    rw [show X = ε ^ 2 * (∑ i, T i).re from hX, mul_assoc]
  rw [exp_crossoverArcOrdinarySourceLog n W _ Q T hSmall, hPin]
  have hFactor (i : J) : ginibreRingOrdinaryRedistributedFactor (z₀ i) R Y i =
      (ginibreRingRadialAngularFactor Y i).det * (R i).det *
        ((1 : M) + ((ε ^ 2 : ℝ) : ℂ) • Q i).det :=
    ginibreRingOrdinaryRedistributedFactor_spatial_eq_reference_mul z D a ε hz R Y i (hR i) (hY i)
  simp_rw [hFactor, mul_pow]
  simp only [J₀, mul_pow, Finset.prod_mul_distrib]
  ac_rfl

end NHBandPoisson
