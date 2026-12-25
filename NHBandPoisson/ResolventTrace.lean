module

public import NHBandPoisson.PinnedResolvent
public import NHBandPoisson.ScalarSpectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The trace of the resolvent as a sum over the eigenvalue multiset. -/

@[expose] public section

open scoped Matrix BigOperators Polynomial

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem trace_inverse_eq_sum_orderedEigenvalues_inv (B : Matrix I I ℂ) (hB : B.det ≠ 0) :
    B⁻¹.trace = ∑ j, (orderedEigenvalues B j)⁻¹ := by
  have hU := isUnit_iff_ne_zero.mpr hB
  let c : ℂ := (-1) ^ Fintype.card I * ((B⁻¹).det)⁻¹
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (inv_ne_zero (isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det B hU)))
  have hp : B.charpoly = Polynomial.C c * (B⁻¹).charpolyRev := by
    have h := Matrix.charpoly_inv B⁻¹ ((Matrix.isUnit_iff_isUnit_det B⁻¹).mpr
      (Matrix.isUnit_nonsing_inv_det B hU))
    rw [Matrix.nonsing_inv_nonsing_inv B hU] at h
    simpa only [c, map_mul, map_pow, map_neg, map_one, Ring.inverse_eq_inv] using h
  have h0 : B.charpoly.eval 0 = c := by rw [hp]; simp
  have h1 : B.charpoly.derivative.eval 0 = c * (-B⁻¹.trace) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [hp, Polynomial.coeff_C_mul]
  have h := (IsAlgClosed.splits B.charpoly).eval_derivative_div_eval_of_ne_zero
    (x := 0) (by rw [h0]; exact hc)
  rw [h1, h0, mul_div_cancel_left₀ _ hc,
    ← sum_orderedEigenvalues_eq_sum_roots B (fun w ↦ 1 / (0 - w))] at h
  simpa only [zero_sub, one_div, inv_neg, Finset.sum_neg_distrib, neg_inj] using h

theorem trace_shiftedBandMatrix_inverse_eq_sum {W ℓ : ℕ} (A : BandMatrix W ℓ) (z : ℂ)
    (h : (shiftedBandMatrix A z).det ≠ 0) :
    (shiftedBandMatrix A z)⁻¹.trace = ∑ j, (orderedEigenvalues A j - z)⁻¹ := by
  rw [trace_inverse_eq_sum_orderedEigenvalues_inv _ h]
  change (∑ j, (orderedEigenvalues (A - z • 1) j)⁻¹) = _
  simp only [sub_eq_add_neg, ← neg_smul]
  exact sum_orderedEigenvalues_add_scalar A (-z) (fun w ↦ w⁻¹)

theorem eval_charpoly_ne_zero_of_shifted_det_ne_zero {W ℓ : ℕ} (A : BandMatrix W ℓ) (z : ℂ)
    (h : (shiftedBandMatrix A z).det ≠ 0) : A.charpoly.eval z ≠ 0 := by
  rw [Matrix.eval_charpoly]
  have hM : Matrix.scalar (Site W ℓ) z - A = -(shiftedBandMatrix A z) := by
    unfold shiftedBandMatrix
    rw [neg_sub]
    have he : Matrix.scalar (Site W ℓ) z = z • (1 : BandMatrix W ℓ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [he]
  rw [hM, Matrix.det_neg]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

/-- The sum of the pinned scalar resolvent responses equals the sum of
the spectral ratios in the radial identity. -/
theorem sum_resolvent_response_eq_sum_spectral_ratio {W ℓ : ℕ} (A : BandMatrix W ℓ) (z : ℂ)
    (h : (shiftedBandMatrix A z).det ≠ 0) :
    (∑ i : Site W ℓ, (1 + z * (shiftedBandMatrix A z)⁻¹ i i)) =
      ∑ j, orderedEigenvalues A j / (orderedEigenvalues A j - z) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  change (∑ _ : Site W ℓ, (1 : ℂ)) + z * (shiftedBandMatrix A z)⁻¹.trace = _
  rw [trace_shiftedBandMatrix_inverse_eq_sum A z h, Finset.mul_sum]
  have he : (∑ _ : Site W ℓ, (1 : ℂ)) = ∑ _ : Fin (Fintype.card (Site W ℓ)), (1 : ℂ) := by simp
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hz : orderedEigenvalues A j - z ≠ 0 := by
    intro hzero
    have he := sub_eq_zero.mp hzero
    have hj := (mem_roots_iff_exists_orderedEigenvalues A z).2 ⟨j, he⟩
    exact eval_charpoly_ne_zero_of_shifted_det_ne_zero A z h
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hj)
  field_simp [hz]
  ring

end NHBandPoisson
