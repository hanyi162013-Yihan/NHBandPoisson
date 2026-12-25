module

public import NHBandPoisson.OpenKernelFullRegression

/-! The fixed-row regression law does not depend on the scale of the
representative of the kernel line. -/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

theorem gaussianRowAction_coeff_smul (a x : J → ℂ) (c : ℂ) :
    gaussianRowAction (c • a) x = c * gaussianRowAction a x := by
  unfold gaussianRowAction
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem gaussianRowLift_coeff_smul (a : J → ℂ) (u : ℂ) {c : ℂ} (hc : c ≠ 0) :
    gaussianRowLift (c • a) (c*u) = gaussianRowLift a u := by
  let A : ℂ := ((∑ j, ‖a j‖^2 : ℝ) : ℂ)
  have hA : ((∑ j, ‖(c • a) j‖^2 : ℝ) : ℂ) = (c * conj c) * A := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
      Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', A]
  funext j
  change conj ((c • a) j) / ((∑ j, ‖(c • a) j‖^2 : ℝ) : ℂ) * (c*u) = conj (a j) / A * u
  rw [hA, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases h : A = 0
  · simp [h]
  · have hc' : conj c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc
    field_simp [hc,hc',h]

theorem gaussianRowAtAction_coeff_smul (a x : J → ℂ) (u : ℂ) {c : ℂ} (hc : c ≠ 0) :
    gaussianRowAtAction (c • a) (c*u) x = gaussianRowAtAction a u x := by
  simp only [gaussianRowAtAction, gaussianRowResidual, gaussianRowAction_coeff_smul,
    gaussianRowLift_coeff_smul a _ hc]

theorem gaussianRowAtAction_coeff_div (a x : J → ℂ) (u : ℂ) {c : ℂ} (hc : c ≠ 0) :
    gaussianRowAtAction (fun j ↦ a j / c) u x = gaussianRowAtAction a (c*u) x := by
  have hk := gaussianRowAtAction_coeff_smul (fun j ↦ a j / c) x u hc
  have h : c • (fun j ↦ a j / c) = a := by
    funext j
    change c * (a j / c) = a j
    field_simp
  rw [h] at hk
  exact hk.symm

variable {W ℓ : ℕ}

/-- Turn the diagonal-normalized constraint into the corresponding raw
row regression with the same sampled noise. -/
theorem openKernelRegressedRows_eq_raw (z : ℂ) (i : Site W ℓ) (x : DeletedSite i → ℂ)
    (y : OpenKernelRetainedRows i) (r : DeletedSite i) (hx : x r ≠ 0) :
    openKernelRegressedRows z i x y r =
      gaussianRowAtAction (fun j : OpenKernelActive r.val ↦ fixedKernelPinnedVector i x j.val)
        (z * fixedKernelPinnedVector i x r.val) (y r) := by
  simp only [openKernelRegressedRows, fixedKernelPinnedVector_retained]
  rw [mul_comm z]
  exact gaussianRowAtAction_coeff_div _ _ _ hx

end NHBandPoisson
