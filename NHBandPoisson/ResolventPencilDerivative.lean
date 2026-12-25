module

public import NHBandPoisson.BandPencilPreimages
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The two derivative formulas for the row-resolvent quotient used in
the fractional and negative logarithmic moment estimates. -/

@[expose] public section

open Filter Set
open scoped Topology Matrix BigOperators

namespace NHBandPoisson

variable {W ℓ : ℕ} {J : Type*} [Fintype J]

private theorem continuous_shiftedMatrix_spectral (A : BandMatrix W ℓ) :
    Continuous (shiftedBandMatrix A) :=
  continuous_const.sub (continuous_id.smul continuous_const)

theorem eventually_shiftedDet_ne_zero_at {A : BandMatrix W ℓ} {z : ℂ}
    (hz : (shiftedBandMatrix A z).det ≠ 0) :
    ∀ᶠ w in 𝓝 z, (shiftedBandMatrix A w).det ≠ 0 :=
  ((continuous_shiftedMatrix_spectral A).matrix_det.continuousAt).eventually_ne hz

theorem continuousAt_shiftedMatrix_inverse {A : BandMatrix W ℓ} {z : ℂ}
    (hz : (shiftedBandMatrix A z).det ≠ 0) :
    ContinuousAt (fun w ↦ (shiftedBandMatrix A w)⁻¹) z := by
  have h : ContinuousAt Ring.inverse (shiftedBandMatrix A z).det := by
    have hEq : (Ring.inverse : ℂ → ℂ) = Inv.inv := funext fun _ ↦ Ring.inverse_eq_inv _
    rw [hEq]
    exact continuousAt_inv₀ hz
  exact (continuousAt_matrix_inv _ h).comp ((continuous_shiftedMatrix_spectral A).continuousAt)

theorem shiftedMatrix_inverse_sub_eq {A : BandMatrix W ℓ} {z w : ℂ}
    (hz : (shiftedBandMatrix A z).det ≠ 0) (hw : (shiftedBandMatrix A w).det ≠ 0) :
    (shiftedBandMatrix A w)⁻¹-(shiftedBandMatrix A z)⁻¹ =
      (w-z) • ((shiftedBandMatrix A w)⁻¹*(shiftedBandMatrix A z)⁻¹) := by
  have hzU : IsUnit (shiftedBandMatrix A z) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz)
  have hwU : IsUnit (shiftedBandMatrix A w) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hw)
  rw [Matrix.inv_sub_inv (iff_of_true hwU hzU)]
  have he : shiftedBandMatrix A z-shiftedBandMatrix A w =
      (w-z) • (1 : BandMatrix W ℓ) := by
    unfold shiftedBandMatrix
    rw [sub_smul]
    abel
  rw [he, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

set_option maxHeartbeats 750000 in
theorem hasDerivAt_shiftedMatrix_inverse_apply {A : BandMatrix W ℓ} {z : ℂ}
    (hz : (shiftedBandMatrix A z).det ≠ 0) (i j : Site W ℓ) :
    HasDerivAt (fun w ↦ (shiftedBandMatrix A w)⁻¹ i j)
      (((shiftedBandMatrix A z)⁻¹*(shiftedBandMatrix A z)⁻¹) i j) z := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  let G (w : ℂ) := (shiftedBandMatrix A w)⁻¹
  have hG : ContinuousAt G z := continuousAt_shiftedMatrix_inverse hz
  have hProduct : ContinuousAt (fun w ↦ (G w * G z) i j) z := by
    change ContinuousAt (fun w ↦ ∑ k, G w i k * G z k j) z
    exact tendsto_finsetSum _ fun k _ ↦
      (((continuous_apply k).continuousAt.comp ((continuous_apply i).continuousAt.comp hG)).mul
        continuousAt_const).tendsto
  have he : slope (fun w ↦ G w i j) z =ᶠ[𝓝[≠] z] fun w ↦ (G w*G z) i j := by
    filter_upwards [(eventually_shiftedDet_ne_zero_at hz).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with w hw hwz
    have hInner := congrArg (fun M : BandMatrix W ℓ ↦ M i j) (shiftedMatrix_inverse_sub_eq hz hw)
    change G w i j-G z i j=(w-z)*(G w*G z) i j at hInner
    rw [slope_def_module, smul_eq_mul, hInner, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hwz),
      one_mul]
  exact hProduct.tendsto.mono_left nhdsWithin_le_nhds |>.congr' he.symm

/-- The quotient derivative is the resampled row applied to the square
of the resolvent column. -/
theorem hasDerivAt_rowResolventQuotient {A : BandMatrix W ℓ} {z : ℂ}
    (i : Site W ℓ) (b : BandVector W ℓ) (hz : (shiftedBandMatrix A z).det ≠ 0) :
    HasDerivAt (rowResolventQuotient A i b)
      ((b ᵥ*((shiftedBandMatrix A z)⁻¹*(shiftedBandMatrix A z)⁻¹)) i) z := by
  have h : HasDerivAt (fun w ↦ (b ᵥ* (shiftedBandMatrix A w)⁻¹) i)
      ((b ᵥ*((shiftedBandMatrix A z)⁻¹*(shiftedBandMatrix A z)⁻¹)) i) z := by
    unfold Matrix.vecMul dotProduct
    exact HasDerivAt.fun_sum (fun j _ ↦ (hasDerivAt_shiftedMatrix_inverse_apply hz j i).const_mul (b j))
  have he : rowResolventQuotient A i b =ᶠ[𝓝 z]
      fun w ↦ (b ᵥ* (shiftedBandMatrix A w)⁻¹) i := by
    filter_upwards [eventually_shiftedDet_ne_zero_at hz] with w hw
    exact rowResolventQuotient_eq_resolventColumn A i b w hw
  exact h.congr_of_eventuallyEq he

end NHBandPoisson
