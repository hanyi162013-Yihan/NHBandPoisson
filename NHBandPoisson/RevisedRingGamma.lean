module

public import NHBandPoisson.RevisedRingExpansion
public import NHBandPoisson.RingMassRatioBound

/-! The marked insertion (C.6) equals the conditional Gaussian integral
of the adjacency-weighted adjugate. -/

@[expose] public noncomputable section

open Matrix Finset MeasureTheory
open scoped ENNReal Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ}

def gammaAverage (z : ℂ) (v : BandVector W n) : ℝ≥0∞ :=
  ∫⁻ A, ENNReal.ofReal (gammaAdjugateNumerator Adjacent
    (matrixRegression v (z • v) A - z • 1)) ∂matrixLaw W n

theorem measurable_gamma_regression (z : ℂ) (v : BandVector W n) :
    Measurable (fun A : BandMatrix W n ↦ ENNReal.ofReal (gammaAdjugateNumerator Adjacent
      (matrixRegression v (z • v) A - z • 1))) :=
  ENNReal.measurable_ofReal.comp ((continuous_gammaAdjugateNumerator Adjacent).comp
    ((continuous_matrixRegression v (z • v)).sub continuous_const)).measurable

theorem gammaAverage_rows (z : ℂ) (v : BandVector W n) :
    gammaAverage z v =
      ∫⁻ y, ENNReal.ofReal (gammaAdjugateNumerator Adjacent
        (conditionedMatrix v (z • v) y-z • 1)) ∂rowsLaw W n := by
  rw [gammaAverage,← rowsLaw_map_matrixFromRows,lintegral_map (measurable_gamma_regression z v)
    (measurable_matrixFromRows W n)]
  simp only [matrixRegression_matrixFromRows]

theorem gamma_cofactor (hW : 0<W) (hn : 3≤n) (i : Site W n) (x : BandVector W n)
    (A : BandMatrix W n) (hA : A *ᵥ pinnedVector i x = x i • pinnedVector i x) :
    gammaAdjugateNumerator Adjacent (A - x i • 1) =
      ∑ r, (neighborhoodMass (pinnedVector i x) r.1 / (3*(W:ℝ))) *
        ‖(pinnedResidualJacobianMatrix A i x).adjugate i r‖^2 := by
  let v := pinnedVector i x
  let S := A-x i • 1
  have hS : S *ᵥ v = 0 := by
    unfold S v
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,hA,sub_self]
  rw [gammaAdjugateNumerator,sum_div]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← rowSupportMass_eq_neighborhoodMass hW hn r,div_mul_eq_mul_div, sum_mul]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [adjugate_apply_eq_pinned_outer S v i hS (pinnedVector_at_pin i x),norm_mul,
    mul_pow,norm_adjugate_shift_eq_norm_pinnedJacobian_cofactor]

theorem gamma_eq_profileSum (hn : 3 ≤ n+1) (a : Fin W) (z : ℂ) {μ : Fin (n+1) → ℝ}
    (hμ : ∀ k, 0<μ k) (hb : μ 0=1) :
    gammaAverage z (alignedVector a μ) =
      ENNReal.ofReal (profileSum a z μ Profile.mark / ∏ j, μ j) := by
  let i : Site W (n+1) := (0,a)
  let x := alignedPinnedParameter 0 a z μ
  let v := pinnedVector i x
  let G (r : Site W (n+1)) (y : BandRows W (n+1)) :=
    alignedAmplitudeScale a μ r.1 * ‖(deletedPinnedResidualJacobian i r x y).det‖^2
  have hv : v=alignedVector a μ := pinnedVector_alignedPinnedParameter 0 a z μ hb
  have hx : x i=z := alignedPinnedParameter_at_pin 0 a z μ
  have hRow (r : Site W (n+1)) : 0 < ∑ j, ‖rowCoefficients v r j‖^2 := by
    rw [hv]
    exact rowCoefficients_norm_sq_pos_aligned a μ hμ r
  have hG (r : Site W (n+1)) : Integrable (G r) (rowsLaw W (n+1)) :=
    (integrable_deletedPinnedResidualJacobian_norm_sq i r x).const_mul _
  have hsum : Integrable (fun y ↦ ∑ r, G r y) (rowsLaw W (n+1)) :=
    integrable_finsetSum _ (fun r _ ↦ hG r)
  have hpoint (y : BandRows W (n+1)) :
      gammaAdjugateNumerator Adjacent (conditionedMatrix v (x i • v) y-x i • 1) = ∑ r, G r y := by
    rw [gamma_cofactor (Nat.zero_lt_of_lt a.isLt) hn i x _
      (conditionedMatrix_mulVec_of_row_norm_pos v (x i • v) hRow y)]
    refine sum_congr rfl fun r _ ↦ ?_
    unfold G
    rw [show pinnedVector i x = v from rfl,norm_deletedPinnedResidualJacobian_eq_cofactor]
    have hM : neighborhoodMass v r.1 = alignedRowMass a μ (r.1,a) := by
      rw [← aligned_S hn a hμ ∅ z,neighborhoodMass,hv]
      have he (j) := blockMass_alignedVector a μ j (hμ j).le
      simp only [he, Profile.S, alignedProfile,
        finRotate_apply,finRotate_symm_apply]
    rw [hM,alignedAmplitudeScale,entryVariance_eq_inv_three_width,div_eq_inv_mul]
  have he : (∫ y, ∑ r, G r y ∂rowsLaw W (n+1)) = profileSum a z μ Profile.mark / ∏ j, μ j := by
    rw [integral_finsetSum _ (fun r _ ↦ hG r)]
    simp only [G,integral_const_mul]
    exact deletion_eq_profileSum hn a z hμ hb
  rw [gammaAverage_rows,← he,ofReal_integral_eq_lintegral_ofReal hsum
    (Filter.Eventually.of_forall fun y ↦ sum_nonneg fun r _ ↦
      mul_nonneg (alignedAmplitudeScale_pos a μ hμ r.1).le (sq_nonneg _))]
  apply lintegral_congr
  intro y
  rw [← hpoint,hx,hv]

end NHBandPoisson.RevisedRing
