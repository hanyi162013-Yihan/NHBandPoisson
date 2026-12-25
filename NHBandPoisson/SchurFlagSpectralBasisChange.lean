module

public import NHBandPoisson.SchurFlagSpectralCoordinateSplit
public import NHBandPoisson.RegularFiberArea

/-! Affine change of variables on the strictly upper entries with a fixed
Schur diagonal. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure Set
open scoped Matrix.Norms.Elementwise ENNReal BigOperators

namespace NHBandPoisson

variable {k : ℕ}

def schurFlagSpectralBasisChange (U : Matrix (Fin k) (Fin k) ℂ)
    (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ) : FlagLowerEntry k → ℂ :=
  schurFlagStrictUpperReadout k ((U * schurFlagUpperOfSpectral z v) * U⁻¹)

theorem schurFlagSpectralBasisChange_eq_affine
    (U : Matrix (Fin k) (Fin k) ℂ) (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ) :
    schurFlagSpectralBasisChange U z v =
      schurFlagStrictUpperReadout k ((U * Matrix.diagonal z) * U⁻¹) +
        schurFlagUpperConjugationMap U U⁻¹ v := by
  unfold schurFlagSpectralBasisChange schurFlagUpperOfSpectral
  rw [Matrix.mul_add,Matrix.add_mul,map_add]
  rfl

theorem schurFlagUpperOfSpectral_basisChange
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U.IsUpperTriangular) (hDet : U.det ≠ 0)
    (z : Fin k → ℂ) (v : FlagLowerEntry k → ℂ) :
    schurFlagUpperOfSpectral z (schurFlagSpectralBasisChange U z v) =
      (U * schurFlagUpperOfSpectral z v) * U⁻¹ := by
  let A := schurFlagUpperOfSpectral z v
  let D := (U*A)*U⁻¹
  have hA : A.IsUpperTriangular := schurFlagUpperOfSpectral_isUpperTriangular _ _
  have hUi : U⁻¹.IsUpperTriangular := upperTriangular_nonsing_inv U hU
  have hD : D.IsUpperTriangular := (hU.mul hA).mul hUi
  have hDdiag (i : Fin k) : D i i = z i := by
    change ((U*A)*U⁻¹) i i = z i
    rw [upperTriangular_mul_apply_diag _ _ (hU.mul hA) hUi,
      upperTriangular_mul_apply_diag _ _ hU hA,show A i i = z i from schurFlagUpperOfSpectral_diag _ _ _]
    have h := upperTriangular_mul_apply_diag U U⁻¹ hU hUi i
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDet),Matrix.one_apply_eq] at h
    rw [mul_right_comm,← h,one_mul]
  change schurFlagUpperOfSpectral z (schurFlagStrictUpperReadout k D) = D
  have hz : (fun i ↦ D i i) = z := funext hDdiag
  rw [← hz,schurFlagUpperOfSpectral_readout D hD]

theorem schurFlagUpperConjugation_abs_det_pos
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U.IsUpperTriangular) (hDet : U.det ≠ 0) :
    0 < |LinearMap.det ((schurFlagUpperConjugationMap U U⁻¹).restrictScalars ℝ)| := by
  rw [abs_det_schurFlagUpperConjugationMap U hU hDet]
  have h (i : Fin k) := norm_pos_iff.mpr (hU.det_ne_zero_iff.mp hDet i)
  exact Finset.prod_pos (fun p _ ↦ pow_pos (div_pos (h p.1) (h p.2.val)) _)

theorem lintegral_schurFlagSpectralBasisChange
    (U : Matrix (Fin k) (Fin k) ℂ) (hU : U.IsUpperTriangular) (hDet : U.det ≠ 0)
    (z : Fin k → ℂ) (g : (FlagLowerEntry k → ℂ) → ℝ≥0∞) :
    (∫⁻ v, g v) =
      ∫⁻ v, ENNReal.ofReal |LinearMap.det ((schurFlagUpperConjugationMap U U⁻¹).restrictScalars ℝ)| *
        g (schurFlagSpectralBasisChange U z v) := by
  let E := FlagLowerEntry k → ℂ
  let L := (schurFlagUpperConjugationMap U U⁻¹).restrictScalars ℝ
  let c := schurFlagStrictUpperReadout k ((U * Matrix.diagonal z) * U⁻¹)
  let f (v : E) := schurFlagSpectralBasisChange U z v
  have he (v : E) : f v = c + L v := schurFlagSpectralBasisChange_eq_affine U z v
  have hL : L.det ≠ 0 := abs_ne_zero.mp (schurFlagUpperConjugation_abs_det_pos U hU hDet).ne'
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    exact not_not.mp (mt LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hL)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab ↦ hi (add_left_cancel (by simpa only [he] using hab)),?_⟩
    intro y
    obtain ⟨v,hv⟩ := L.injective_iff_surjective.mp hi (y-c)
    exact ⟨v,by rw [he,hv,add_sub_cancel]⟩
  have hD (v : E) : HasFDerivAt f L.toContinuousLinearMap v := by
    rw [show f = (fun v ↦ c + L v) from funext he]
    exact (L.toContinuousLinearMap.hasFDerivAt (x := v)).const_add c
  have hArea := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E)
    MeasurableSet.univ (f := f) (fun v _ ↦ (hD v).hasFDerivWithinAt) hf.1.injOn g
  simp only [image_univ,hf.2.range_eq,Measure.restrict_univ] at hArea
  change (∫⁻ v : E, g v) = ∫⁻ v : E, ENNReal.ofReal |L.det| * g (f v)
  exact hArea

end NHBandPoisson
