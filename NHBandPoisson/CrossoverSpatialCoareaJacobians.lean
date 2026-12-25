module

public import NHBandPoisson.CrossoverSpatialHaarStrictTransport
public import NHBandPoisson.GinibreDenseCoareaConstant

/-! The two microscopic coordinate changes in the spatial Schur formula. -/

@[expose] public noncomputable section

open Function Matrix MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem det_vandermonde_complex_smul {r : ℕ} (c : ℂ) (ξ : Fin r → ℂ) :
    (Matrix.vandermonde (c • ξ)).det = c^ginibreTriangularDimension r * (Matrix.vandermonde ξ).det := by
  have h :
      Matrix.vandermonde (c • ξ) =
        Matrix.vandermonde ξ * Matrix.diagonal (fun j : Fin r ↦ c^j.val) := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.vandermonde_apply,Matrix.vandermonde_apply]
    change (c*ξ i)^j.val = ξ i^j.val*c^j.val
    rw [mul_pow,mul_comm]
  rw [h,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum,ginibreTriangularDimension,mul_comm]

theorem norm_microscopicScale_sq {N : ℝ} (hN : 0 < N) :
    ‖(((Real.sqrt N)⁻¹:ℝ):ℂ)‖^2 = N⁻¹ := by
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,Real.sq_sqrt hN.le]

theorem lintegral_crossoverSpatialMicroscopicSpectralScale {r : ℕ} {N : ℝ} (hN : 0 < N)
    (f : (Fin r → ℂ) → ℝ≥0∞) (hf : Measurable f) :
    let c := (((Real.sqrt N)⁻¹ : ℝ):ℂ)
    (∫⁻ z, ENNReal.ofReal (‖(Matrix.vandermonde z).det‖^2)*f z) =
      ENNReal.ofReal (N⁻¹^(r+ginibreTriangularDimension r)) *
        ∫⁻ ξ, ENNReal.ofReal (‖(Matrix.vandermonde ξ).det‖^2)*f (c • ξ) := by
  intro c
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr (Real.sqrt_pos.mpr hN)).ne'
  have hv : Continuous (fun z : Fin r → ℂ ↦ ‖(Matrix.vandermonde z).det‖^2) := by
    apply Continuous.pow
    apply Continuous.norm
    apply Continuous.matrix_det
    exact continuous_matrix fun i j ↦ (continuous_apply i).pow _
  have h := lintegral_complexCoordinateScale c hc (hv.measurable.ennreal_ofReal.mul hf)
  refine h.trans ?_
  have hScale : ‖c‖^2=N⁻¹ := norm_microscopicScale_sq hN
  let b := ginibreTriangularDimension r
  have hV (ξ : Fin r → ℂ) : ‖(Matrix.vandermonde (c • ξ)).det‖^2 =
      N⁻¹^b * ‖(Matrix.vandermonde ξ).det‖^2 := by
    rw [det_vandermonde_complex_smul,norm_mul,norm_pow,mul_pow]
    change (‖c‖^b)^2 * _ = _
    rw [← pow_mul,Nat.mul_comm b 2,pow_mul,hScale]
  let g (ξ : Fin r → ℂ) := ENNReal.ofReal (‖(Matrix.vandermonde ξ).det‖^2)*f (c • ξ)
  have hg : Measurable g := hv.measurable.ennreal_ofReal.mul (hf.comp (continuous_id.const_smul c).measurable)
  have hEq : (∫⁻ ξ, ENNReal.ofReal (‖(Matrix.vandermonde (c • ξ)).det‖^2)*f (c • ξ)) =
      ENNReal.ofReal (N⁻¹^b) * ∫⁻ ξ, g ξ := by
    rw [← lintegral_const_mul'' _ hg.aemeasurable]
    refine lintegral_congr fun ξ ↦ ?_
    rw [hV,ENNReal.ofReal_mul (by positivity : 0 ≤ N⁻¹^b),mul_assoc]
  change ENNReal.ofReal ((‖c‖^2)^Fintype.card (Fin r)) *
      (∫⁻ ξ, ENNReal.ofReal (‖(Matrix.vandermonde (c • ξ)).det‖^2)*f (c • ξ)) =
      ENNReal.ofReal (N⁻¹^(r+b)) * ∫⁻ ξ, g ξ
  rw [hEq,hScale,Fintype.card_fin,← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ N⁻¹^r),← pow_add]

theorem lintegral_crossoverSpatialMicroscopicStrictScale {k : ℕ} {N : ℝ} (hN : 0 < N)
    (f : (FlagLowerEntry (k+1) → ℂ) → ℝ≥0∞) (hf : Measurable f) :
    let c := (((Real.sqrt N)⁻¹ : ℝ):ℂ)
    let K := ENNReal.ofReal ((N/Real.pi)^Fintype.card (FlagLowerEntry (k+1)))
    K * (∫⁻ t, f t) =
      ∫⁻ v, f (c • v) ∂crossoverSpatialStrictMeasure k := by
  intro c K
  unfold crossoverSpatialStrictMeasure
  rw [lintegral_smul_measure,smul_eq_mul]
  have h := lintegral_complexCoordinateScale_restrict_eq N hN f hf univ MeasurableSet.univ
  simp only [preimage_univ,Measure.restrict_univ] at h
  unfold K
  rw [ENNReal.ofReal_pow (by positivity)]
  exact h.symm

end NHBandPoisson
