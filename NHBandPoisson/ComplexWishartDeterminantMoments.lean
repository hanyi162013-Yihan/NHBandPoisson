module

public import NHBandPoisson.ComplexWishartSchurRecursion
public import NHBandPoisson.SphericalCoordinateMixedMoments
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The complex Wishart determinant has the product of the successive gamma pivot moments. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal NNReal BigOperators ComplexConjugate ComplexOrder

namespace NHBandPoisson

private def wishartPivotIndexEquiv (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k+1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by intro i; cases i with | inl i => cases i; rfl | inr i => rfl
  right_inv := by intro i; refine Fin.cases rfl (fun _ ↦ rfl) i

private theorem complexWishartSchurExtension_det_and_posSemidef {k : ℕ} (r : ℝ) (hr : 0 < r)
    (z : Fin k → ℂ) (M : Matrix (Fin k) (Fin k) ℂ) :
    let T := complexWishartSchurExtension r z M
    T.det = (r:ℂ) * M.det ∧ (T.PosSemidef ↔ M.PosSemidef) := by
  dsimp only
  let e := wishartPivotIndexEquiv k
  let s : ℂ := (Real.sqrt r : ℂ)
  let A : Matrix Unit Unit ℂ := fun _ _ ↦ r
  let B : Matrix Unit (Fin k) ℂ := fun _ j ↦ s*z j
  let C : Matrix (Fin k) Unit ℂ := fun i _ ↦ s*conj (z i)
  let D : Matrix (Fin k) (Fin k) ℂ := fun i j ↦ conj (z i)*z j + M i j
  have hMat : (complexWishartSchurExtension r z M).submatrix e e = Matrix.fromBlocks A B C D := by
    ext (i|i) (j|j) <;> rfl
  have hA : A.det = (r:ℂ) := Matrix.det_unique _
  have hrC : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let _ : Invertible A := ((Matrix.isUnit_iff_isUnit_det _).mpr
    (hA.symm ▸ isUnit_iff_ne_zero.mpr hrC)).invertible
  let E : Matrix Unit Unit ℂ := .of (fun _ _ ↦ (r:ℂ)⁻¹)
  have hInv : ⅟A = E := by
    apply invOf_eq_right_inv
    ext i j
    cases i
    cases j
    rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply_eq]
    exact mul_inv_cancel₀ hrC
  have hCoeff : s*(r:ℂ)⁻¹*s = 1 := by
    have hs : s^2 = (r:ℂ) := by unfold s; rw [← Complex.ofReal_pow,Real.sq_sqrt hr.le]
    rw [show s*(r:ℂ)⁻¹*s = s^2*(r:ℂ)⁻¹ by ring,hs,mul_inv_cancel₀ hrC]
  have hSchur : D - C * ⅟A * B = M := by
    ext i j
    rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique,Matrix.mul_apply,Fintype.sum_unique,hInv]
    change conj (z i)*z j + M i j - (s*conj (z i)*(r:ℂ)⁻¹*(s*z j)) = M i j
    rw [show s*conj (z i)*(r:ℂ)⁻¹*(s*z j) = (s*(r:ℂ)⁻¹*s)*(conj (z i)*z j) by ring,hCoeff,one_mul]
    abel
  refine ⟨by rw [← Matrix.det_submatrix_equiv_self e, hMat,Matrix.det_fromBlocks₁₁,hSchur,hA],?_⟩
  have hCA : C = Bᴴ := by
    ext i j
    change s*conj (z i) = conj (s*z i)
    rw [map_mul]
    simp [s]
  have hApos : A.PosDef := by
    have hDiag : A = Matrix.diagonal (fun _ : Unit ↦ (r:ℂ)) := by
      ext i j
      cases i
      cases j
      simp [A]
    rw [hDiag,Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.pos_iff.mpr ⟨hr,rfl⟩
  rw [← Matrix.posSemidef_submatrix_equiv e, hMat, hCA,
    Matrix.PosDef.fromBlocks₁₁ B D hApos]
  rw [Matrix.invOf_eq_nonsing_inv] at hSchur
  rw [← hCA,hSchur]

theorem det_complexWishartSchurExtension {k : ℕ} (r : ℝ) (hr : 0 < r)
    (z : Fin k → ℂ) (M : Matrix (Fin k) (Fin k) ℂ) :
    (complexWishartSchurExtension r z M).det = (r:ℂ) * M.det :=
  (complexWishartSchurExtension_det_and_posSemidef r hr z M).1

theorem posDef_complexWishartSchurExtension {k : ℕ} (r : ℝ) (hr : 0 < r)
    (z : Fin k → ℂ) (M : Matrix (Fin k) (Fin k) ℂ) :
    (complexWishartSchurExtension r z M).PosDef ↔ M.PosDef := by
  obtain ⟨hDet,hPSD⟩ := complexWishartSchurExtension_det_and_posSemidef r hr z M
  have hDet' : (complexWishartSchurExtension r z M).det ≠ 0 ↔ M.det ≠ 0 := by
    rw [hDet,mul_ne_zero_iff]
    exact and_iff_right (Complex.ofReal_ne_zero.mpr hr.ne')
  exact ⟨fun h ↦ ((hPSD.mp h.posSemidef).posDef_iff_det_ne_zero).mpr
    (hDet'.mp ((h.posSemidef.posDef_iff_det_ne_zero).mp h)),
    fun h ↦ ((hPSD.mpr h.posSemidef).posDef_iff_det_ne_zero).mpr
      (hDet'.mpr ((h.posSemidef.posDef_iff_det_ne_zero).mp h))⟩

theorem lintegral_complexWishartLaw_det_pow_succ (n k p : ℕ) :
    (∫⁻ A, ENNReal.ofReal (A.det.re^p) ∂complexWishartLaw (n+1) (k+1)) =
      (((n+p).factorial : ℕ) : ℝ≥0∞) / (n.factorial : ℝ≥0∞) *
        ∫⁻ B, ENNReal.ofReal (B.det.re^p) ∂complexWishartLaw n k := by
  let I := ∫⁻ B, ENNReal.ofReal (B.det.re^p) ∂complexWishartLaw n k
  have hMeas :
      Measurable (fun A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ ↦ ENNReal.ofReal (A.det.re^p)) :=
    ((Complex.continuous_re.comp continuous_id.matrix_det).pow p).measurable.ennreal_ofReal
  rw [lintegral_complexWishartLaw_schur n k hMeas]
  have he (r : ℝ) (hr : 0 < r) (z : Fin k → ℂ) (B : Matrix (Fin k) (Fin k) ℂ) :
      ENNReal.ofReal ((complexWishartSchurExtension r z B).det.re^p) =
        ENNReal.ofReal (r^p) * ENNReal.ofReal (B.det.re^p) := by
    rw [det_complexWishartSchurExtension r hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,mul_pow,ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  have h (r : ℝ) (hr : 0 < r) :
      (∫⁻ z : Fin k → ℂ,
        (∫⁻ B, ENNReal.ofReal ((complexWishartSchurExtension r z B).det.re^p) ∂complexWishartLaw n k)
        ∂Measure.pi (fun _ : Fin k ↦ circularGaussian (1/2))) = ENNReal.ofReal (r^p)*I := by
    simp_rw [he r hr,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_const,measure_univ,mul_one]
  rw [lintegral_congr_ae ((ae_gammaNatShape_pos n).mono h)]
  let g (r : ℝ) := ENNReal.ofReal (r^p)
  have hg : Measurable g := (measurable_id.pow_const p).ennreal_ofReal
  change (∫⁻ r, g r * I ∂gammaMeasure (n+1) 1) = _
  rw [lintegral_mul_const _ hg]
  exact congrArg (fun t ↦ t*I) (lintegral_gammaNatShape_pow n p)

/-- The determinant moments of a square standard complex Gaussian Gram matrix. -/
theorem lintegral_complexWishartLaw_square_det_pow (k p : ℕ) :
    (∫⁻ A, ENNReal.ofReal (A.det.re^p) ∂complexWishartLaw k k) =
      ∏ j ∈ Finset.range k, ((j+p).factorial : ℝ≥0∞) / (j.factorial : ℝ≥0∞) := by
  induction k with
  | zero =>
    have h (A : Matrix (Fin 0) (Fin 0) ℂ) : ENNReal.ofReal (A.det.re^p) = 1 := by
      rw [Matrix.det_isEmpty]
      simp
    simp_rw [h]
    rw [lintegral_const,measure_univ,mul_one,Finset.range_zero,Finset.prod_empty]
  | succ k ih =>
    rw [lintegral_complexWishartLaw_det_pow_succ,ih,Finset.prod_range_succ,mul_comm]

end NHBandPoisson
