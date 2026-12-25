module

public import NHBandPoisson.ComplexWishartSquareDensity
public import NHBandPoisson.ComplexWishartTilt

/-! The complex Wishart density of every full-rank rectangular Gram law. -/

@[expose] public noncomputable section

open Matrix MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators

namespace NHBandPoisson

def complexWishartDeterminantTiltMass (k p : ℕ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range k, ((j+p).factorial : ℝ≥0∞) / (j.factorial : ℝ≥0∞)

theorem complexWishartDeterminantTiltMass_ne_zero (k p : ℕ) :
    complexWishartDeterminantTiltMass k p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact ENNReal.div_ne_zero.mpr ⟨by exact_mod_cast Nat.factorial_ne_zero (j+p), ENNReal.natCast_ne_top _⟩

theorem complexWishartDeterminantTiltMass_ne_top (k p : ℕ) :
    complexWishartDeterminantTiltMass k p ≠ ⊤ :=
  ENNReal.prod_ne_top (fun j _ ↦ ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (by exact_mod_cast Nat.factorial_ne_zero j))

def complexWishartDensityConstant (k p : ℕ) : ℝ≥0∞ :=
  complexWishartSquareDensityConstant k / complexWishartDeterminantTiltMass k p

def complexWishartCoordinateDensity {k : ℕ} (p : ℕ) (x : HermitianMatrixCoordinates k) : ℝ≥0∞ :=
  complexWishartDensityConstant k p *
    (complexWishartSquareWeight x * ENNReal.ofReal ((hermitianMatrixOfCoordinates x).det.re^p))

theorem measurable_complexWishartCoordinateDensity (k p : ℕ) :
    Measurable (complexWishartCoordinateDensity (k := k) p) :=
  measurable_const.mul ((measurable_complexWishartSquareWeight k).mul
    (((Complex.continuous_re.comp ((continuous_hermitianMatrixOfCoordinates k).matrix_det)).pow p).measurable.ennreal_ofReal))

theorem lintegral_complexWishartLaw_eq_density (k p : ℕ)
    {f : Matrix (Fin k) (Fin k) ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ A, f A ∂complexWishartLaw (k+p) k) =
      ∫⁻ x, complexWishartCoordinateDensity p x * f (hermitianMatrixOfCoordinates x) := by
  let M := complexWishartDeterminantTiltMass k p
  let C := complexWishartSquareDensityConstant k
  let g (A : Matrix (Fin k) (Fin k) ℂ) := ENNReal.ofReal (A.det.re^p) * f A
  let H (x : HermitianMatrixCoordinates k) := complexWishartSquareWeight x * g (hermitianMatrixOfCoordinates x)
  have hg : Measurable g :=
    (((Complex.continuous_re.comp continuous_id.matrix_det).pow p).measurable.ennreal_ofReal).mul hf
  have hH : Measurable H := (measurable_complexWishartSquareWeight k).mul
    (hg.comp (continuous_hermitianMatrixOfCoordinates k).measurable)
  have hM₀ : M ≠ 0 := complexWishartDeterminantTiltMass_ne_zero k p
  have hM₁ : M ≠ ⊤ := complexWishartDeterminantTiltMass_ne_top k p
  have hT := lintegral_complexWishartLaw_square_det_tilt k p hf
  change (∫⁻ A, g A ∂complexWishartLaw k k) =
    M * ∫⁻ A, f A ∂complexWishartLaw (k+p) k at hT
  rw [lintegral_complexWishartLaw_square_eq_density k hg] at hT
  change C * (∫⁻ x, H x) = M * ∫⁻ A, f A ∂complexWishartLaw (k+p) k at hT
  calc
    _ = M⁻¹ * (M * ∫⁻ A, f A ∂complexWishartLaw (k+p) k) := by
      rw [← mul_assoc,ENNReal.inv_mul_cancel hM₀ hM₁,one_mul]
    _ = (C/M) * ∫⁻ x, H x := by rw [← hT, div_eq_mul_inv,mul_left_comm,mul_assoc]
    _ = _ := by
      rw [← lintegral_const_mul _ hH]
      apply lintegral_congr
      intro x
      unfold complexWishartCoordinateDensity complexWishartDensityConstant H g
      simp only [mul_assoc]
      rfl

theorem complexWishartLaw_map_hermitianReadout_eq_withDensity (k p : ℕ) :
    (complexWishartLaw (k+p) k).map hermitianMatrixReadout =
      volume.withDensity (complexWishartCoordinateDensity p) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let g (A : Matrix (Fin k) (Fin k) ℂ) := f (hermitianMatrixReadout A)
  have hg : Measurable g := hf.comp (continuous_hermitianMatrixReadout k).measurable
  rw [lintegral_map hf (continuous_hermitianMatrixReadout k).measurable,
    lintegral_complexWishartLaw_eq_density k p hg,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_complexWishartCoordinateDensity k p) hf]
  simp only [g,hermitianMatrixReadout_ofCoordinates,Pi.mul_apply]

end NHBandPoisson
