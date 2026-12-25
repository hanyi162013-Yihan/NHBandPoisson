module

public import PeriodicBands.ComplexEntryTraceLinear

/-! # The actual determinant Taylor polynomial has covariance-matched complex expectations -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw.Section4
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem complex_regularized_entry_quadratic_bilinear (A : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) (i j : ι) (v : ℂ) :
    let R := hermitianResolvent (hermitization A) ((η : ℂ) * Complex.I)
    complexRegularizedEntryQuadratic A η i j v =
      complexBilinearQuadratic (regularizedLogDet A η)
        (complexEntryFirstTaylorLinear i j R) (complexEntrySecondTaylorBilinear i j R) v := by
  have hD1 := (complex_regularizedEntryLine_hasDerivAt A hη i j v 0).deriv
  unfold complexRegularizedEntryQuadratic quadraticTaylorAtZero
  rw [hD1, complex_regularizedEntryLine_iteratedDeriv_two A hη]
  simp only [complexRegularizedEntryLine, complexRegularizedEntryDerivative1,
    complexRegularizedEntryDerivative2, complexEntryResolventLine, zero_smul, add_zero,
    one_pow, mul_one, complexBilinearQuadratic, complexEntryFirstTaylorLinear,
    complexEntrySecondTaylorBilinear, complexEntrySecondTaylorInner, LinearMap.coe_mk,
    AddHom.coe_mk]

theorem complex_regularized_entry_quadratic_continuous (A : Matrix ι ι ℂ)
    {η : ℝ} (hη : 0 < η) (i j : ι) : Continuous (complexRegularizedEntryQuadratic A η i j) := by
  change Continuous (fun v => complexRegularizedEntryQuadratic A η i j v)
  simp_rw [complex_regularized_entry_quadratic_bilinear A hη,
    complex_bilinear_quadratic_coordinate_expansion]
  unfold complexRealQuadratic
  fun_prop

theorem complex_regularized_entry_quadratic_scaled_integrable (L : CenteredUnitLaw)
    (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (r : ℝ) :
    Integrable (fun v => complexRegularizedEntryQuadratic A η i j ((r : ℂ) * v)) L.law := by
  simp_rw [complex_regularized_entry_quadratic_bilinear A hη, ← Complex.real_smul,
    complex_bilinear_quadratic_real_scale]
  exact complex_bilinear_quadratic_integrable L _ _ _

theorem complex_regularized_entry_quadratic_scaled_matching (L G : CenteredUnitLaw)
    (hSecond : complexEntrySecondMoment L = complexEntrySecondMoment G)
    (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (r : ℝ) :
    (∫ v, complexRegularizedEntryQuadratic A η i j ((r : ℂ) * v) ∂L.law) =
      ∫ v, complexRegularizedEntryQuadratic A η i j ((r : ℂ) * v) ∂G.law := by
  simp_rw [complex_regularized_entry_quadratic_bilinear A hη, ← Complex.real_smul,
    complex_bilinear_quadratic_real_scale]
  exact complex_bilinear_quadratic_moment_matching L G hSecond _ _ _

end PeriodicBands
