module

public import EllipticLaw.Appendix.EllipticDysonHeightError
public import EllipticLaw.Appendix.EllipticDysonDerivative
public import EllipticLaw.Appendix.EllipseAreaMap
public import EllipticLaw.Section5.CircularRadiusLaws

/-! # The explicit positive branch in C.12 and its uniform height error

The branch is an actual uniquely determined positive scalar solution. Its
potential is the rho=0 Dyson variational potential from the preserved project.
This deterministic calculation does not assume a random-matrix limit theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

def circularRegularizedV (z : ℂ) (η : ℝ) : ℝ := ellipticDysonV 0 z η

def circularRegularizedPotential (z : ℂ) (η : ℝ) : ℝ :=
  Real.log ((η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2) / 2 -
    (circularRegularizedV z η) ^ 2 / 2

theorem circular_dyson_scalar_equation (z : ℂ) {η : ℝ} (hη : 0 < η) :
    let r := ellipticDysonParameter 0 z η
    η ^ 2 * r / (1 - r) ^ 2 + ‖z‖ ^ 2 * r = 1 := by
  intro r
  have h := (ellipticDysonParameter_spec (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη z).2
  change ellipticDysonScalar 0 z η r = 1 at h
  convert h using 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  dsimp only [ellipticDysonScalar, dysonRatio]
  simp only [zero_mul, neg_zero, add_zero, one_pow, div_one, neg_mul, one_mul, ← sub_eq_add_neg]
  ring

theorem circular_regularized_parameter_identity (z : ℂ) {η : ℝ} (hη : 0 < η) :
    ellipticDysonParameter 0 z η *
      ((η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2) = 1 := by
  let r := ellipticDysonParameter 0 z η
  have hr := ellipticDysonParameter_spec (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη z
  have hu : 1 - r ≠ 0 := (sub_pos.mpr hr.1.2).ne'
  calc
    _ = η ^ 2 * r / (1 - r) ^ 2 + ‖z‖ ^ 2 * r := by
      change r * ((η + η * r / (1 - r)) ^ 2 + ‖z‖ ^ 2) = _
      field_simp [hu]
      <;> ring
    _ = 1 := circular_dyson_scalar_equation z hη

theorem circularRegularizedV_pos (z : ℂ) {η : ℝ} (hη : 0 < η) :
    0 < circularRegularizedV z η :=
  (ellipticDysonV_bounds (by norm_num) (by norm_num) hη z).1

theorem circularRegularizedV_equation (z : ℂ) {η : ℝ} (hη : 0 < η) :
    circularRegularizedV z η = (η + circularRegularizedV z η) /
      ((η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2) := by
  have hv := circularRegularizedV_pos z hη
  have hd : 0 < (η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2 := by positivity
  have hparam : circularRegularizedV z η = ellipticDysonParameter 0 z η * (η + circularRegularizedV z η) := by
    dsimp only [circularRegularizedV, ellipticDysonV]
    have hr := ellipticDysonParameter_spec (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη z
    field_simp [(sub_pos.mpr hr.1.2).ne']
    <;> ring
  apply (eq_div_iff hd.ne').mpr
  calc
    _ = (ellipticDysonParameter 0 z η * (η + circularRegularizedV z η)) *
        ((η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2) :=
      congrArg (fun t => t * ((η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2)) hparam
    _ = (η + circularRegularizedV z η) *
        (ellipticDysonParameter 0 z η * ((η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2)) := by
      ring
    _ = _ := by rw [circular_regularized_parameter_identity z hη, mul_one]

theorem circularRegularizedV_unique (z : ℂ) {η v : ℝ} (hη : 0 < η) (hv : 0 < v)
    (he : v = (η + v) / ((η + v) ^ 2 + ‖z‖ ^ 2)) : v = circularRegularizedV z η := by
  let r := v / (η + v)
  have hw : 0 < η + v := add_pos hη hv
  have hr0 : 0 < r := div_pos hv hw
  have hr1 : r < 1 := (div_lt_one hw).mpr (by linarith)
  have hu : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
  have hd : 0 < (η + v) ^ 2 + ‖z‖ ^ 2 := by positivity
  have he' := (eq_div_iff hd.ne').mp he
  have hscalar : ellipticDysonScalar 0 z η r = 1 := by
    have hf : ellipticDysonScalar 0 z η r = v * ((η + v) ^ 2 + ‖z‖ ^ 2) / (η + v) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      dsimp only [ellipticDysonScalar, dysonRatio, r]
      simp only [zero_mul, neg_zero, add_zero, one_pow, div_one]
      field_simp [hw.ne', hη.ne']
      <;> ring
    rw [hf, he', div_self hw.ne']
  have hq := ellipticDysonParameter_spec (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη z
  have hrEq : r = ellipticDysonParameter 0 z η :=
    (ellipticDysonScalar_strictMonoOn (by norm_num) (by norm_num) hη z).injOn
      ⟨hr0.le, hr1⟩ ⟨hq.1.1.le, hq.1.2⟩ (hscalar.trans hq.2.symm)
  change v = η * ellipticDysonParameter 0 z η / (1 - ellipticDysonParameter 0 z η)
  rw [← hrEq]
  dsimp only [r]
  field_simp [hw.ne', hη.ne']
  <;> ring

theorem circularRegularizedPotential_eq_dyson (z : ℂ) {η : ℝ} (hη : 0 < η) :
    circularRegularizedPotential z η = ellipticDysonPotential 0 z η := by
  let r := ellipticDysonParameter 0 z η
  have hr := ellipticDysonParameter_spec (by norm_num : (0 : ℝ) ≤ 0) (by norm_num) hη z
  have hu : 1 - r ≠ 0 := (sub_pos.mpr hr.1.2).ne'
  have hden : (η + circularRegularizedV z η) ^ 2 + ‖z‖ ^ 2 = r⁻¹ := by
    rw [inv_eq_one_div]
    apply (eq_div_iff hr.1.1.ne').mpr
    simpa only [mul_comm] using circular_regularized_parameter_identity z hη
  have hs := circular_dyson_scalar_equation z hη
  change η ^ 2 * r / (1 - r) ^ 2 + ‖z‖ ^ 2 * r = 1 at hs
  unfold circularRegularizedPotential
  rw [hden, Real.log_inv]
  unfold ellipticDysonPotential ellipticDysonObjective ellipticDysonZeroObjective
  change (-Real.log r) / 2 - (circularRegularizedV z η) ^ 2 / 2 =
    (-Real.log r + z.re ^ 2 * r / (1 + 0 * r) + z.im ^ 2 * r / (1 - 0 * r) - 1) / 2 + η ^ 2 * r / (2 * (1 - r))
  have hq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  simp only [zero_mul, add_zero, sub_zero, div_one]
  rw [show -Real.log r + z.re ^ 2 * r + z.im ^ 2 * r - 1 =
      -Real.log r + (‖z‖ ^ 2 * r - 1) by rw [← hq]; ring]
  have hOne : ‖z‖ ^ 2 * r - 1 = -(η ^ 2 * r / (1 - r) ^ 2) := by linarith
  rw [hOne]
  change -Real.log r / 2 - (η * r / (1 - r)) ^ 2 / 2 = _
  field_simp [hu]
  <;> ring

theorem horizontal_circular_potential_eq (z : ℂ) :
    horizontalEllipticPotential 0 z =
      ∫ w, Real.log ‖z - w‖ ∂diskProbabilityMeasure 1 := by
  rw [horizontalEllipticPotential_eq_disk_stretch (by norm_num) (by norm_num)]
  congr 1
  funext w
  have hw : ellipseStretch 0 w = w := by apply Complex.ext <;> simp
  rw [hw]

theorem circularRegularizedPotential_height_error (z : ℂ) {η : ℝ} (hη : 0 < η) :
    0 ≤ circularRegularizedPotential z η - (∫ w, Real.log ‖z - w‖ ∂diskProbabilityMeasure 1) ∧
      circularRegularizedPotential z η - (∫ w, Real.log ‖z - w‖ ∂diskProbabilityMeasure 1) ≤ η := by
  rw [circularRegularizedPotential_eq_dyson z hη, ← horizontal_circular_potential_eq]
  exact ellipticDysonPotential_height_error (by norm_num) (by norm_num) hη z

end PeriodicBands
