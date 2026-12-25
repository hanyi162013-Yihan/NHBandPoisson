module

public import NHBandPoisson.PoissonShortDirectionDet

/-! Section 6.2. The centered null line is dominated by the shifted
null line with a cost exponential in the squared operator norm of the
shift. This comparison also applies to paths of fixed length. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

open PoissonShortDirection

variable {J : Type*} [Fintype J] [DecidableEq J] {p : J} {W : ℕ}
  {M : DirectionArray p} {b : J → ℝ}

theorem directionTangent_det_mean_le_shift (M : DirectionArray p) (x : RowOffPin p → ℂ) :
    (∫⁻ Z, ENNReal.ofReal (‖(directionTangent Z x).det‖^2) ∂directionArrayLaw p) ≤
    ∫⁻ Z, ENNReal.ofReal (‖(directionTangent (Z+M) x).det‖^2) ∂directionArrayLaw p := by
  let T (Z : DirectionArray p) := directionTangent Z x
  have hT : Continuous T :=
    (continuous_directionMinor p).add
      ((continuous_id.matrix_mulVec continuous_const).neg.matrix_vecMulVec continuous_const)
  have hR (i : RowOffPin p) (Z : DirectionArray p) : T (reflectRow i Z) = reflectRow i (T Z) := by
    ext k j
    by_cases hk : k = i <;>
      simp [T,directionTangent,directionMinor,reflectRow,hk,Matrix.mulVec,Matrix.vecMulVec_apply,
        dotProduct,Finset.sum_neg_distrib]
    ring
  have hA (Z : DirectionArray p) : directionTangent (Z+M) x = T Z + T M := by
    ext i j
    simp only [T,directionTangent,directionMinor_add,Matrix.add_mulVec,Matrix.add_apply,
      Matrix.vecMulVec_apply,Pi.neg_apply,Pi.add_apply]
    ring
  simp_rw [hA]
  exact detMass_integral (1/2) T hT hR (T M)

/-- The Gaussian density in the pin chart loses at most the cost of
the linear constraint. The tangent determinant improves under the shift. -/
theorem DirectionSpectrum.short_slice (hs : DirectionSpectrum W M b)
    {c : ℝ} (hb : ∀ j, b j ≤ c) (x : RowOffPin p → ℂ) :
    (∫⁻ Y, directionSlice (0 : DirectionArray p) x Y ∂directionSquareLaw p) ≤
      ENNReal.ofReal (Real.exp (c * (W:ℝ))) *
        ∫⁻ Y, directionSlice M x Y ∂directionSquareLaw p := by
  have h0 : DirectionSpectrum W (0 : DirectionArray p) (fun _ ↦ 0) := by
    intro v
    simp [directionTotal]
  let v := directionPoint p x
  have hav : directionAverage b v ≤ c := by
    apply (div_le_iff₀ (directionTotal_pos_point x)).mpr
    unfold directionTotal
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)
  rw [directionSlice_regression,directionSlice_regression,h0.density,hs.density,← mul_assoc]
  refine mul_le_mul' ?_ ?_
  · have hz : directionAverage (fun _ ↦ 0) v = 0 := by simp [directionAverage]
    have he : 1 ≤ Real.exp (c*(W:ℝ)) * Real.exp (-(W:ℝ)*directionAverage b v) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left hav (Nat.cast_nonneg W : 0 ≤ (W:ℝ))]
    unfold v at he hz
    rw [directionTilt,directionTilt,hz,mul_zero,Real.exp_zero,mul_one,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _),mul_left_comm]
    apply ENNReal.ofReal_le_ofReal
    have h := (directionChartMass_mem x).1
    exact le_mul_of_one_le_right (by positivity) he
  · simpa only [add_zero] using directionTangent_det_mean_le_shift M x

/-- Domination of the centered law for every measurable test of the
affine representative of the null line, with any energy upper bound. -/
theorem DirectionSpectrum.short_comparison_of_bound (hs : DirectionSpectrum W M b)
    {c : ℝ} (hb : ∀ j, b j ≤ c) {F : (J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ Z, F (directionNull Z) ∂directionArrayLaw p) ≤
      ENNReal.ofReal (Real.exp (c * (W:ℝ))) *
        ∫⁻ Z, F (directionNull (Z+M)) ∂directionArrayLaw p := by
  let g (x : RowOffPin p → ℂ) := F (directionPoint p x)
  have hg : Measurable g := hF.comp (continuous_directionPoint p).measurable
  have he := directionOffset_integral (0 : DirectionArray p) hg
  simp only [add_zero] at he
  change (∫⁻ Z, g (directionOffset Z) ∂directionArrayLaw p) ≤
    ENNReal.ofReal (Real.exp (c * (W:ℝ))) * ∫⁻ Z, g (directionOffset (Z+M)) ∂directionArrayLaw p
  rw [he,directionOffset_integral M hg,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_left (hs.short_slice hb x) _

theorem DirectionSpectrum.short_comparison (hs : DirectionSpectrum W M b)
    (hb : ∀ j, b j ≤ 3) {F : (J → ℂ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ Z, F (directionNull Z) ∂directionArrayLaw p) ≤
      ENNReal.ofReal (Real.exp (3 * (W:ℝ))) *
        ∫⁻ Z, F (directionNull (Z+M)) ∂directionArrayLaw p :=
  hs.short_comparison_of_bound hb hF

end NHBandPoisson
