module

public import PeriodicBands.RegularizedEntryGradient
public import PeriodicBands.RealEntryLaw
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Uniform single-entry resampling for the actual regularized determinant -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem regularizedLogDet_single_entry_lipschitz [Nonempty ι]
    (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) (i j : ι) (s t : ℝ) :
    |EllipticLaw.regularizedLogDet (A + t • Matrix.single i j 1) η -
      EllipticLaw.regularizedLogDet (A + s • Matrix.single i j 1) η| ≤
        |t - s| / (2 * η * Fintype.card ι) := by
  let E : Matrix ι ι ℂ := Matrix.single i j 1
  let f := fun t : ℝ => EllipticLaw.regularizedLogDet (A + t • E) η
  let f' := fun t : ℝ => fderiv ℝ (fun B : Matrix ι ι ℂ => EllipticLaw.regularizedLogDet B η) (A + t • E) E
  have hD (t : ℝ) : HasDerivAt f (f' t) t := by
    have hPath : HasDerivAt (fun u : ℝ => A + u • E) E t := by
      simpa only [one_smul, id_eq] using! ((hasDerivAt_id t).smul_const E).const_add A
    exact ((EllipticLaw.contDiff_regularizedLogDet (ι := ι) 1 hη).differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t hPath
  have hBound (t : ℝ) : ‖deriv f t‖ ≤ 1 / (2 * η * Fintype.card ι) := by
    rw [(hD t).deriv]
    exact regularizedLogDet_single_entry_derivative_bound (A + t • E) hη i j
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun t _ => (hD t).differentiableAt) (fun t _ => hBound t)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)) (Set.mem_univ s) (Set.mem_univ t)
  simpa only [f, E, Real.norm_eq_abs, one_div_mul_eq_div] using h

def varianceProfileMatrix (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) (x : ι × ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => ((Real.sqrt (S i j) * x (i, j) : ℝ) : ℂ) + D i j

theorem varianceProfileMatrix_measurable (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) :
    Measurable (varianceProfileMatrix S D) := by
  have h : Continuous (varianceProfileMatrix S D) := by unfold varianceProfileMatrix; fun_prop
  exact h.measurable

theorem varianceProfileMatrix_update (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (x : ι × ι → ℝ) (i j : ι) (y : ℝ) :
    varianceProfileMatrix S D (Function.update x (i, j) y) =
      varianceProfileMatrix S D x + (Real.sqrt (S i j) * (y - x (i, j))) • Matrix.single i j 1 := by
  ext k l
  by_cases hk : k = i
  · subst k
    by_cases hl : l = j
    · subst l
      simp only [varianceProfileMatrix, Function.update_self, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, and_self, ite_true, Complex.real_smul, mul_one]
      push_cast
      ring
    · simp [varianceProfileMatrix, Function.update_of_ne (show (i, l) ≠ (i, j) by simpa), Matrix.single_apply, hl, Ne.symm hl]
  · simp [varianceProfileMatrix, Function.update_of_ne (show (k, l) ≠ (i, j) by intro h; exact hk (Prod.mk.inj h).1), Matrix.single_apply, hk, Ne.symm hk]

theorem regularized_profile_coordinate_resampling [Nonempty ι]
    (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (x : ι × ι → ℝ) (i j : ι) (y : ℝ) :
    |EllipticLaw.regularizedLogDet (varianceProfileMatrix S D (Function.update x (i, j) y)) η -
      EllipticLaw.regularizedLogDet (varianceProfileMatrix S D x) η| ≤
        (Real.sqrt (S i j) / (2 * η * Fintype.card ι)) * |y - x (i, j)| := by
  rw [varianceProfileMatrix_update]
  have h := regularizedLogDet_single_entry_lipschitz (varianceProfileMatrix S D x) hη i j 0
    (Real.sqrt (S i j) * (y - x (i, j)))
  simp only [zero_smul, add_zero, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  convert h using 1 <;> ring

end PeriodicBands
