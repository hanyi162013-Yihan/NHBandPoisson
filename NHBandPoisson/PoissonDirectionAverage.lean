module

public import NHBandPoisson.PoissonDirectionSigns

/-! Symmetrizing the clipped numerator costs a factor three. Symmetrizing
the cofactor mass alone gives an exact identity. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W m : ℕ}


variable {J : Type*} [Fintype J]

def directionLinear (a v : J → ℂ) := ‖gaussianRowAction a v‖^2 / directionTotal v

def directionDiagonal (a v : J → ℂ) := directionAverage (fun j ↦ ‖a j‖^2) v

theorem directionLinear_nonneg (a v : J → ℂ) : 0≤directionLinear a v := by
  unfold directionLinear directionTotal
  positivity

theorem directionDiagonal_nonneg (a v : J → ℂ) : 0≤directionDiagonal a v := by
  unfold directionDiagonal directionAverage directionTotal
  positivity

@[fun_prop] theorem measurable_directionLinear (a : J → ℂ) : Measurable (directionLinear a) := by
  unfold directionLinear directionTotal gaussianRowAction
  fun_prop

@[fun_prop] theorem measurable_directionDiagonal (a : J → ℂ) : Measurable (directionDiagonal a) :=
  measurable_directionAverage _

variable [DecidableEq J]

private theorem direction_sum_integral {f : (J → ℂ) → ℝ} (hf : Measurable f) (hf' : ∀ x, 0≤f x) :
    (∫⁻ v,ENNReal.ofReal (∑ s : J → Bool,f (directionReflect s v)) ∂directionGaussian J) =
      (Fintype.card (J → Bool):ℝ≥0∞) * ∫⁻ v,ENNReal.ofReal (f v) ∂directionGaussian J := by
  have h (v) : ENNReal.ofReal (∑ s : J → Bool,f (directionReflect s v)) =
      ∑ s : J → Bool, ENNReal.ofReal (f (directionReflect s v)) :=
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hf' _)
  simp_rw [h]
  rw [lintegral_finsetSum (f := fun s v ↦ ENNReal.ofReal (f (directionReflect s v))) _ (fun s _ ↦ (ENNReal.measurable_ofReal.comp hf).comp
    (directionReflect_law s).measurable)]
  have he (s : J → Bool) : (∫⁻ v,ENNReal.ofReal (f (directionReflect s v)) ∂directionGaussian J) =
      ∫⁻ v,ENNReal.ofReal (f v) ∂directionGaussian J :=
    (directionReflect_law s).lintegral_comp (ENNReal.measurable_ofReal.comp hf)
  simp_rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

private theorem direction_sym_le {f g : (J → ℂ) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf' : ∀ x,0≤f x) (hg' : ∀ x,0≤g x)
    (h : ∀ x, (∑ s : J → Bool,f (directionReflect s x)) ≤ ∑ s : J → Bool,g (directionReflect s x)) :
    (∫⁻ v, ENNReal.ofReal (f v) ∂directionGaussian J) ≤
      ∫⁻ v, ENNReal.ofReal (g v) ∂directionGaussian J := by
  apply (ENNReal.mul_le_mul_iff_right (by positivity : (Fintype.card (J → Bool):ℝ≥0∞) ≠ 0)
    (by simp)).mp
  rw [← direction_sum_integral hf hf',← direction_sum_integral hg hg']
  exact lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (h x)

theorem direction_sign_linear (a v : J → ℂ) :
    (∑ s : J → Bool,directionLinear a (directionReflect s v)) =
      (Fintype.card (J → Bool):ℝ)*directionDiagonal a v := by
  unfold directionLinear directionDiagonal directionAverage
  simp_rw [directionReflect_total,← Finset.sum_div]
  rw [← mul_div_assoc]
  congr 1
  simpa only [directionReflect,gaussianRowAction,norm_mul,mul_pow,mul_assoc] using
    directionSign_second (fun i ↦ a i*v i)

theorem direction_sign_product (a d v : J → ℂ) :
    (∑ s : J → Bool,directionLinear a (directionReflect s v)*directionLinear d (directionReflect s v)) ≤
      3*(Fintype.card (J → Bool):ℝ)*directionDiagonal a v*directionDiagonal d v := by
  unfold directionLinear directionDiagonal directionAverage
  simp_rw [directionReflect_total,div_mul_div_comm,← Finset.sum_div]
  rw [← mul_div_assoc (3*(Fintype.card (J → Bool):ℝ)),div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by unfold directionTotal; positivity)
  simpa only [directionReflect,gaussianRowAction,norm_mul,mul_pow,mul_assoc] using
    directionSign_pair (fun i ↦ a i*v i) (fun i ↦ d i*v i)

theorem direction_diagonal_mass (b : J → ℝ) (d : J → ℂ) :
    (∫⁻ v, ENNReal.ofReal (directionTilt W b v*directionDiagonal d v) ∂directionGaussian J) ≤
      ∫⁻ v, ENNReal.ofReal (directionTilt W b v*directionLinear d v) ∂directionGaussian J := by
  refine direction_sym_le (by fun_prop) (by fun_prop)
    (fun v ↦ mul_nonneg (Real.exp_nonneg _) (directionDiagonal_nonneg d v))
    (fun v ↦ mul_nonneg (Real.exp_nonneg _) (directionLinear_nonneg d v)) ?_
  intro v
  have hd (s) : directionDiagonal d (directionReflect s v)=directionDiagonal d v :=
    directionReflect_average s v _
  simp only [directionTilt,directionReflect_average,hd,← Finset.mul_sum,direction_sign_linear,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,le_refl]

def directionClip (W : ℕ) (c : ℝ) (b : J → ℝ) (v : J → ℂ) : ℝ :=
  if directionAverage b v ≤ 1-c then W*directionTilt W b v else 0

omit [DecidableEq J] in
@[fun_prop] theorem measurable_directionClip (c : ℝ) (b : J → ℝ) :
    Measurable (directionClip W c b) :=
  Measurable.ite (measurableSet_le (measurable_directionAverage b) measurable_const)
    (measurable_const.mul (measurable_directionTilt b)) measurable_const

omit [DecidableEq J] in
theorem directionClip_nonneg (W : ℕ) (c : ℝ) (b : J → ℝ) (v : J → ℂ) :
    0≤directionClip W c b v := by
  unfold directionClip directionTilt
  split <;> positivity

theorem direction_clipped_diagonal (b : J → ℝ) (a d : J → ℂ) (c : ℝ) :
    (∫⁻ v, ENNReal.ofReal (directionClip W c b v*(directionLinear a v*directionLinear d v))
      ∂directionGaussian J) ≤
      ∫⁻ v, ENNReal.ofReal (directionClip W c b v*(3*directionDiagonal a v*directionDiagonal d v))
        ∂directionGaussian J := by
  refine direction_sym_le (by fun_prop) (by fun_prop)
    (fun v ↦ mul_nonneg (directionClip_nonneg _ _ _ _)
      (mul_nonneg (directionLinear_nonneg _ _) (directionLinear_nonneg _ _)))
    (fun v ↦ mul_nonneg (directionClip_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg (by norm_num) (directionDiagonal_nonneg _ _)) (directionDiagonal_nonneg _ _))) ?_
  intro v
  have hd (x : J → ℂ) (s) : directionDiagonal x (directionReflect s v)=directionDiagonal x v :=
    directionReflect_average s v _
  have h (s) : directionClip W c b (directionReflect s v)=directionClip W c b v := by
    simp only [directionClip,directionTilt,directionReflect_average]
  simp only [h,hd,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (directionClip_nonneg _ _ _ _)
  exact (direction_sign_product a d v).trans_eq (by ring)

end NHBandPoisson

