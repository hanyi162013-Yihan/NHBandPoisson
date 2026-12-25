module

public import NHBandPoisson.GaussianRowJointAction
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean norms of the coefficients of a conditioned Gaussian row. -/

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

noncomputable def gaussianRowNorm (a : J → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 a : EuclideanSpace ℂ J)‖

theorem gaussianRowNorm_nonneg (a : J → ℂ) : 0≤gaussianRowNorm a := norm_nonneg _

theorem gaussianRowNorm_sq (a : J → ℂ) : (gaussianRowNorm a)^2 = ∑ j, ‖a j‖^2 := by
  unfold gaussianRowNorm
  rw [EuclideanSpace.norm_eq]
  change (Real.sqrt (∑ j, ‖a j‖^2))^2=_
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_le_gaussianRowNorm (a : J → ℂ) (j : J) : ‖a j‖≤gaussianRowNorm a :=
  PiLp.norm_apply_le (WithLp.toLp 2 a : EuclideanSpace ℂ J) j

theorem abs_gaussianRowNorm_sub_le (a b : J → ℂ) :
    |gaussianRowNorm a-gaussianRowNorm b|≤gaussianRowNorm (a-b) := by
  unfold gaussianRowNorm
  rw [WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

theorem gaussianRowNorm_le_sum_norm (a : J → ℂ) : gaussianRowNorm a≤∑ j, ‖a j‖ := by
  let S := ∑ j, ‖a j‖
  have hS : 0≤S := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  apply (sq_le_sq₀ (gaussianRowNorm_nonneg a) hS).mp
  rw [gaussianRowNorm_sq]
  calc
    _ ≤ ∑ j, ‖a j‖*S := Finset.sum_le_sum fun j _ ↦ by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (fun i _ ↦ norm_nonneg (a i)) (Finset.mem_univ j)) (norm_nonneg _)
    _ = S^2 := by rw [← Finset.sum_mul,pow_two]

theorem one_le_gaussianRowNorm_of_pin (a : J → ℂ) (j : J) (hj : a j=1) : 1≤gaussianRowNorm a := by
  simpa only [hj,norm_one] using norm_le_gaussianRowNorm a j

noncomputable def normalizedRowCoefficients (a : J → ℂ) (j : J) : ℂ := a j/(gaussianRowNorm a:ℂ)

theorem norm_normalizedRowCoefficients_le_one (a : J → ℂ) (ha : 0<gaussianRowNorm a) (j : J) :
    ‖normalizedRowCoefficients a j‖≤1 := by
  rw [normalizedRowCoefficients,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  exact div_le_one_of_le₀ (norm_le_gaussianRowNorm a j) ha.le

theorem norm_normalizedRowCoefficients_sub_le (a b : J → ℂ)
    (ha : 1≤gaussianRowNorm a) (hb : 1≤gaussianRowNorm b) (j : J) :
    ‖normalizedRowCoefficients a j-normalizedRowCoefficients b j‖≤2*gaussianRowNorm (a-b) := by
  let r := gaussianRowNorm a
  let s := gaussianRowNorm b
  let d := gaussianRowNorm (a-b)
  have hr : 0<r := zero_lt_one.trans_le ha
  have hs : 0<s := zero_lt_one.trans_le hb
  have hd : 0≤d := gaussianRowNorm_nonneg _
  have hδ : |s-r|≤d := by rw [abs_sub_comm]; exact abs_gaussianRowNorm_sub_le a b
  have hu : ‖normalizedRowCoefficients b j‖≤1 := norm_normalizedRowCoefficients_le_one b hs j
  have hEq : normalizedRowCoefficients a j-normalizedRowCoefficients b j =
      (a j-b j)/(r:ℂ)+normalizedRowCoefficients b j*((s-r:ℝ):ℂ)/(r:ℂ) := by
    change a j/(r:ℂ)-b j/(s:ℂ) = _
    unfold normalizedRowCoefficients
    change a j/(r:ℂ)-b j/(s:ℂ) = (a j-b j)/(r:ℂ)+b j/(s:ℂ)*((s-r:ℝ):ℂ)/(r:ℂ)
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne',Complex.ofReal_ne_zero.mpr hs.ne']
    ring
  have h₁ : ‖(a j-b j)/(r:ℂ)‖ ≤ d := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact (div_le_div_of_nonneg_right (norm_le_gaussianRowNorm (a-b) j) hr.le).trans (div_le_self hd ha)
  have h₂ : ‖normalizedRowCoefficients b j*((s-r:ℝ):ℂ)/(r:ℂ)‖ ≤ d := by
    rw [norm_div,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr]
    have h := (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans_eq (one_mul |s-r|)
    exact (div_le_div_of_nonneg_right (h.trans hδ) hr.le).trans (div_le_self hd ha)
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul d).symm)

end NHBandPoisson
