module

public import NHBandPoisson.GaussianDirection
public import NHBandPoisson.GaussianUnitary
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Completing a given direction to a unitary basis and testing Gaussian projections. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal ComplexConjugate Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A prescribed unit vector can serve as a row of a unitary, after conjugation. -/
theorem exists_unitary_row (j : I) (v : I → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ∃ U : Matrix I I ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ ∀ i, U j i = conj (v i) := by
  let w : EuclideanSpace ℂ I := WithLp.toLp 2 v
  have hw : ‖w‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    change √(∑ i, ‖v i‖ ^ 2) = 1
    rw [hv, Real.sqrt_one]
  have ho : Orthonormal ℂ (({j} : Set I).domRestrict (fun _ ↦ w)) := by
    rw [orthonormal_iff_ite]
    intro a b
    have h : a = b := Subtype.ext (a.property.trans b.property.symm)
    subst b
    simp [Set.domRestrict, inner_self_eq_norm_sq_to_K, hw]
  obtain ⟨B, hB⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := I))
  let E := EuclideanSpace.basisFun I ℂ
  let A := E.toBasis.toMatrix B
  refine ⟨Aᴴ, ?_, ?_, ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using E.toMatrix_orthonormalBasis_conjTranspose_mul_self B
  · simpa only [Matrix.conjTranspose_conjTranspose] using E.toMatrix_orthonormalBasis_self_mul_conjTranspose B
  · intro i
    change conj (A i j) = conj (v i)
    congr 1
    change E.toBasis.repr (B j) i = v i
    rw [hB j (Set.mem_singleton _)]
    rfl

/-- Squared Euclidean length of an ordinary complex coordinate vector. -/
noncomputable def directionLengthSq (x : I → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

omit [DecidableEq I] in
theorem continuous_directionLengthSq : Continuous (directionLengthSq (I := I)) := by
  unfold directionLengthSq
  fun_prop

omit [DecidableEq I] in
theorem directionLengthSq_nonneg (x : I → ℂ) : 0 ≤ directionLengthSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

omit [DecidableEq I] in
theorem directionLengthSq_eq_zero_iff (x : I → ℂ) : directionLengthSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖x i‖)).mp h
    ext i
    exact norm_eq_zero.mp ((sq_eq_zero_iff).1 (hh i (Finset.mem_univ i)))
  · rintro rfl
    simp [directionLengthSq]

/-- Complex inner product in coordinates, conjugate-linear in the first vector. -/
noncomputable def directionInner (x v : I → ℂ) : ℂ := ∑ i, conj (x i) * v i

omit [DecidableEq I] in
theorem continuous_directionInner :
    Continuous (fun p : (I → ℂ) × (I → ℂ) ↦ directionInner p.1 p.2) := by
  unfold directionInner
  fun_prop

omit [DecidableEq I] in
theorem norm_directionInner_comm (x v : I → ℂ) :
    ‖directionInner x v‖ = ‖directionInner v x‖ := by
  have h : directionInner x v = conj (directionInner v x) := by
    simp only [directionInner, map_sum, map_mul, Complex.conj_conj, mul_comm]
  rw [h, Complex.norm_conj]

/-- Normalize a nonzero vector and complete it to a unitary basis.  The selected
output coordinate gives the original inner product divided by the length. -/
theorem exists_unitary_projection (j : I) (v : I → ℂ) (hv : 0 < directionLengthSq v) :
    ∃ U : Matrix I I ℂ, U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧
      ∀ x, directionLengthSq v * ‖(U *ᵥ x) j‖ ^ 2 = ‖directionInner v x‖ ^ 2 := by
  let normV := Real.sqrt (directionLengthSq v)
  have hn : 0 < normV := Real.sqrt_pos_of_pos hv
  have hs : normV ^ 2 = directionLengthSq v := Real.sq_sqrt hv.le
  let w (i : I) := ((normV : ℂ)⁻¹) * v i
  have hw : ∑ i, ‖w i‖ ^ 2 = 1 := by
    simp only [w, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, mul_pow,
      ← Finset.mul_sum]
    change normV⁻¹ ^ 2 * directionLengthSq v = 1
    rw [← hs, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hn.ne')]
  obtain ⟨U, hU, hU', hrow⟩ := exists_unitary_row j w hw
  refine ⟨U, hU, hU', fun x ↦ ?_⟩
  have he : (U *ᵥ x) j = ((normV : ℂ)⁻¹) * directionInner v x := by
    simp only [Matrix.mulVec, dotProduct, hrow, w, map_mul, map_inv₀, Complex.conj_ofReal,
      directionInner, Finset.mul_sum, mul_assoc]
  rw [he, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, mul_pow, inv_pow,
    ← hs, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hn.ne'), one_mul]

/-- The same coordinate-share law holds for projection onto any fixed nonzero
direction, with its squared length included in the threshold. -/
theorem circularGaussianPi_direction_share {σ : ℝ≥0} {n : ℕ} (j : Fin (n + 1))
    (v : Fin (n + 1) → ℂ) (hv : 0 < directionLengthSq v)
    {h : ℝ} (hσ : 0 < σ) (hh : 0 ≤ h) (hh₁ : h < 1) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ circularGaussian σ))
      {x | h * directionLengthSq x * directionLengthSq v < ‖directionInner x v‖ ^ 2} =
      ENNReal.ofReal ((1 - h) ^ n) := by
  obtain ⟨U, hU, hU', hproj⟩ := exists_unitary_projection j v hv
  let C (x : Fin (n + 1) → ℂ) := U *ᵥ x
  let S : Set (Fin (n + 1) → ℂ) := {x | h * directionLengthSq x < ‖x j‖ ^ 2}
  have hm : Measurable C := (continuous_const.matrix_mulVec continuous_id).measurable
  have hS : MeasurableSet S := by
    apply measurableSet_lt
    · exact (continuous_const.mul continuous_directionLengthSq).measurable
    · fun_prop
  have hpre : C ⁻¹' S =
      {x | h * directionLengthSq x * directionLengthSq v < ‖directionInner x v‖ ^ 2} := by
    ext x
    change h * directionLengthSq (U *ᵥ x) < ‖(U *ᵥ x) j‖ ^ 2 ↔
      h * directionLengthSq x * directionLengthSq v < ‖directionInner x v‖ ^ 2
    rw [show directionLengthSq (U *ᵥ x) = directionLengthSq x from
      sum_norm_sq_mulVec_of_conjTranspose_mul_eq_one U hU' x,
      norm_directionInner_comm x v, ← hproj x, mul_comm (directionLengthSq v), mul_lt_mul_iff_left₀ hv]
  rw [← hpre, ← Measure.map_apply hm hS, map_circularGaussian_pi_mulVec σ U hU]
  exact circularGaussianPi_coordinate_share j hσ hh hh₁

end NHBandPoisson
