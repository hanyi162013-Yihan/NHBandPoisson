module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! An upper quadratic-form bound on a positive precision matrix gives
a lower bound on its inverse, preserved by injective coordinate restriction. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem inverse_quadratic_ge_of_quadratic_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hH : H.PosDef) {C : ℝ} (hC : 0 < C)
    (hUpper : ∀ x, x ⬝ᵥ (H *ᵥ x) ≤ C * ∑ i, x i ^ 2) (x : I → ℝ) :
    (∑ i, x i ^ 2) / C ≤ x ⬝ᵥ (H⁻¹ *ᵥ x) := by
  let z := H⁻¹ *ᵥ x
  let y := C⁻¹ • x
  have hDet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hz : H *ᵥ z = x := by unfold z; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDet, Matrix.one_mulVec]
  have hs : z ⬝ᵥ (H *ᵥ y) = y ⬝ᵥ x := by
    have h := hH.isHermitian.star_dotProduct_mulVec_comm z y
    simpa only [star_trivial, hz] using h
  have hN : 0 ≤ (z - y) ⬝ᵥ (H *ᵥ (z - y)) := by
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (z - y)
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hz, hs, dotProduct_comm z x] at hN
  have hy : y ⬝ᵥ x = C⁻¹ * ∑ i, x i ^ 2 := by
    unfold y dotProduct
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hY : C * (∑ i, y i ^ 2) = C⁻¹ * ∑ i, x i ^ 2 := by
    unfold y
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [← mul_assoc, show C * (C⁻¹) ^ 2 = C⁻¹ by field_simp [hC.ne']]
  have hUpper' := hUpper y
  rw [hY] at hUpper'
  rw [hy] at hN
  change _ ≤ x ⬝ᵥ z
  rw [div_eq_inv_mul]
  linarith only [hN, hUpper']

theorem submatrix_quadratic_ge_of_quadratic_ge {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℝ} {c : ℝ} (hA : ∀ x, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (A *ᵥ x))
    {e : J → I} (he : Function.Injective e) (x : J → ℝ) :
    c * (∑ j, x j ^ 2) ≤ x ⬝ᵥ ((A.submatrix e e) *ᵥ x) := by
  classical
  let y (i : I) := if hi : ∃ j, e j = i then x hi.choose else 0
  have hy (j : J) : y (e j) = x j := by
    have h : ∃ i, e i = e j := ⟨j, rfl⟩
    unfold y
    rw [dite_eq_left h, he h.choose_spec]
  have hOutside (i : I) (hi : i ∉ Finset.univ.image e) : y i = 0 := by
    unfold y
    apply dite_eq_right
    rintro ⟨j, rfl⟩
    exact hi (Finset.mem_image_of_mem e (Finset.mem_univ j))
  have hSum (g : I → ℝ → ℝ) (h0 : ∀ i, g i 0 = 0) :
      (∑ i, g i (y i)) = ∑ j, g (e j) (x j) := by
    calc
      _ = ∑ i ∈ Finset.univ.image e, g i (y i) := (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
        by rw [hOutside i hi, h0]).symm
      _ = _ := by rw [Finset.sum_image he.injOn]; simp only [hy]
  have hS := hSum (fun _ z ↦ z ^ 2) (fun _ ↦ by norm_num)
  have hQ : y ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ ((A.submatrix e e) *ᵥ x) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [hSum (fun i z ↦ z * ∑ k, A i k * y k) (fun _ ↦ zero_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hSum (fun k z ↦ A (e j) k * z) (fun _ ↦ mul_zero _)]
    rfl
  have h := hA y
  rwa [hS, hQ] at h

end NHBandPoisson
