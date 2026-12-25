module

public import NHBandPoisson.AmplitudeSiteForm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A local bond covariance is a diagonal plus a signed rank-one term. -/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The bond covariance corresponding to weights `p` and orientation `s`. -/
noncomputable def bondLocalMoment (p : I → ℝ) (s : I → ℂ) (t : ℝ) : Matrix I I ℂ :=
  let v (i : I) := s i * (p i : ℂ)
  Matrix.diagonal (fun j ↦ (p j : ℂ)) + (t - 1) • Matrix.vecMulVec v (star v)

omit [Fintype I] in
/-- Restricting to any subset of the bonds restricts their weights and signs. -/
theorem bondLocalMoment_submatrix {J : Type*} [DecidableEq J] (f : J → I) (hf : Function.Injective f)
    (p : I → ℝ) (s : I → ℂ) (t : ℝ) :
    (bondLocalMoment p s t).submatrix f f = bondLocalMoment (p ∘ f) (s ∘ f) t := by
  ext i j
  simp only [bondLocalMoment, Matrix.submatrix_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, hf.eq_iff, Function.comp_apply, Pi.star_apply]

/-- The local determinant in Appendix C.4, allowing any finite set of bonds
and arbitrary complex orientation factors of modulus one. -/
theorem det_bondLocalMoment (p : I → ℝ) (s : I → ℂ) (hs : ∀ i, ‖s i‖ = 1) (t : ℝ) :
    (bondLocalMoment p s t).det = ((∏ i, p i) * (1 + (t - 1) * ∑ i, p i) : ℝ) := by
  let v (i : I) := s i * (p i : ℂ)
  let u (i : I) := ((t - 1 : ℝ) : ℂ) * s i
  let D := Matrix.diagonal (fun i ↦ (p i : ℂ))
  have hM : bondLocalMoment p s t =
      D * (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit (star v)) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.vecMulVec_eq]
    ext i j
    simp only [bondLocalMoment, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      D, Matrix.diagonal_mul, v, u, Complex.real_smul]
    ring
  rw [hM, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [D, Matrix.det_diagonal]
  have hsum : star v ⬝ᵥ u = (((t - 1) * ∑ i, p i : ℝ) : ℂ) := by
    simp only [dotProduct, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [v, u, Pi.star_apply, Complex.star_def, map_mul, Complex.conj_ofReal]
    have hunit : s i * conj (s i) = 1 := by simp [Complex.mul_conj', hs]
    calc
      _ = ((t - 1 : ℝ) : ℂ) * (p i : ℂ) * (s i * conj (s i)) := by ring
      _ = _ := by rw [hunit, mul_one]
  rw [hsum]
  push_cast
  rfl

/-- The exact quadratic value of the local covariance. -/
theorem quadratic_bondLocalMoment (p : I → ℝ) (s : I → ℂ) (t : ℝ) (x : I → ℂ) :
    star x ⬝ᵥ (bondLocalMoment p s t *ᵥ x) =
      ((∑ i, p i * ‖x i‖ ^ 2) + (t - 1) * ‖amplitudeMean p (fun i ↦ conj (x i) * s i)‖ ^ 2 : ℝ) := by
  have h : star x ⬝ᵥ (fun i ↦ s i * (p i : ℂ)) =
      amplitudeMean p (fun i ↦ conj (x i) * s i) := by
    simp only [dotProduct, amplitudeMean, Pi.star_apply, Complex.star_def]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [bondLocalMoment, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    quadratic_diagonal_real, quadratic_vecMulVec_star, h, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_mul]

private theorem bondLocalMoment_isHermitian (p : I → ℝ) (s : I → ℂ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) : (bondLocalMoment p s t).IsHermitian := by
  let v (i : I) := s i * (p i : ℂ)
  unfold bondLocalMoment
  exact (Matrix.PosSemidef.diagonal (fun i ↦ Complex.zero_le_real.mpr (hp i))).isHermitian.add
    ((Matrix.posSemidef_vecMulVec_self_star v).isHermitian.smul (k := t - 1) (by simp [IsSelfAdjoint]))

/-- The own-block share controls the lower covariance bound, and the mean
contribution increases the upper bound by at most its coefficient. -/
theorem bondLocalMoment_diagonal_bounds (p : I → ℝ) (s : I → ℂ) (t p₀ : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, ‖s i‖ = 1) (ht : 0 ≤ t) (hp₀ : 0 ≤ p₀)
    (hsum : (∑ i, p i) ≤ 1 - p₀) :
    (bondLocalMoment p s t - Matrix.diagonal (fun i ↦ ((p₀ * p i : ℝ) : ℂ))).PosSemidef ∧
      (Matrix.diagonal (fun i ↦ (((1 + t) * p i : ℝ) : ℂ)) - bondLocalMoment p s t).PosSemidef := by
  have hbounds (x : I → ℂ) :
      let D : ℝ := ∑ i, p i * ‖x i‖ ^ 2
      let M : ℝ := ‖amplitudeMean p (fun i ↦ conj (x i) * s i)‖ ^ 2
      p₀ * D ≤ D + (t - 1) * M ∧ D + (t - 1) * M ≤ (1 + t) * D := by
    dsimp only
    let D : ℝ := ∑ i, p i * ‖x i‖ ^ 2
    let M : ℝ := ‖amplitudeMean p (fun i ↦ conj (x i) * s i)‖ ^ 2
    change p₀ * D ≤ D + (t - 1) * M ∧ D + (t - 1) * M ≤ (1 + t) * D
    have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) (sq_nonneg _)
    have hM : 0 ≤ M := sq_nonneg _
    have hm : M ≤ (∑ i, p i) * D := by
      simpa only [D, M, amplitudeMean, norm_mul, Complex.norm_conj, hs, mul_one] using
        norm_amplitudeMean_sq_le p (fun i ↦ conj (x i) * s i) hp Finset.univ
    have hlow := hm.trans (mul_le_mul_of_nonneg_right hsum hD)
    have hmd : M ≤ D := by
      calc
        _ ≤ (1 - p₀) * D := hlow
        _ ≤ D := mul_le_of_le_one_left hD (by linarith only [hp₀])
    have htm := mul_le_mul_of_nonneg_left hmd ht
    constructor
    · nlinarith only [hlow, mul_nonneg ht hM]
    · nlinarith only [htm, hM]
  have hH := bondLocalMoment_isHermitian p s t hp
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hH.sub
      (Matrix.PosSemidef.diagonal (fun i ↦ Complex.zero_le_real.mpr (mul_nonneg hp₀ (hp i)))).isHermitian) ?_
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, quadratic_bondLocalMoment, quadratic_diagonal_real, ← Complex.ofReal_sub]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hbounds x).1)
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.PosSemidef.diagonal (fun i ↦ Complex.zero_le_real.mpr
        (mul_nonneg (by linarith only [ht]) (hp i)))).isHermitian.sub hH) ?_
    intro x
    rw [Matrix.sub_mulVec, dotProduct_sub, quadratic_bondLocalMoment, quadratic_diagonal_real, ← Complex.ofReal_sub]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hbounds x).2)

theorem bondLocalMoment_posSemidef (p : I → ℝ) (s : I → ℂ) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ i, ‖s i‖ = 1) (ht : 0 ≤ t) (hsum : ∑ i, p i ≤ 1) :
    (bondLocalMoment p s t).PosSemidef := by
  simpa using (bondLocalMoment_diagonal_bounds p s t 0 hp hs ht le_rfl (by simpa using hsum)).1

end NHBandPoisson
