module

public import NHBandPoisson.CrossoverDefectLinearTilt

/-! Uniform covariance for the completed Gaussian after the
small reduction of precision used for the linear weights. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

private theorem inverse_quadratic_le_of_quadratic_ge {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {a : ℝ} (ha : 0 < a)
    (hLower : ∀ x, a * (∑ i, (x i)^2) ≤ x ⬝ᵥ A *ᵥ x) (x : I → ℝ) :
    x ⬝ᵥ A⁻¹ *ᵥ x ≤ a⁻¹ * ∑ i, (x i)^2 := by
  let z := A⁻¹ *ᵥ x
  have hUnit : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hAz : A *ᵥ z = x := by
    rw [show z = A⁻¹ *ᵥ x from rfl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hUnit, Matrix.one_mulVec]
  have hQ := hLower z
  rw [hAz, dotProduct_comm z x] at hQ
  have hS : 0 ≤ ∑ i, a*(z i-a⁻¹*x i)^2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ha.le (sq_nonneg _)
  have he (i : I) : a*(z i-a⁻¹*x i)^2 = (a*(z i)^2+a⁻¹*(x i)^2)-2*(x i*z i) := by
    field_simp
    ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hS
  change 0 ≤ a*(∑ i, (z i)^2)+a⁻¹*(∑ i, (x i)^2)-2*(x ⬝ᵥ z) at hS
  change x ⬝ᵥ z ≤ _
  linarith only [hS, hQ]

/-- The inverse of a precision with floor `a` has covariance
operator bound `a⁻¹`, including after a positive scalar rescaling. -/
theorem posSemidef_crossoverGaussian_scaled_inv_le {I : Type*} [Fintype I] [DecidableEq I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    (hLower : ∀ x, a * (∑ i, (x i)^2) ≤ x ⬝ᵥ A *ᵥ x) :
    ((s*a⁻¹) • (1 : Matrix I I ℝ) - s • A⁻¹).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.isHermitian_iff_isSymm.mpr
    change ((s*a⁻¹) • (1 : Matrix I I ℝ) - s • A⁻¹)ᵀ = _
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      show (A⁻¹)ᵀ = A⁻¹ from Matrix.isHermitian_iff_isSymm.mp hA.inv.isHermitian]
  · intro x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
    have hx : x ⬝ᵥ x = ∑ i, (x i)^2 := by simp only [dotProduct,pow_two]
    rw [hx]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (inverse_quadratic_le_of_quadratic_ge hA ha hLower x) hs)

theorem crossoverDefectPrecision_shifted_covariance_bounds {n : ℕ} {q c δ W d : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1-δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hW : 0 < W)
    (hd : d ≤ min (δ/9) c / 2) (D : Finset (Fin n)) :
    let a := min (δ/9) c
    let A := crossoverDefectPrecision q c D-d • 1
    let S := (2*W)⁻¹ • A⁻¹
    S.PosDef ∧ ((a*W)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)-S).PosSemidef := by
  intro a A S
  have ha : 0 < a := lt_min (by positivity) hc
  have hA (x : Fin n → ℝ) : a/2*(∑ i, (x i)^2) ≤ x ⬝ᵥ A *ᵥ x := by
    have h := (crossoverDefectPrecision_form_bounds hq hδ hδ₁ hbulk hc₁ D x).1
    have hD := mul_le_mul_of_nonneg_right hd
      (Finset.sum_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦ sq_nonneg (x i))
    have hDot : x ⬝ᵥ x = ∑ i, (x i)^2 := by simp only [dotProduct,pow_two]
    unfold A
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, hDot]
    change a*(∑ i, (x i)^2) ≤ _ at h
    nlinarith only [h,hD]
  have hP : A.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_,fun x hx ↦ ?_⟩
    · apply Matrix.isHermitian_iff_isSymm.mpr
      change Aᵀ = A
      simp only [A, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        show (crossoverDefectPrecision q c D)ᵀ = crossoverDefectPrecision q c D from
          Matrix.isHermitian_iff_isSymm.mp (isHermitian_crossoverDefectPrecision q c D)]
    · have hx' : 0 < ∑ i, (x i)^2 := by
        by_contra! h
        apply hx
        funext i
        have hi := (Finset.single_le_sum (f := fun j ↦ (x j)^2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans h
        change x i = 0
        nlinarith only [hi]
      exact (mul_pos (half_pos ha) hx').trans_le (hA x)
  refine ⟨hP.inv.smul (by positivity),?_⟩
  have h := posSemidef_crossoverGaussian_scaled_inv_le hP (half_pos ha) (s := (2*W)⁻¹)
    (by positivity) hA
  have hRatio : (2*W)⁻¹*(a/2)⁻¹ = (a*W)⁻¹ := by field_simp
  rw [hRatio] at h
  exact h

end NHBandPoisson
