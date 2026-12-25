module

public import NHBandPoisson.QuadraticRingGaussianInnovation

/-! The cyclic Gaussian factor and its transpose both have uniform
absolute-sum bounds. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem sum_abs_cyclicInnovationMatrix_conjTranspose_inverse_le {ρ : ℝ} (hρ : |ρ| < 1)
    {ℓ : ℕ} (v : Fin ℓ → ℝ) :
    (∑ i, |(((cyclicInnovationMatrix ρ ℓ)ᴴ)⁻¹ *ᵥ v) i|) ≤ (∑ i, |v i|) / (1 - |ρ|) := by
  let A := (cyclicInnovationMatrix ρ ℓ)ᴴ
  let x := A⁻¹ *ᵥ v
  have hUnit : IsUnit A := (isUnit_cyclicInnovationMatrix hρ ℓ).star
  have hAv : A *ᵥ x = v := by unfold x; rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hUnit), Matrix.one_mulVec]
  have h (i : Fin ℓ) : |x i| ≤ |(A *ᵥ x) i| + |ρ| * |x (finRotate ℓ i)| := by
    unfold A
    rw [cyclicInnovationMatrix_conjTranspose_mulVec]
    have h' := abs_add_le (x i - ρ * x (finRotate ℓ i)) (ρ * x (finRotate ℓ i))
    rwa [sub_add_cancel, abs_mul] at h'
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Equiv.sum_comp (finRotate ℓ) (fun i ↦ |x i|), hAv] at hSum
  change (∑ i, |x i|) ≤ (∑ i, |v i|) / (1 - |ρ|)
  apply (le_div_iff₀ (sub_pos.mpr hρ)).mpr
  linarith only [hSum]

theorem exists_flatScorePrecision_inverse_innovation_of_bulk {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ K > (0 : ℝ), ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 - δ → ∀ ℓ : ℕ, ∃ A : Matrix (Fin ℓ) (Fin ℓ) ℝ,
      A * Aᵀ = (flatScorePrecision q ℓ)⁻¹ ∧
      (∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|) ∧
      (∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|) := by
  refine ⟨6 / δ, by positivity, ?_⟩
  intro q hq hBulk ℓ
  obtain ⟨κ, ρ, hκ, hρ, hd, hb⟩ := exists_flatScore_cyclicFactor_parameters hq hδ hδ' hBulk
  have hκp : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 9).trans_le hκ
  have hρ' : |ρ| < 1 := by linarith only [hρ, hδ]
  let a := (Real.sqrt κ)⁻¹
  let K := a / (1 - |ρ|)
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hκp)
  have hK : K ≤ 6 / δ := by
    have hs : (1 : ℝ) / 3 ≤ Real.sqrt κ := by
      rw [← Real.sqrt_sq (by norm_num : 0 ≤ (1 : ℝ) / 3)]
      exact Real.sqrt_le_sqrt (by norm_num at hκ ⊢; exact hκ)
    have hA : a ≤ 3 := by
      have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 3) hs
      simpa only [a, inv_div, div_one] using h
    have hDen : (1 - |ρ|)⁻¹ ≤ 2 / δ := by
      have h := inv_anti₀ (by positivity : 0 < δ / 2) (show δ / 2 ≤ 1 - |ρ| by linarith only [hρ])
      simpa only [inv_div] using h
    unfold K
    rw [div_eq_mul_inv]
    exact (mul_le_mul hA hDen (inv_nonneg.mpr (sub_nonneg.mpr hρ'.le)) (by norm_num)).trans_eq (by ring)
  let B := cyclicInnovationMatrix ρ ℓ
  let A := cyclicGaussianInnovationMatrix κ ρ 1 ℓ
  have hA : A = a • B⁻¹ := by unfold A a B cyclicGaussianInnovationMatrix; rw [one_mul]
  have hAT : Aᵀ = a • Bᴴ⁻¹ := by
    change Aᴴ = _
    rw [hA, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_nonsing_inv]
  have hCov : A * Aᵀ = (flatScorePrecision q ℓ)⁻¹ := by
    change A * Aᴴ = _
    have h := cyclicGaussianInnovationMatrix_covariance hκp (W := 1) zero_lt_one hρ' hd hb ℓ
    simpa only [inv_one, one_smul] using h
  refine ⟨A, hCov, ?_, ?_⟩
  · intro x
    rw [hA, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha, ← Finset.mul_sum]
    exact ((mul_le_mul_of_nonneg_left (sum_abs_cyclicInnovationMatrix_inverse_le hρ' x) ha.le).trans_eq
      (by unfold K; ring)).trans (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  · intro x
    rw [hAT, Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ha, ← Finset.mul_sum]
    exact ((mul_le_mul_of_nonneg_left (sum_abs_cyclicInnovationMatrix_conjTranspose_inverse_le hρ' x) ha.le).trans_eq
      (by unfold K; ring)).trans (mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

theorem exists_flatScorePrecision_inverse_innovation {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    ∃ K > (0 : ℝ), ∀ ℓ : ℕ, ∃ A : Matrix (Fin ℓ) (Fin ℓ) ℝ,
      A * Aᵀ = (flatScorePrecision q ℓ)⁻¹ ∧
      (∀ x, (∑ i, |(A *ᵥ x) i|) ≤ K * ∑ i, |x i|) ∧
      (∀ x, (∑ i, |(Aᵀ *ᵥ x) i|) ≤ K * ∑ i, |x i|) := by
  obtain ⟨K, hK, h⟩ := exists_flatScorePrecision_inverse_innovation_of_bulk
    (sub_pos.mpr hq') (sub_le_self 1 hq)
  exact ⟨K, hK, h hq (by ring_nf; exact le_rfl)⟩

end NHBandPoisson
