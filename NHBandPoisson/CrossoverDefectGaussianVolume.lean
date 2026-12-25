module

public import NHBandPoisson.CrossoverDefectPrecision
public import NHBandPoisson.GaussianQuadraticLebesgueVolume

/-! A cyclic precision with defective pairs has a Gaussian volume
comparable to the full cyclic volume, with an exponent proportional
to the number of defects. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped BigOperators ENNReal MatrixOrder RealInnerProductSpace

namespace NHBandPoisson

private theorem det_le_pow_rank_sub_identity {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) {K : ℝ} (hK : 1 ≤ K)
    (hEig : ∀ i, 0 ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ K) :
    A.det ≤ K ^ (A - 1).rank := by
  let U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let eigen := hA.eigenvalues
  have hD : Uᵀ * A * U = Matrix.diagonal eigen :=
    hA.conjStarAlgAut_star_eigenvectorUnitary
  have hU : Uᵀ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hDiff : Matrix.diagonal (fun i ↦ eigen i - 1) = Uᵀ * (A - 1) * U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD, hU, ← Matrix.diagonal_one,
      ← Matrix.diagonal_sub]
  have hRank : (Matrix.diagonal (fun i ↦ eigen i - 1)).rank ≤ (A - 1).rank := by
    rw [hDiff]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  let S := Finset.univ.filter (fun i ↦ eigen i ≠ 1)
  have hCard : S.card ≤ (A - 1).rank := by
    rw [Matrix.rank_diagonal] at hRank
    have he : S.card = Fintype.card {i // eigen i - 1 ≠ 0} := by
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp [S, sub_ne_zero]
    exact he.trans_le hRank
  have hProd : (∏ i ∈ S, eigen i) = ∏ i, eigen i := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  calc
    A.det = ∏ i, eigen i := hA.det_eq_prod_eigenvalues
    _ = ∏ i ∈ S, eigen i := hProd.symm
    _ ≤ ∏ _ ∈ S, K :=
      Finset.prod_le_prod₀ (fun i _ ↦ (hEig i).1) (fun i _ ↦ (hEig i).2)
    _ = K ^ S.card := Finset.prod_const _
    _ ≤ K ^ (A - 1).rank := pow_le_pow_right₀ hK hCard

private theorem realQuadratic_congruence {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (Xᵀ * A * X) *ᵥ x = (X *ᵥ x) ⬝ᵥ A *ᵥ (X *ᵥ x) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    ← Matrix.mulVec_mulVec]
  exact dotProduct_comm _ _

/-- For uniformly coercive precisions, a perturbation changes the volume only
through the rank of its difference. -/
private theorem det_ratio_le_of_quadratic_bounds {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hLower : ∀ x : Fin n → ℝ, a * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ A *ᵥ x)
    (hUpper : ∀ x : Fin n → ℝ, x ⬝ᵥ B *ᵥ x ≤ ∑ i, (x i) ^ 2) :
    B.det / A.det ≤ (a⁻¹) ^ (B - A).rank := by
  let T := CFC.sqrt A
  let X := T⁻¹
  let C := Xᵀ * B * X
  have hT : T.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hTs : Tᵀ = T := Matrix.isHermitian_iff_isSymm.mp hT.isHermitian
  have hTu : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp
    ((CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit)
  have hTT : T * T = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hAX : Xᵀ * A * X = 1 := by
    unfold X
    rw [Matrix.transpose_nonsing_inv, hTs, ← hTT, ← Matrix.mul_assoc T⁻¹ T T,
      Matrix.nonsing_inv_mul _ hTu, Matrix.one_mul, Matrix.mul_nonsing_inv _ hTu]
  have hC : C.IsHermitian := by
    apply Matrix.isHermitian_iff_isSymm.mpr
    change Cᵀ = C
    simp only [C, transpose_mul, transpose_transpose,
      show Bᵀ = B from Matrix.isHermitian_iff_isSymm.mp hB.isHermitian, Matrix.mul_assoc]
  have hRank : (C - 1).rank ≤ (B - A).rank := by
    rw [← hAX, show C - Xᵀ * A * X = Xᵀ * (B - A) * X by
      rw [Matrix.mul_sub, Matrix.sub_mul]]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hDet : C.det = B.det / A.det := by
    have h := congrArg Matrix.det hAX
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    apply (eq_div_iff hA.det_pos.ne').mpr
    unfold C
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    calc
      X.det * B.det * X.det * A.det = B.det * (X.det * A.det * X.det) := by ring
      _ = _ := by rw [h, mul_one]
  have hEig (i : Fin n) : 0 ≤ hC.eigenvalues i ∧ hC.eigenvalues i ≤ a⁻¹ := by
    let v := hC.eigenvectorBasis i
    let x : Fin n → ℝ := v
    let y := X *ᵥ x
    have hv : x ⬝ᵥ x = 1 := by
      have hn : ⟪v, v⟫ = 1 := inner_self_eq_one_of_norm_eq_one (hC.eigenvectorBasis.orthonormal.1 i)
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using hn
    have heigen : hC.eigenvalues i = y ⬝ᵥ B *ᵥ y := by
      simpa only [RCLike.re_to_real, star_trivial, realQuadratic_congruence, C, x, y, v] using hC.eigenvalues_eq i
    have hAy : y ⬝ᵥ A *ᵥ y = 1 := by
      rw [← realQuadratic_congruence A X x, hAX, Matrix.one_mulVec]
      exact hv
    have hSize := hLower y
    rw [hAy] at hSize
    rw [heigen]
    refine ⟨by simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg y,
      (hUpper y).trans ?_⟩
    rw [← one_div, le_div_iff₀ ha, mul_comm]
    exact hSize
  rw [← hDet]
  have hInv : 1 ≤ a⁻¹ := by rw [← one_div, le_div_iff₀ ha, one_mul]; exact ha₁
  exact (det_le_pow_rank_sub_identity hC hInv hEig).trans (pow_le_pow_right₀ hInv hRank)

/-- The ratio between the two completed Gaussian determinants is bounded
in either direction by a fixed constant for each removed coordinate. -/
theorem crossoverDefectPrecision_det_ratios_le {n : ℕ} {q c δ : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (D : Finset (Fin n)) :
    let A := crossoverDefectPrecision q c ∅ (n := n)
    let B := crossoverDefectPrecision q c D
    let K := (min (δ / 9) c)⁻¹
    A.det / B.det ≤ K ^ (3 * D.card) ∧ B.det / A.det ≤ K ^ (3 * D.card) := by
  intro A B K
  let a := min (δ / 9) c
  have ha : 0 < a := lt_min (by positivity) hc
  have ha₁ : a ≤ 1 := (min_le_right _ _).trans hc₁
  have hK : 1 ≤ K := by
    change 1 ≤ a⁻¹
    rwa [← one_div, le_div_iff₀ ha, one_mul]
  have hA := posDef_crossoverDefectPrecision (n := n) hq hδ hδ₁ hbulk hc hc₁ ∅
  have hB := posDef_crossoverDefectPrecision hq hδ hδ₁ hbulk hc hc₁ D
  have hBounds (E : Finset (Fin n)) (x : Fin n → ℝ) :=
    crossoverDefectPrecision_form_bounds hq hδ hδ₁ hbulk hc₁ E x
  have hr : (B - A).rank ≤ 3 * D.card := crossoverDefectPrecision_rank_sub_le q c D
  have hr' : (A - B).rank ≤ 3 * D.card := by
    rw [← neg_sub B A, ← neg_one_smul ℝ (B - A), Matrix.rank_smul_of_mem_nonZeroDivisors]
    · exact hr
    · exact mem_nonZeroDivisors_of_ne_zero (by norm_num)
  exact ⟨(det_ratio_le_of_quadratic_bounds hB hA ha ha₁ (fun x ↦ (hBounds D x).1)
      (fun x ↦ (hBounds ∅ x).2)).trans (pow_le_pow_right₀ hK hr'),
    (det_ratio_le_of_quadratic_bounds hA hB ha ha₁ (fun x ↦ (hBounds ∅ x).1)
      (fun x ↦ (hBounds D x).2)).trans (pow_le_pow_right₀ hK hr)⟩

theorem lintegral_crossoverDefectQuadratic_le {n : ℕ} {q c δ W : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hW : 0 < W) (D : Finset (Fin n)) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ (crossoverDefectPrecision q c D) *ᵥ x)))) ≤
      ENNReal.ofReal (Real.sqrt ((min (δ / 9) c)⁻¹ ^ (3 * D.card))) *
        ∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W * quadraticRingEnergy q x)) := by
  let A := crossoverDefectPrecision q c ∅ (n := n)
  let B := crossoverDefectPrecision q c D
  let K := (min (δ / 9) c)⁻¹ ^ (3 * D.card)
  have hA : A.PosDef := posDef_crossoverDefectPrecision hq hδ hδ₁ hbulk hc hc₁ ∅
  have hB : B.PosDef := posDef_crossoverDefectPrecision hq hδ hδ₁ hbulk hc hc₁ D
  have hK : A.det / B.det ≤ K :=
    (crossoverDefectPrecision_det_ratios_le hq hδ hδ₁ hbulk hc hc₁ D).1
  have hGauss (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.PosDef) :
      (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ M *ᵥ x)))) =
        ENNReal.ofReal ((Real.sqrt M.det)⁻¹ * (Real.sqrt (2 * Real.pi / (2 * W))) ^ n) := by
    have hVolume := lintegral_exp_neg_gaussianQuadratic hM (W := 2 * W) (by positivity)
    rw [Fintype.card_fin] at hVolume
    rw [← hVolume]
    apply lintegral_congr
    intro x
    congr 2
    ring
  simp_rw [← crossoverDefectPrecision_empty_form q c]
  rw [hGauss B hB, hGauss A hA, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := Real.sqrt_le_sqrt hK
  rw [Real.sqrt_div hA.det_pos.le, div_eq_mul_inv] at h
  have hMul := mul_le_mul_of_nonneg_right h (inv_nonneg.mpr (Real.sqrt_nonneg A.det))
  rw [mul_comm (Real.sqrt A.det), mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hA.det_pos).ne', mul_one] at hMul
  exact hMul

end NHBandPoisson
