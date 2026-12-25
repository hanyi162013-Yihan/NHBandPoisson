module

public import NHBandPoisson.OpenPathBoundaryInterpolatedPrecision
public import NHBandPoisson.InverseRankOneCoerciveBound

/-! Both exact endpoint corrections have uniformly bounded inverse
directions in the sum of absolute coordinates. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

def openBulkInverseL1Bound (q : ℝ) : ℝ :=
  9 / (2 * (1 - q)) + (1 / (1 - q)) * (9 / (1 - q)) ^ 2

theorem sum_abs_openBulkPrecision_inv_mulVec_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ)
    (x : Fin (n + 1) → ℝ) :
    (∑ i, |((quadraticOpenBulkPrecision q n)⁻¹ *ᵥ x) i|) ≤
      openBulkInverseL1Bound q * ∑ i, |x i| := by
  obtain ⟨v, t, he, _, hv, ht⟩ := exists_open_bulk_inverse_boundary_update hq hq' n
  let δ := 1 - q
  let R := flatScorePrecision q (n + 1)
  let z := R⁻¹ *ᵥ x
  have hδ : 0 < δ := sub_pos.mpr hq'
  have hδ₁ : δ ≤ 1 := sub_le_self _ hq
  have hqδ : q ≤ 1 - δ := by unfold δ; linarith
  have hInv : flatScoreLinear q (n + 1) z = x := by
    rw [← flatScorePrecision_mulVec]
    change R *ᵥ (R⁻¹ *ᵥ x) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_flatScorePrecision hq hδ hδ₁ hqδ (n + 1)).isUnit), Matrix.one_mulVec]
  have hR : (∑ i, |z i|) ≤ (9 / (2 * δ)) * ∑ i, |x i| := by
    have h := mul_sum_abs_le_sum_abs_flatScoreLinear hq hδ.le hδ₁ hqδ z
    rw [hInv] at h
    calc
      _ ≤ (∑ i, |x i|) / (2 * δ / 9) := by
        apply (le_div_iff₀ (by positivity)).mpr
        rw [mul_comm]
        exact h
      _ = _ := by field_simp [hδ.ne']
  have hU := (sub_eq_iff_eq_add.mp he)
  change (quadraticOpenBulkPrecision q n)⁻¹ = _ + R⁻¹ at hU
  have hU' : (quadraticOpenBulkPrecision q n)⁻¹ = R⁻¹ + t • Matrix.vecMulVec v v :=
    hU.trans (add_comm _ _)
  rw [hU']
  refine (sum_abs_matrix_add_rank_one_mulVec_le R⁻¹ v x t).trans ?_
  have hZ : 0 ≤ ∑ i, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hV := mul_le_mul ht (pow_le_pow_left₀ hZ hv 2) (sq_nonneg _) (by positivity)
  have hT := mul_le_mul_of_nonneg_right hV hS
  change (∑ i, |z i|) + _ ≤ _
  unfold openBulkInverseL1Bound
  refine (add_le_add hR hT).trans_eq ?_
  unfold δ
  ring

theorem openPathFirstBoundaryPrecision_eq_rank_one (q : ℝ) (n : ℕ) :
    openPathBoundaryInterpolatedPrecision q n 1 0 =
      quadraticOpenBulkPrecision q n +
        ((4 * q - 1) / 12) • Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) := by
  simp [openPathBoundaryInterpolatedPrecision]

theorem openPathFlatPrecision_eq_first_plus_rank_one (q : ℝ) (n : ℕ) :
    openPathFlatPrecision q n = openPathBoundaryInterpolatedPrecision q n 1 0 +
      ((4 * q - 1) / 12) • Matrix.vecMulVec (Pi.single (Fin.last n) 1) (Pi.single (Fin.last n) 1) := by
  rw [openPathFirstBoundaryPrecision_eq_rank_one]
  dsimp only [openPathFlatPrecision]
  rw [smul_add, add_assoc]

def exactBoundaryInverseCoefficientBound (q : ℝ) : ℝ := 3 / (4 * (2 * (1 - q) / 9))

def openFirstBoundaryInverseL1Bound (q : ℝ) : ℝ :=
  openBulkInverseL1Bound q + exactBoundaryInverseCoefficientBound q * (openBulkInverseL1Bound q) ^ 2

theorem exists_openFlatInverseBoundaryUpdates {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    let A := quadraticOpenBulkPrecision q n
    let B := openPathBoundaryInterpolatedPrecision q n 1 0
    let C := openPathFlatPrecision q n
    ∃ (u v : Fin (n + 1) → ℝ) (s t : ℝ),
      B⁻¹ - A⁻¹ = s • Matrix.vecMulVec u u ∧ C⁻¹ - B⁻¹ = t • Matrix.vecMulVec v v ∧
      (∑ i, |u i|) ≤ openBulkInverseL1Bound q ∧
      (∑ i, |v i|) ≤ openFirstBoundaryInverseL1Bound q ∧
      |s| ≤ exactBoundaryInverseCoefficientBound q ∧ |t| ≤ exactBoundaryInverseCoefficientBound q := by
  intro A B C
  let a := 2 * (1 - q) / 9
  let b := (4 * q - 1) / 12
  let j₀ : Fin (n + 1) := 0
  let j₁ := Fin.last n
  let e i := (Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ)
  let u := A⁻¹ *ᵥ (e j₀)
  let v := B⁻¹ *ᵥ (e j₁)
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have ha' : a ≤ 3 := by unfold a; linarith only [hq]
  have hA : A.PosDef := posDef_quadraticOpenBulkPrecision hq hq' n
  have hB : B.PosDef := posDef_openPathBoundaryInterpolatedPrecision hq hq' (by norm_num) le_rfl le_rfl (by norm_num) n
  have hC : C.PosDef := posDef_openPathFlatPrecision hq hq' n
  have he₀ : A = B + (-b) • Matrix.vecMulVec (e j₀) (e j₀) := by
    have h : B = A + b • Matrix.vecMulVec (e j₀) (e j₀) :=
      openPathFirstBoundaryPrecision_eq_rank_one q n
    rw [h, neg_smul]
    abel
  have he₁ : B = C + (-b) • Matrix.vecMulVec (e j₁) (e j₁) := by
    have h : C = B + b • Matrix.vecMulVec (e j₁) (e j₁) :=
      openPathFlatPrecision_eq_first_plus_rank_one q n
    rw [h, neg_smul]
    abel
  have hLoB (x : Fin (n + 1) → ℝ) : a * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (B *ᵥ x) :=
    openPathBoundaryInterpolatedPrecision_coercive hq hq'.le (by norm_num) le_rfl le_rfl (by norm_num) n x
  have hLoC (x : Fin (n + 1) → ℝ) : a * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (C *ᵥ x) :=
    openPathFlatPrecision_quadratic_ge hq hq'.le n x
  have hHiA (x : Fin (n + 1) → ℝ) : x ⬝ᵥ (A *ᵥ x) ≤ 3 * ∑ i, x i ^ 2 := by
    have h := openPathBoundaryInterpolatedPrecision_quadratic_le
      hq hq'.le (s := 0) (t := 0) le_rfl (by norm_num) le_rfl (by norm_num) n x
    simpa only [openPathBoundaryInterpolatedPrecision_zero] using h
  have hHiB (x : Fin (n + 1) → ℝ) : x ⬝ᵥ (B *ᵥ x) ≤ 3 * ∑ i, x i ^ 2 :=
    openPathBoundaryInterpolatedPrecision_quadratic_le hq hq'.le (by norm_num) le_rfl le_rfl (by norm_num) n x
  obtain ⟨s, hs, hsB⟩ := exists_inverse_rank_one_update_bound hA hB (-b) (e j₀) he₀ ha ha' hLoB hHiA
  obtain ⟨t, ht, htB⟩ := exists_inverse_rank_one_update_bound hB hC (-b) (e j₁) he₁ ha ha' hLoC hHiB
  have hQ : |(-b)| * 3 / a ≤ exactBoundaryInverseCoefficientBound q := by
    have hb : |b| ≤ 1 / 4 := by
      unfold b
      apply abs_le.mpr
      constructor <;> linarith only [hq, hq']
    rw [abs_neg]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by norm_num)) ha.le |>.trans_eq ?_
    change (1 / 4 : ℝ) * 3 / a = 3 / (4 * a)
    ring
  have hs' := hsB.trans hQ
  have ht' := htB.trans hQ
  have hOne (i : Fin (n + 1)) : (∑ j, |e i j|) = 1 := by
    simp only [e, Pi.single_apply, apply_ite abs, abs_one, abs_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hu : (∑ i, |u i|) ≤ openBulkInverseL1Bound q := by
    have h := sum_abs_openBulkPrecision_inv_mulVec_le hq hq' n (e j₀)
    rw [hOne, mul_one] at h
    exact h
  refine ⟨u, v, s, t, hs, ht, hu, ?_, hs', ht'⟩
  have hB' : B⁻¹ = A⁻¹ + s • Matrix.vecMulVec u u :=
    (sub_eq_iff_eq_add.mp hs).trans (add_comm _ _)
  change (∑ i, |(B⁻¹ *ᵥ (e j₁)) i|) ≤ _
  rw [hB']
  have h := sum_abs_matrix_add_rank_one_mulVec_le A⁻¹ u (e j₁) s
  rw [hOne, mul_one] at h
  have hR := sum_abs_openBulkPrecision_inv_mulVec_le hq hq' n (e j₁)
  rw [hOne, mul_one] at hR
  have hU : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hPow := pow_le_pow_left₀ hU hu 2
  have hK : 0 ≤ exactBoundaryInverseCoefficientBound q :=
    (abs_nonneg s).trans hs'
  exact h.trans (add_le_add hR (mul_le_mul hs' hPow (sq_nonneg _) hK))

end NHBandPoisson
