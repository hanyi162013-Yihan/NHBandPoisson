module

public import NHBandPoisson.OpenPathFlatPrecision

/-! The exact boundary Hessian changes the endpoint quadratic variance
by a uniformly bounded amount before division by the width. -/

@[expose] public noncomputable section

open scoped BigOperators Matrix

namespace NHBandPoisson

theorem inverse_quadratic_le_of_coercive {I : Type*} [Fintype I] [DecidableEq I]
    {H : Matrix I I ℝ} (hH : H.PosDef) {c : ℝ} (hc : 0 < c)
    (hCo : ∀ x, c * (∑ i, x i ^ 2) ≤ x ⬝ᵥ (H *ᵥ x)) (v : I → ℝ) :
    v ⬝ᵥ (H⁻¹ *ᵥ v) ≤ (∑ i, v i ^ 2) / c := by
  let x := H⁻¹ *ᵥ v
  let A := ∑ i, v i ^ 2
  let B := ∑ i, x i ^ 2
  let E := v ⬝ᵥ x
  have hX : H *ᵥ x = v := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit),
      Matrix.one_mulVec]
  have he : c * B ≤ E := by
    have h := hCo x
    rw [hX, dotProduct_comm] at h
    exact h
  have hSq : 0 ≤ A - (2 * c) * E + c ^ 2 * B := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ ↦ sq_nonneg (v i - c * x i))
    have hf (i : I) : (v i - c * x i) ^ 2 = v i ^ 2 - (2 * c) * (v i * x i) + c ^ 2 * x i ^ 2 := by ring
    simpa only [hf, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, A, B, E, dotProduct] using h
  have hb := mul_le_mul_of_nonneg_left he hc.le
  change E ≤ A / c
  apply (le_div_iff₀ hc).mpr
  linarith only [hSq, hb]

/-- The vector marking both endpoint increments. -/
def openPathEndpointIndicator (n : ℕ) : Fin (n + 1) → ℝ :=
  Pi.single 0 1 + Pi.single (Fin.last n) 1

theorem sum_openPathEndpointIndicator (n : ℕ) : (∑ i, openPathEndpointIndicator n i) = 2 := by
  simp only [openPathEndpointIndicator, Pi.add_apply, Pi.single_apply, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  norm_num

theorem sum_sq_openPathEndpointIndicator_le (n : ℕ) : (∑ i, (openPathEndpointIndicator n i) ^ 2) ≤ 4 := by
  let e := openPathEndpointIndicator n
  have h (i : Fin (n + 1)) : 0 ≤ e i ∧ e i ≤ 2 := by
    unfold e openPathEndpointIndicator
    simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> norm_num
  calc
    _ ≤ ∑ i, 2 * e i := Finset.sum_le_sum fun i _ ↦ by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (h i).2 (h i).1
    _ = 4 := by rw [← Finset.mul_sum, sum_openPathEndpointIndicator]; norm_num

theorem openPathFlatPrecision_mulVec_one (q : ℝ) (n : ℕ) :
    openPathFlatPrecision q n *ᵥ (fun _ ↦ 1) =
      (fun _ ↦ 2 * (1 - q) / 3) + ((4 * q - 1) / 12) • openPathEndpointIndicator n := by
  unfold openPathFlatPrecision openPathEndpointIndicator
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
    Matrix.vecMulVec_mulVec, single_one_dotProduct, single_one_dotProduct, quadraticOpenBulkPrecision_mulVec_const]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one]

theorem abs_sum_openPathFlatPrecision_inv_mulVec_one_sub_le {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    let a := 2 * (1 - q) / 3
    let c := 2 * (1 - q) / 9
    let b := (4 * q - 1) / 12
    |(∑ i, ((openPathFlatPrecision q n)⁻¹ *ᵥ (fun _ ↦ 1)) i) - ((n + 1 : ℕ) : ℝ) / a| ≤
      (|b| / a) * (2 / a + (|b| / a) * (4 / c)) := by
  intro a c b
  let H := openPathFlatPrecision q n
  let u : Fin (n + 1) → ℝ := fun _ ↦ 1
  let e := openPathEndpointIndicator n
  let x := H⁻¹ *ᵥ u
  let v := H⁻¹ *ᵥ e
  let M : ℝ := (n + 1 : ℕ)
  have ha : 0 < a := by dsimp [a]; linarith only [hq']
  have hc : 0 < c := by dsimp [c]; linarith only [hq']
  have hH := posDef_openPathFlatPrecision hq hq' n
  have hH' := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  have hsolve : a • x + b • v = u := by
    have h := congrArg (fun w ↦ H⁻¹ *ᵥ w) (openPathFlatPrecision_mulVec_one q n)
    have hu : (fun _ : Fin (n + 1) ↦ 2 * (1 - q) / 3) = a • u := by
      funext i
      simp [a, u]
    rw [hu] at h
    change H⁻¹ *ᵥ (H *ᵥ u) = H⁻¹ *ᵥ (a • u + b • e) at h
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hH', Matrix.one_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at h
    exact h.symm
  have hx (i : Fin (n + 1)) : x i = a⁻¹ - (b / a) * v i := by
    have h := congrFun hsolve i
    change a * x i + b * v i = 1 at h
    field_simp [ha.ne']
    linarith only [h]
  have hSym := Matrix.isHermitian_iff_isSymm.mp hH.inv.isHermitian
  have hV : (∑ i, v i) = e ⬝ᵥ x := by
    have h := hSym.dotProduct_mulVec_comm (x := u) (y := e)
    change u ⬝ᵥ v = e ⬝ᵥ x at h
    simpa only [u, dotProduct, one_mul] using h
  have hE (i : Fin (n + 1)) : x i = a⁻¹ - (b / a) * v i := hx i
  have hS : (∑ i, x i) - M / a = -(b / a) * (∑ i, v i) := by
    simp only [hE, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    change M * a⁻¹ - (b / a) * (∑ i, v i) - M / a = _
    ring
  have hd : e ⬝ᵥ x = 2 / a - (b / a) * (e ⬝ᵥ v) := by
    simp only [dotProduct, hx, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change (∑ i, e i) * a⁻¹ - (∑ i, e i * (b / a * v i)) = _
    rw [sum_openPathEndpointIndicator]
    have heq (i : Fin (n + 1)) : e i * (b / a * v i) = (b / a) * (e i * v i) := by ring
    simp only [heq, ← Finset.mul_sum]
    ring
  have hB₀ : 0 ≤ e ⬝ᵥ v := by
    have h := hH.inv.posSemidef.dotProduct_mulVec_nonneg e
    simpa only [star_trivial] using h
  have hB₁ : e ⬝ᵥ v ≤ 4 / c := by
    have h := inverse_quadratic_le_of_coercive hH hc (openPathFlatPrecision_quadratic_ge hq hq'.le n) e
    exact h.trans (div_le_div_of_nonneg_right (sum_sq_openPathEndpointIndicator_le n) hc.le)
  change |(∑ i, x i) - M / a| ≤ _
  rw [hS, hV, hd, abs_mul, abs_neg, abs_div, abs_of_pos ha]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (abs_nonneg _) ha.le)
  refine (abs_sub (2 / a) ((b / a) * (e ⬝ᵥ v))).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 / a), abs_mul, abs_div, abs_of_pos ha, abs_of_nonneg hB₀]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hB₁ (div_nonneg (abs_nonneg b) ha.le))

end NHBandPoisson
