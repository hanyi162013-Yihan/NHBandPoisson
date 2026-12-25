module

public import NHBandPoisson.CrossoverDefectReducedVolume
public import NHBandPoisson.CrossoverGaussianWeightedVolume

/-! The real-linear determinant envelope costs at most the exponential
of a constant times dimension divided by the square root of width. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem linear_quadratic_weight_le {B s : ℝ} (hs : 0 < s) (hB : 2*B ≤ s) (x : ℝ) :
    B*|x| + B*x^2 ≤ s*x^2+B^2/(2*s) := by
  have h₁ : B*|x| ≤ s*x^2/2+B^2/(2*s) := by
    have h := sq_nonneg (s*|x|-B)
    rw [show (s*|x|-B)^2 = s^2*x^2-2*s*B*|x|+B^2 by rw [← sq_abs x]; ring] at h
    have ha : B*|x| * (2*s) ≤ s^2*x^2+B^2 := by nlinarith only [h]
    refine ((le_div_iff₀ (by positivity : 0 < 2*s)).mpr ha).trans_eq ?_
    field_simp
  have h₂ := mul_le_mul_of_nonneg_right (show B ≤ s/2 by linarith only [hB]) (sq_nonneg x)
  linarith only [h₁,h₂]

theorem lintegral_crossoverGaussian_linearTilt_le {I : Type*} [Fintype I] [DecidableEq I]
    {M : Matrix I I ℝ} (hM : M.PosDef) {W a B : ℝ} (hW : 0 < W) (ha : 0 < a)
    (hLower : ∀ x : I → ℝ, a * (∑ i, (x i)^2) ≤ x ⬝ᵥ M *ᵥ x)
    (hB : 2*B ≤ Real.sqrt W) (hWidth : 2 ≤ a*Real.sqrt W) :
    (∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp
      (-W * (x ⬝ᵥ M *ᵥ x) + ∑ i, (B*|x i|+B*(x i)^2)))) ≤
      ENNReal.ofReal (Real.exp ((B^2/2+a⁻¹)*(Fintype.card I : ℝ)/Real.sqrt W)) *
        ∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp (-W * (x ⬝ᵥ M *ᵥ x))) := by
  let s := Real.sqrt W
  let t := (a*s)⁻¹
  let V := (1-t)*W
  let n := Fintype.card I
  let Z (u : ℝ) := ∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp (-u * (x ⬝ᵥ M *ᵥ x)))
  let z := B^2/(2*s)*n
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have hs₂ : s^2 = W := Real.sq_sqrt hW.le
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by
    unfold t
    rw [← one_div, div_le_iff₀ (mul_pos ha hs)]
    linarith only [hWidth]
  have haV : (W-V)*a = s := by
    unfold V t
    rw [show W - (1 - (a * s)⁻¹) * W = (a*s)⁻¹ * W by ring,
      ← hs₂]
    field_simp
  have hd : 0 ≤ W-V := by unfold V; nlinarith only [mul_nonneg ht hW.le]
  have hPt (x : I → ℝ) :
      -W*(x ⬝ᵥ M *ᵥ x)+∑ i, (B*|x i|+B*(x i)^2) ≤ z-V*(x ⬝ᵥ M *ᵥ x) := by
    have hsum : (∑ i, (B*|x i|+B*(x i)^2)) ≤ s*(∑ i, (x i)^2)+z := by
      refine (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        linear_quadratic_weight_le hs hB (x i)).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      exact congrArg _ (mul_comm _ _)
    have hquad := mul_le_mul_of_nonneg_left (hLower x) hd
    rw [← mul_assoc, haV] at hquad
    calc
      _ ≤ -W*(x ⬝ᵥ M *ᵥ x)+(s*(∑ i, (x i)^2)+z) := add_le_add_right hsum _
      _ ≤ -W*(x ⬝ᵥ M *ᵥ x)+((W-V)*(x ⬝ᵥ M *ᵥ x)+z) :=
        add_le_add_right (add_le_add_left hquad z) _
      _ = _ := by ring
  have hStart : (∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp
      (-W * (x ⬝ᵥ M *ᵥ x) + ∑ i, (B*|x i|+B*(x i)^2)))) ≤
      ENNReal.ofReal (Real.exp z)*Z V := by
    refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hPt x))).trans_eq ?_
    have he (x : I → ℝ) : ENNReal.ofReal (Real.exp (z-V*(x ⬝ᵥ M *ᵥ x))) =
        ENNReal.ofReal (Real.exp z) * ENNReal.ofReal (Real.exp (-V*(x ⬝ᵥ M *ᵥ x))) := by
      rw [sub_eq_add_neg, ← neg_mul, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos z).le]
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hRatio : Z V ≤ ENNReal.ofReal (Real.exp (n*t))*Z W :=
    lintegral_crossoverGaussianQuadratic_rescale_le hM hW ht ht'
  refine hStart.trans ((mul_le_mul' le_rfl hRatio).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 3
  unfold z t s n
  field_simp



theorem sum_crossoverDefect_compl {n : ℕ} (D : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, f i) = (∑ i : {i : Fin n // i ∈ D}, f i.val) + ∑ i : {i : Fin n // i ∉ D}, f i.val := by
  rw [← (Equiv.sumCompl fun i : Fin n ↦ i ∈ D).sum_comp f, Fintype.sum_sum_type]
  rfl

/-- The principal precision on the coordinates retained by the defect cut. -/
def crossoverDefectRetainedPrecision {n : ℕ} (q c : ℝ) (D : Finset (Fin n)) :
    Matrix {i : Fin n // i ∉ D} {i : Fin n // i ∉ D} ℝ :=
  (crossoverDefectPrecision q c D).submatrix Subtype.val Subtype.val

theorem crossoverDefectRetainedPrecision_form {n : ℕ} (q c : ℝ) (D : Finset (Fin n))
    (x : {i : Fin n // i ∉ D} → ℝ) :
    let y := crossoverDefectRetainedVector D x
    x ⬝ᵥ (crossoverDefectRetainedPrecision q c D) *ᵥ x =
      y ⬝ᵥ (crossoverDefectPrecision q c D) *ᵥ y := by
  intro y
  let A := crossoverDefectPrecision q c D
  let M := crossoverDefectRetainedPrecision q c D
  have hy₀ (i : {i : Fin n // i ∈ D}) : y i.val = 0 := by
    simp [y, crossoverDefectRetainedVector, i.property]
  have hy₁ (i : {i : Fin n // i ∉ D}) : y i.val = x i := by
    simp [y,crossoverDefectRetainedVector,i.property]
  have hMv (i : {i : Fin n // i ∉ D}) : (A *ᵥ y) i.val = (M *ᵥ x) i := by
    change (∑ j, A i.val j * y j) = ∑ j, A i.val j.val * x j
    rw [sum_crossoverDefect_compl D (fun j ↦ A i.val j * y j)]
    simp only [hy₀, hy₁, mul_zero, Finset.sum_const_zero, zero_add]
  change (∑ i, x i * (M *ᵥ x) i) = ∑ i, y i * (A *ᵥ y) i
  rw [sum_crossoverDefect_compl D (fun i ↦ y i * (A *ᵥ y) i)]
  simp only [hy₀, hy₁, zero_mul, Finset.sum_const_zero, zero_add, hMv]

theorem lintegral_crossoverDefectReducedLinearTilt_le (n : ℕ) {q c δ W B : ℝ}
    (hq : 0 ≤ q) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hbulk : q ≤ 1 - δ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hW : 0 < W) (D : Finset (Fin (n+1)))
    (hB : 2*B ≤ Real.sqrt W) (hWidth : 2 ≤ min (δ/9) c * Real.sqrt W) :
    let A := crossoverDefectRetainedPrecision q c D
    let b := ENNReal.ofReal (Real.sqrt (Real.pi / W)) ^ D.card
    let a := min (δ / 9) c
    let K := ENNReal.ofReal (Real.sqrt (a⁻¹ ^ (3 * D.card)))
    let R := ENNReal.ofReal (Real.sqrt (3 * Real.pi * ((n+1:ℕ):ℝ) / (W * (1 - q))))
    let N := Fintype.card {i : Fin (n+1) // i ∉ D}
    (∫⁻ x : {i : Fin (n+1) // i ∉ D} → ℝ, ENNReal.ofReal (Real.exp
      (-W * (x ⬝ᵥ A *ᵥ x) + ∑ i, (B*|x i|+B*(x i)^2)))) ≤
      ENNReal.ofReal (Real.exp ((B^2/2+a⁻¹)*(N:ℝ)/Real.sqrt W)) *
        (b⁻¹ * K * R * ∫⁻ y : Fin n → ℝ, ginibreScalarTangentFreeWeight q W y) := by
  intro A b a K R N
  have ha : 0 < a := lt_min (by positivity) hc
  have hA : A.PosDef :=
    (posDef_crossoverDefectPrecision hq hδ hδ₁ hbulk hc hc₁ D).submatrix Subtype.val_injective
  have hLower (x : {i : Fin (n+1) // i ∉ D} → ℝ) :
      a * (∑ i, (x i)^2) ≤ x ⬝ᵥ A *ᵥ x := by
    let y := crossoverDefectRetainedVector D x
    have hsum : (∑ i, (y i)^2) = ∑ i : {i : Fin (n+1) // i ∉ D}, (x i)^2 := by
      rw [sum_crossoverDefect_compl D (fun i ↦ (y i)^2)]
      have h₀ (i : {i : Fin (n+1) // i ∈ D}) : y i.val = 0 := by
        simp [y, crossoverDefectRetainedVector, i.property]
      have h₁ (i : {i : Fin (n+1) // i ∉ D}) : y i.val = x i := by
        simp [y, crossoverDefectRetainedVector, i.property]
      simp only [h₀, h₁, zero_pow (by decide : (2:ℕ) ≠ 0), Finset.sum_const_zero, zero_add]
    rw [← hsum, crossoverDefectRetainedPrecision_form]
    exact (crossoverDefectPrecision_form_bounds hq hδ hδ₁ hbulk hc₁ D y).1
  refine (lintegral_crossoverGaussian_linearTilt_le hA hW ha hLower hB hWidth).trans
    (mul_le_mul' le_rfl ?_)
  unfold A
  simp_rw [crossoverDefectRetainedPrecision_form q c D]
  exact lintegral_crossoverDefectReducedVolume_le n hq hδ hδ₁ hbulk hc hc₁ hW D

end NHBandPoisson
