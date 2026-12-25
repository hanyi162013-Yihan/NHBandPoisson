module

public import NHBandPoisson.RevisedCoreAbsorb
public import NHBandPoisson.MatrixSquareMassProducts

/-! Moment comparison for (6.8). A shifted Gaussian row can be tested
against two different linear images of its kernel. On the exceptional
energy event the bound for the denominator loses a square root of W.
A moment of order 3/2 absorbs it. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n : ℕ}


variable {m N : ℕ} {I J : Type*} [Fintype I] [Fintype J]

theorem revisedCore_matrix_total_le (B : Matrix J (Fin m) ℂ) (v : Fin m → ℂ) :
    directionTotal (B *ᵥ v) ≤ matrixSquareMass B * directionTotal v := by
  let V : Matrix (Fin m) Unit ℂ := fun i _ ↦ v i
  have he (i) (j) : (B*V) i j = (B *ᵥ v) i := rfl
  have he' (i) (j) : V i j = v i := rfl
  simpa [directionTotal,matrixSquareMass,he,he'] using
    matrixSquareMass_mul_le B V

theorem revisedCore_shift_rescue {x w : ℝ} (hx : 0 ≤ x) (hw : 1 ≤ w) :
    Real.sqrt w * x ≤ w^2 + x^(3/2:ℝ) := by
  rcases le_or_gt x w with h|h
  · refine (mul_le_mul (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩) h hx (by linarith)).trans ?_
    rw [← sq]
    exact le_add_of_nonneg_right (by positivity)
  · have hp : 0 < x := by linarith
    refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h.le) hx).trans ?_
    rw [Real.sqrt_eq_rpow,show (3/2 : ℝ)=1/2+1 by norm_num,Real.rpow_add hp,Real.rpow_one]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem revisedCore_shift_sqrt {a b A B K L t w : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hA : 0 ≤ A) (hB : 0 < B)
    (hK : 0 < K) (hL : 0 < L) (ht : 0 < t) (_hw : 0 < w)
    (h₁ : L * A * t ≤ w*a) (h₂ : w*b ≤ K*B*t) :
    Real.sqrt A / Real.sqrt B ≤ Real.sqrt (K/L) * (Real.sqrt a / Real.sqrt b) := by
  have h : A/B ≤ K/L*(a/b) := by
    rw [div_mul_div_comm,div_le_div_iff₀ hB (by positivity)]
    apply le_of_mul_le_mul_right _ ht
    calc
      _ = L*A*t*b := by ring
      _ ≤ w*a*b := mul_le_mul_of_nonneg_right h₁ hb.le
      _ = w*b*a := by ring
      _ ≤ K*B*t*a := mul_le_mul_of_nonneg_right h₂ ha
      _ = _ := by ring
  simpa only [Real.sqrt_mul (div_nonneg hK.le hL.le),Real.sqrt_div hA,Real.sqrt_div ha] using
    Real.sqrt_le_sqrt h

def revisedCoreShiftCost (N : ℕ) (c : ℝ) := Real.sqrt (revisedCoreHigh N c / revisedCoreLow N)

theorem revisedCoreShiftCost_pos {c : ℝ} (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1) :
    0 < revisedCoreShiftCost N c := Real.sqrt_pos.mpr (div_pos
      ((by norm_num : (0:ℝ)<2).trans_le (revisedCoreHigh_ge hN hc hc')) (revisedCoreLow_pos hN))

theorem revisedCore_shift_ratio {c : ℝ} (hm : m ≤ 2*W) (hW : 0 < W)
    (hN : 0 < N) (hc : 0 < c) (hc' : c ≤ 1)
    (A : Matrix I (Fin m) ℂ) (B : Matrix J (Fin m) ℂ)
    (hB : 0 < matrixSquareMass B) (v : Fin m → ℂ) (hv : 0 < directionTotal v)
    (hb : 0 < directionTotal (B *ᵥ v)) (hA : v ∉ revisedCoreSmallImage N A)
    (P : Prop) [Decidable P]
    (h : ¬ P → W * directionTotal (B *ᵥ v) ≤
       revisedCoreHigh N c * matrixSquareMass B * directionTotal v) :
    let x := Real.sqrt (directionTotal (A *ᵥ v)) / Real.sqrt (directionTotal (B *ᵥ v))
    Real.sqrt (matrixSquareMass A) / Real.sqrt (matrixSquareMass B) ≤
      revisedCoreShiftCost N c * (x + if P then (W:ℝ)^2 + x^(3/2:ℝ) else 0) := by
  intro x
  have hh := revisedCoreHigh_ge hN hc hc'
  have hH : 0 < revisedCoreHigh N c := by linarith
  have ha : 0 ≤ directionTotal (A *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have h₁ := revisedCore_not_small hm A v hA
  have hL := revisedCoreLow_pos hN
  have hw' : 0 < (W:ℝ) := by positivity
  split
  next hp =>
    have h₂ : W * directionTotal (B *ᵥ v) ≤
        (revisedCoreHigh N c*W) * matrixSquareMass B * directionTotal v := by
      refine (mul_le_mul_of_nonneg_left (revisedCore_matrix_total_le B v) hw'.le).trans ?_
      rw [← mul_assoc]
      gcongr
      exact le_mul_of_one_le_left hw'.le (by linarith)
    refine (revisedCore_shift_sqrt ha hb (matrixSquareMass_nonneg _) hB
      (by positivity) hL hv hw' h₁ h₂).trans ?_
    rw [mul_div_right_comm,Real.sqrt_mul (by positivity),mul_assoc]
    have hx : 0 ≤ x := by unfold x; positivity
    exact mul_le_mul_of_nonneg_left ((revisedCore_shift_rescue hx hw).trans
      (le_add_of_nonneg_left hx)) (Real.sqrt_nonneg _)
  next hp =>
    rw [add_zero]
    exact revisedCore_shift_sqrt ha hb (matrixSquareMass_nonneg _) hB hH hL hv hw' h₁ (h hp)

end NHBandPoisson

