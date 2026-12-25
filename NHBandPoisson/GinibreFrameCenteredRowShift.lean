module

public import NHBandPoisson.GinibreFrameRowMeanShift
public import NHBandPoisson.GinibreFrameConditionalShear

/-! Centering the row makes the exact shift a single Gaussian linear
readout with the weight `(E_i-I)\bar E⁻¹`. -/

@[expose] public noncomputable section

open MeasureTheory Matrix

namespace NHBandPoisson

variable {n k : ℕ}
local notation "I" => Fin (n+1)
local notation "D" => Fin k
local notation "V" => D → ℂ
local notation "M" => Matrix D D ℂ

theorem ginibreFrameRowMeanShift_eq_centered (E : I → M) (η : I → V)
    (hE : IsUnit (∑ i, E i).det) (hη : (∑ i, η i)=0) :
    ginibreFrameRowMeanShift E η =
      (-((n+1:ℂ)⁻¹)) • ∑ i, η i ᵥ* ((E i-1)*(ginibreFrameMeanWeight E)⁻¹) := by
  let L := (n+1:ℂ)
  have hL : L≠0 := by
    unfold L
    exact_mod_cast Nat.succ_ne_zero n
  let m := Units.mk0 L⁻¹ (inv_ne_zero hL)
  have hM : Complex.ofReal ((n+1:ℝ)⁻¹)=L⁻¹ := by simp [L]
  have hInv : (ginibreFrameMeanWeight E)⁻¹ = L • (∑ i, E i)⁻¹ := by
    unfold ginibreFrameMeanWeight
    rw [hM]
    change ((m:ℂ) • (∑ i, E i))⁻¹=_
    rw [← Units.smul_def,Matrix.inv_smul' _ _ hE]
    change (((m⁻¹:ℂˣ):ℂ) • (∑ i, E i)⁻¹)=_
    simp [m]
  have hDiff : (∑ i, η i ᵥ* E i) = ∑ i, η i ᵥ* (E i-1) := by
    simp only [vecMul_sub,vecMul_one,Finset.sum_sub_distrib,hη,sub_zero]
  rw [ginibreFrameRowMeanShift,hDiff,neg_vecMul]
  simp_rw [← vecMul_vecMul,← sum_vecMul,hInv,vecMul_smul,smul_smul]
  change _ = ((-L⁻¹)*L) • _
  rw [neg_mul,inv_mul_cancel₀ hL,neg_one_smul]

theorem norm_ginibreFrameRowMeanShift_apply_eq (E : I → M) (η : I → V)
    (hE : IsUnit (∑ i, E i).det) (hη : (∑ i, η i)=0) (j : D) :
    ‖ginibreFrameRowMeanShift E η j‖ =
      ((n+1:ℝ)⁻¹)*‖∑ i, (η i ᵥ* ((E i-1)*(ginibreFrameMeanWeight E)⁻¹)) j‖ := by
  rw [ginibreFrameRowMeanShift_eq_centered E η hE hη,Pi.smul_apply,norm_smul,norm_neg,norm_inv,
    Finset.sum_apply]
  have hn : (n+1:ℂ)=((n+1:ℕ):ℂ) := by push_cast; ring
  rw [hn,Complex.norm_natCast,Nat.cast_add,Nat.cast_one]

theorem norm_ginibreFrameCenteredRowWeight_le (E : I → M) {A B : ℝ}
    (hA : ∀ i a b, ‖(E i-1) a b‖≤A)
    (hInv : ∀ a b, ‖(ginibreFrameMeanWeight E)⁻¹ a b‖≤B) (i : I) (a b : D) :
    ‖((E i-1)*(ginibreFrameMeanWeight E)⁻¹) a b‖≤(k:ℝ)*A*B := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : D, A*B := Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (hA i a j) (hInv j b) (norm_nonneg _) ((norm_nonneg _).trans (hA i a j))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end NHBandPoisson
