module

public import NHBandPoisson.GinibreFrameClosingRowWeights
public import NHBandPoisson.GinibreTriangularInverseEntries
public import NHBandPoisson.GinibreFrameJacobianPointwiseMoments

/-! The centered row weights and the inverse mean are bounded by the
diagonal prefixes and the preceding inverse triangular prefix. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k n : ℕ}
local notation "I" => Fin k
local notation "J" => Fin (n+1)
local notation "M" => Matrix I I ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem norm_ginibreFrameOne_entry_le (a b : I) : ‖(1:M) a b‖≤1 := by
  by_cases h : a=b
  · subst b
    simp
  · simp [Matrix.one_apply_ne h]

theorem norm_exp_smul_matrix_sub_one_apply_le (H : M) {d A D : ℝ}
    (hD : 0≤D) (hd : |d|≤D) (hH : ∀ a b, ‖(H-1) a b‖≤A) (a b : I) :
    ‖((Real.exp d:ℂ) • H-1) a b‖≤Real.exp D*(A+D) := by
  have hEq : (Real.exp d:ℂ) • H-1 =
      (Real.exp d:ℂ) • (H-1)+((Real.exp d:ℂ)-1) • (1:M) := by
    rw [smul_sub,sub_smul,one_smul]
    abel
  rw [hEq,Matrix.add_apply]
  refine (norm_add_le _ _).trans ?_
  rw [Matrix.smul_apply,Matrix.smul_apply,norm_smul,norm_smul]
  have h₁ : ‖(Real.exp d:ℂ)‖≤Real.exp D := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hd)
  have h₂ : ‖(Real.exp d:ℂ)-1‖≤D*Real.exp D := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_exp_sub_one_le_linear d).trans
      (mul_le_mul hd (Real.exp_le_exp.mpr hd) (Real.exp_nonneg _) hD)
  calc
    _ ≤ Real.exp D*A+(D*Real.exp D)*1 :=
      add_le_add (mul_le_mul h₁ (hH a b) (norm_nonneg _) (Real.exp_nonneg _))
        (mul_le_mul h₂ (norm_ginibreFrameOne_entry_le a b) (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem norm_ginibreFrameClosingMeanWeight_inverse_le
    (a : Fin n → ℝ) (x : Fin n → X) {A D₀ : ℝ} (hA : 0≤A)
    (hE : ∀ i b c, ‖(ginibreFrameClosingRowWeight a x i-1) b c‖≤A)
    (hD : ∀ i b, -D₀≤ginibreFrameClosingRowWeightExponent a x i b) (b c : I) :
    ‖(ginibreFrameMeanWeight (ginibreFrameClosingRowWeight a x))⁻¹ b c‖ ≤
      (k.factorial:ℝ)*(1+A)^k*Real.exp (D₀*k) := by
  let E := ginibreFrameClosingRowWeight a x
  let H := ginibreFrameMeanWeight E
  let d := Real.exp (-D₀)
  have hE₀ (i : J) (u v : I) : ‖E i u v‖≤1+A := by
    have h := norm_add_le ((E i-1) u v) ((1:M) u v)
    have he : (E i-1) u v+(1:M) u v=E i u v := by
      rw [Matrix.sub_apply,sub_add_cancel]
    rw [he] at h
    exact h.trans ((add_le_add (hE i u v) (norm_ginibreFrameOne_entry_le u v)).trans_eq (add_comm _ _))
  have hTri : H.IsLowerTriangular := by
    intro i j hij
    have hZero (s : J) : E s i j=0 :=
      (ginibreFrameClosingRowWeight_lower_and_diag a x s).1 hij
    unfold H ginibreFrameMeanWeight
    rw [Matrix.smul_apply,Matrix.sum_apply,Finset.sum_eq_zero (fun j _ ↦ hZero j),smul_zero]
  have hNorm (u v : I) : ‖H u v‖≤1+A := by
    unfold H ginibreFrameMeanWeight
    rw [Matrix.smul_apply,Matrix.sum_apply,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun i _ ↦ hE₀ i u v))) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    field_simp [show (n+1:ℝ)≠0 by positivity]
  have hDiag (u : I) : d≤‖H u u‖ := by
    let v (i : J) := Real.exp (ginibreFrameClosingRowWeightExponent a x i u)
    have he : H u u=Complex.ofReal ((n+1:ℝ)⁻¹*∑ i, v i) := by
      unfold H ginibreFrameMeanWeight
      rw [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_sum]
      congr 1
      apply Finset.sum_congr rfl
      exact fun i _ ↦ (ginibreFrameClosingRowWeight_lower_and_diag a x i).2 u
    rw [he,Complex.norm_real,Real.norm_of_nonneg (by unfold v; positivity)]
    have h : (n+1:ℝ)*d≤∑ i, v i := by
      have hu (i : J) : d≤v i := Real.exp_le_exp.mpr (hD i u)
      have hh := Finset.sum_le_sum (s:=(Finset.univ : Finset J)) (fun i _ ↦ hu i)
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using hh
    rw [inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (by linarith only [h])
  have h := norm_lowerTriangular_inv_apply_le H hTri
    (show 1≤1+A by linarith) (Real.exp_pos _) hNorm hDiag b c
  simp only [Fintype.card_fin] at h
  refine h.trans_eq ?_
  rw [← Real.exp_nat_mul,div_eq_mul_inv,← Real.exp_neg]
  congr 2
  ring

end NHBandPoisson
