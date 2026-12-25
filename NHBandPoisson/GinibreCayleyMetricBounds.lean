module

public import NHBandPoisson.GinibreUnitaryCayley
public import NHBandPoisson.HermitianMatrixCoordinates
public import Mathlib.Analysis.Complex.Norm

/-! Quantitative separation of Cayley images of bounded Hermitian matrices. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators ComplexConjugate Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "X" => F × F → ℝ

theorem norm_mul_matrix_entrywise_le (A B : M) : ‖A*B‖ ≤ (k:ℝ)*‖A‖*‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ a : F, ‖A i a * B a j‖ := norm_sum_le _ _
    _ ≤ ∑ _a : F, ‖A‖*‖B‖ := Finset.sum_le_sum fun a _ ↦ by
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem norm_matrix_one_entrywise_le : ‖(1:M)‖ ≤ 1 := by
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

theorem norm_ginibreCayleyDenominator_le (H : M) : ‖ginibreCayleyDenominator H‖ ≤ 1+‖H‖ := by
  unfold ginibreCayleyDenominator
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add_left norm_matrix_one_entrywise_le _

/-- Two bounded Hermitian matrices stay separated after the Cayley transform. -/
theorem norm_sub_le_ginibreCayley_sub (H K : M) (hH : H.IsHermitian) (hK : K.IsHermitian)
    (h₁ : ‖H‖ ≤ 2) (h₂ : ‖K‖ ≤ 2) :
    ‖H-K‖ ≤ (5*(k:ℝ)^2)*‖(ginibreCayley H hH).val-(ginibreCayley K hK).val‖ := by
  let B := (ginibreCayley H hH).val-(ginibreCayley K hK).val
  let D := ginibreCayleyDenominator H
  let E := ginibreCayleyDenominator K
  have hD : ‖D‖≤3 := (norm_ginibreCayleyDenominator_le H).trans (by linarith)
  have hE : ‖E‖≤3 := (norm_ginibreCayleyDenominator_le K).trans (by linarith)
  have h : 2*‖H-K‖ ≤ 9*(k:ℝ)^2*‖B‖ := by
    calc
      _ = ‖(D*B)*E‖ := by
        rw [ginibreCayley_difference H K hH hK,norm_smul,norm_mul,Complex.norm_I,mul_one]
        norm_num
      _ ≤ (k:ℝ)*‖D*B‖*‖E‖ := norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*((k:ℝ)*‖D‖*‖B‖)*‖E‖ := by
        gcongr
        exact norm_mul_matrix_entrywise_le _ _
      _ ≤ (k:ℝ)*((k:ℝ)*3*‖B‖)*3 := by gcongr
      _ = _ := by ring
  have h' : 0 ≤ (k:ℝ)^2*‖B‖ := by positivity
  change ‖H-K‖ ≤ 5*(k:ℝ)^2*‖B‖
  nlinarith only [h,h']

/-- Use the upper triangle for real parts and the lower triangle for imaginary parts. -/
def ginibreHermitianRealCoordinates (x : X) : M :=
  hermitianMatrixOfCoordinates
    (fun i ↦ x (i,i),fun a ↦ (x (a.1,a.2.val):ℂ)+Complex.I*(x (a.2.val,a.1):ℂ))

def ginibreHermitianRealReadout (H : M) : X :=
  fun a ↦ if a.1 ≤ a.2 then (H a.1 a.2).re else (H a.2 a.1).im

theorem isHermitian_ginibreHermitianRealCoordinates (x : X) :
    (ginibreHermitianRealCoordinates x).IsHermitian :=
  isHermitian_hermitianMatrixOfCoordinates _

theorem ginibreHermitianRealReadout_coordinates (x : X) :
    ginibreHermitianRealReadout (ginibreHermitianRealCoordinates x) = x := by
  funext a
  obtain ⟨i,j⟩ := a
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ginibreHermitianRealReadout,ite_eq_left h.le,ginibreHermitianRealCoordinates,
      hermitianMatrixOfCoordinates_above _ h]
    simp [Complex.mul_re]
  · simp [ginibreHermitianRealReadout,ginibreHermitianRealCoordinates]
  · rw [ginibreHermitianRealReadout,ite_eq_right (not_le_of_gt h),ginibreHermitianRealCoordinates,
      hermitianMatrixOfCoordinates_above _ h]
    simp [Complex.mul_im]

theorem norm_ginibreHermitianRealReadout_le (H : M) : ‖ginibreHermitianRealReadout H‖ ≤ ‖H‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  rw [ginibreHermitianRealReadout]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (Matrix.norm_entry_le_entrywise_sup_norm H)
  · exact (Complex.abs_im_le_norm _).trans (Matrix.norm_entry_le_entrywise_sup_norm H)

theorem norm_ginibreHermitianRealCoordinates_le {x : X} (hx : ∀ a, |x a| ≤ 1) :
    ‖ginibreHermitianRealCoordinates x‖ ≤ 2 := by
  apply (Matrix.norm_le_iff (by norm_num)).mpr
  intro i j
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_above _ h]
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul]
    linarith only [hx (i,j),hx (j,i)]
  · rw [ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_diag,Complex.norm_real,Real.norm_eq_abs]
    exact (hx (i,i)).trans (by norm_num)
  · rw [ginibreHermitianRealCoordinates,hermitianMatrixOfCoordinates_below _ h,Complex.norm_conj]
    refine (norm_add_le _ _).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,one_mul]
    linarith only [hx (i,j),hx (j,i)]

theorem norm_sub_le_ginibreHermitianRealCoordinates_sub (x y : X) :
    ‖x-y‖ ≤ ‖ginibreHermitianRealCoordinates x-ginibreHermitianRealCoordinates y‖ := by
  have h : ginibreHermitianRealReadout
      (ginibreHermitianRealCoordinates x-ginibreHermitianRealCoordinates y) = x-y := by
    calc
      _ = ginibreHermitianRealReadout (ginibreHermitianRealCoordinates x) -
          ginibreHermitianRealReadout (ginibreHermitianRealCoordinates y) := by
        funext a
        simp only [ginibreHermitianRealReadout,Pi.sub_apply,Matrix.sub_apply,Complex.sub_re,Complex.sub_im]
        split_ifs <;> rfl
      _ = _ := by rw [ginibreHermitianRealReadout_coordinates,ginibreHermitianRealReadout_coordinates]
  rw [← h]
  exact norm_ginibreHermitianRealReadout_le _

end NHBandPoisson
