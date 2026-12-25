module

public import NHBandPoisson.CrossoverArcCompactResidualBound

/-! Traceless microscopic sources cancel to first order in each
bounded-lag physical cut block, including the causality exceptions. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "M" => Matrix F F ℂ
local notation "W" => Matrix (F×F) (F×F) ℂ

private theorem norm_trace_mul_le_of_trace_zero (A C : M) (hA : A.trace=0) :
    ‖(A*C).trace‖≤(k:ℝ)*‖A‖*‖C-1‖ := by
  have h : (A*(C-1)).trace=(A*C).trace := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,hA,sub_zero]
  rw [← h]
  calc
    _ ≤ ∑ a, ‖(A*(C-1)) a a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : F, ‖A*(C-1)‖ :=
      Finset.sum_le_sum fun a _ ↦ norm_entry_le_ginibreL2OperatorNorm _ a a
    _ = (k:ℝ)*‖A*(C-1)‖ := by simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)

theorem trace_crossoverPinnedSourceEntry_mul_kronecker
    (G : J→M) (D T K U : M) (i j : J) :
    let C := (∑ s,ginibreRingOrdinaryWeight i s • G s : M)
    (crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D T 0 i j*(K ⊗ₖ U)).trace =
      (if j < i then K.trace*(D*U).trace else 0)-
        ∑ s,ginibreRingOrdinaryWeight i s*
          (if j < s then (T*C⁻¹*G s*K).trace*U.trace else 0) := by
  intro C
  have hD :
      ((if j < i then (1:M) ⊗ₖ D else 0)*(K ⊗ₖ U)).trace=
        (if j < i then K.trace*(D*U).trace else 0) := by
    split_ifs <;>
      simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,Matrix.zero_mul,Matrix.trace_zero]
  have hT (s : J) :
      ((if j < s then (T*C⁻¹*G s) ⊗ₖ (1:M) else (0:W))*(K ⊗ₖ U)).trace=
        (if j < s then (T*C⁻¹*G s*K).trace*U.trace else 0) := by
    split_ifs <;>
      simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.trace_kronecker,Matrix.zero_mul,Matrix.trace_zero]
  simp only [crossoverPinnedSourceEntry,Pi.zero_apply,zero_smul,sub_zero,Matrix.sub_mul,
    Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,hD]
  simp_rw [show ∀ s : J, _ from fun s ↦ by simpa only [C] using hT s]
  rfl

theorem norm_trace_crossoverPinnedSourceEntry_mul_kronecker_le
    (G : J→M) (D T K U : M) (i j : J) (hD : D.trace=0) (hT : T.trace=0)
    {η : ℝ} (hη : 0≤η) :
    let C := (∑ s,ginibreRingOrdinaryWeight i s • G s : M)
    (∀ s,ginibreRingOrdinaryWeight i s≠0 → ‖C⁻¹*G s*K-1‖≤η) →
    ‖(crossoverPinnedSourceEntry ginibreRingOrdinaryWeight G D T 0 i j*(K ⊗ₖ U)).trace‖ ≤
      ‖K.trace‖*((k:ℝ)*‖D‖*‖U-1‖) + ((k:ℝ)*‖T‖*η)*‖U.trace‖ := by
  intro C hClose
  rw [trace_crossoverPinnedSourceEntry_mul_kronecker]
  have hC₀ : 0≤((k:ℝ)*‖T‖*η)*‖U.trace‖ := by positivity
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · by_cases h : j < i
    · rw [ite_eq_left h,norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_of_trace_zero D U hD) (norm_nonneg _)
    · rw [ite_eq_right h,norm_zero]
      positivity
  · calc
      _ ≤ ∑ s, ‖ginibreRingOrdinaryWeight i s‖*(((k:ℝ)*‖T‖*η)*‖U.trace‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
        by_cases hp : ginibreRingOrdinaryWeight i s=0
        · simp only [hp,zero_mul,norm_zero,le_rfl]
        · rw [norm_mul]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          by_cases h : j < s
          · rw [ite_eq_left h,norm_mul]
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            rw [Matrix.mul_assoc T,Matrix.mul_assoc T]
            exact (norm_trace_mul_le_of_trace_zero T _ hT).trans
              (mul_le_mul_of_nonneg_left (hClose s hp) (by positivity))
          · rw [ite_eq_right h,norm_zero]
            exact hC₀
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (sum_norm_ginibreRingOrdinaryWeight_le i) hC₀

end NHBandPoisson
