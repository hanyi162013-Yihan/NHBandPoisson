module

public import NHBandPoisson.CrossoverBulkAngularHeatLag
public import NHBandPoisson.GinibreDeterminantTraceBound

/-! The zero lag controls the compact trace energy needed for
the mixed positive–compact estimate. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped Fin.CommRing Matrix.Norms.Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "J" => Fin (l+1)
local notation "M" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ

theorem sq_trace_re_le_rank_trace_mul_self (A : M) (hA : A.IsHermitian) :
    A.trace.re^2≤(k+1:ℝ)*(A*A).trace.re := by
  have h := sq_norm_trace_mul_le_ginibreComplexFrobeniusSq (1:M) A
  simp only [one_mul,ginibreComplexFrobeniusSq_eq_trace_re,Matrix.conjTranspose_one,
    Matrix.trace_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.natCast_re,
    Complex.one_re,hA.eq] at h
  rw [← sq_abs A.trace.re]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans h

theorem sum_sq_trace_re_le_rank_norm_crossoverBulkCompactTraceLag (Y : J→M) (hY : ∀ i,(Y i).IsHermitian) :
    (∑ i,(Y i).trace.re^2)≤(k+1:ℝ)*‖crossoverBulkCompactTraceLag Y 0‖ := by
  calc
    _ ≤ ∑ i,(k+1:ℝ)*(Y i*Y i).trace.re := Finset.sum_le_sum fun i _ ↦ sq_trace_re_le_rank_trace_mul_self _ (hY i)
    _ = (k+1:ℝ)*(crossoverBulkCompactTraceLag Y 0).re := by
      rw [← Finset.mul_sum]
      simp only [crossoverBulkCompactTraceLag,add_zero,Complex.re_sum]
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (by positivity)

theorem integrable_and_integral_sum_sq_trace_re_le_of_compactLag {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω→J→M) (hy : Measurable Y) (hY : ∀ x i,(Y x i).IsHermitian)
    {C : ℝ} (hC : Integrable (fun x ↦ crossoverBulkCompactTraceLag (Y x) 0) μ ∧
      (∫ x,‖crossoverBulkCompactTraceLag (Y x) 0‖ ∂μ)≤C) :
    Integrable (fun x ↦ ∑ i,(Y x i).trace.re^2) μ ∧
      (∫ x,∑ i,(Y x i).trace.re^2 ∂μ)≤(k+1:ℝ)*C := by
  have hM : Measurable (fun x ↦ ∑ i,(Y x i).trace.re^2) :=
    Finset.measurable_sum _ fun i _ ↦
      ((Complex.continuous_re.comp continuous_id.matrix_trace).measurable.comp
        ((measurable_pi_apply i).comp hy)).pow_const 2
  have hI := hC.1.norm.const_mul (k+1:ℝ)
  have hPoint (x : Ω) := sum_sq_trace_re_le_rank_norm_crossoverBulkCompactTraceLag (Y x) (hY x)
  have h : Integrable (fun x ↦ ∑ i,(Y x i).trace.re^2) μ := by
    refine hI.mono' hM.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hPoint x
  refine ⟨h,(integral_mono h hI hPoint).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hC.2 (by positivity)

end NHBandPoisson
