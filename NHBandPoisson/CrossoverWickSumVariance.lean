module

public import NHBandPoisson.CrossoverGaussianWickTriples

/-! Uniform variance bounds for linear combinations of cyclic Wick sums. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integrable_crossoverNormalizedShiftedWickSum_mul
    (e : Equiv.Perm I) (a b : Fin 3 → ℕ) :
    Integrable (fun x : I → ℝ ↦
      crossoverNormalizedShiftedWickSum e a x*crossoverNormalizedShiftedWickSum e b x)
      (Measure.pi (fun _ : I ↦ gaussianReal 0 1)) := by
  simp only [crossoverNormalizedShiftedWickSum]
  simp_rw [mul_mul_mul_comm,Finset.sum_mul,Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_crossoverWickTriple_mul (fun k ↦ (e^(a k)) i)
      (fun k ↦ (e^(b k)) j)).const_mul _

theorem integral_crossoverNormalizedShiftedWickSum_mul_abs_le
    (e : Equiv.Perm I) (a b : Fin 3 → ℕ) :
    |∫ x : I → ℝ, crossoverNormalizedShiftedWickSum e a x*crossoverNormalizedShiftedWickSum e b x
      ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)| ≤ 18 := by
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let f (i : I) := crossoverShiftedWickTriple e a i
  let g (i : I) := crossoverShiftedWickTriple e b i
  let n := Fintype.card I
  have hInt (i j : I) : Integrable (fun x ↦ f i x*g j x) μ :=
    integrable_crossoverWickTriple_mul _ _
  have hSum : (∫ x, (∑ i, f i x)*(∑ i, g i x) ∂μ) =
      ∑ i, ∑ j, ∫ x, f i x*g j x ∂μ := by
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hInt i j))]
    simp_rw [integral_finsetSum _ (fun j _ ↦ hInt _ j)]
  change |∫ x, ((Real.sqrt (n:ℝ))⁻¹ * ∑ i, f i x) *
    ((Real.sqrt (n:ℝ))⁻¹ * ∑ i, g i x) ∂μ| ≤ _
  simp_rw [mul_mul_mul_comm,← pow_two,integral_const_mul,inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [hSum,abs_of_nonneg]
  · by_cases hn : n=0
    · simp [hn]
    · rw [← div_eq_inv_mul,div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
      calc
        _ ≤ ∑ _ : I, (18:ℝ) :=
          Finset.sum_le_sum fun i _ ↦ sum_crossoverShiftedWickTriple_covariance_le e a b i
        _ = 18*(n:ℝ) := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm]
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact Finset.sum_nonneg fun j _ ↦
      (integral_crossoverWickTriple_mul_nonneg_le (fun k ↦ (e^(a k)) i)
        (fun k ↦ (e^(b k)) j)).1

theorem integral_sq_crossoverWeightedWickSum_le {A : Type*} (S : Finset A)
    (e : Equiv.Perm I) (a : A → Fin 3 → ℕ) (c : A → ℝ) :
    (∫ x : I → ℝ, (∑ j ∈ S, c j*crossoverNormalizedShiftedWickSum e (a j) x)^2
      ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ≤ 18*(∑ j ∈ S, |c j|)^2 := by
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let f (j : A) := crossoverNormalizedShiftedWickSum e (a j)
  let C (i j : A) := ∫ x, f i x*f j x ∂μ
  have hInt (i j : A) : Integrable (fun x ↦ (c i*f i x)*(c j*f j x)) μ := by
    simp_rw [mul_mul_mul_comm]
    exact (integrable_crossoverNormalizedShiftedWickSum_mul e (a i) (a j)).const_mul _
  have hBound (i j : A) : c i*c j*C i j ≤ 18*(|c i| * |c j|) := by
    calc
      _ ≤ |c i*c j*C i j| := le_abs_self _
      _ = (|c i| * |c j|) * |C i j| := by simp only [abs_mul]
      _ ≤ (|c i| * |c j|)*18 := mul_le_mul_of_nonneg_left
        (integral_crossoverNormalizedShiftedWickSum_mul_abs_le e (a i) (a j)) (by positivity)
      _ = _ := mul_comm _ _
  change (∫ x, (∑ j ∈ S, c j*f j x)^2 ∂μ) ≤ _
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hInt i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hInt _ j),mul_mul_mul_comm (c _) (f _ _) (c _) (f _ _),
    integral_const_mul]
  have h := Finset.sum_le_sum (s := S) fun i _ ↦
    Finset.sum_le_sum (s := S) fun j _ ↦ hBound i j
  exact h

end NHBandPoisson
