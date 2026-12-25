module

public import NHBandPoisson.CrossoverGaussianWickTriples

/-! Second-moment bounds for the sites omitted at block boundaries
in the finite-dependent approximation of the scalar cubic. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem integral_crossoverShiftedWickSubsets_mul_abs_le (e : Equiv.Perm I)
    (a b : Fin 3 → ℕ) (S T : Finset I) :
    |∫ x : I → ℝ, (∑ i ∈ S, crossoverShiftedWickTriple e a i x) *
      (∑ j ∈ T, crossoverShiftedWickTriple e b j x)
        ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)| ≤ 18*(S.card:ℝ) := by
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let u (i : I) := crossoverShiftedWickTriple e a i
  let v (j : I) := crossoverShiftedWickTriple e b j
  let H (i j : I) := ∫ x, u i x*v j x ∂μ
  have hI (i j : I) : Integrable (fun x ↦ u i x*v j x) μ :=
    integrable_crossoverWickTriple_mul _ _
  have hH (i j : I) : 0 ≤ H i j :=
    (integral_crossoverWickTriple_mul_nonneg_le (fun k ↦ (e^(a k)) i)
      (fun k ↦ (e^(b k)) j)).1
  change |∫ x, (∑ i ∈ S, u i x)*(∑ j ∈ T, v j x) ∂μ| ≤ _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j)]
  change |∑ i ∈ S, ∑ j ∈ T, H i j| ≤ _
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hH i j)]
  calc
    _ ≤ ∑ i ∈ S, ∑ j, H i j := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun j _ _ ↦ hH i j)
    _ ≤ ∑ _ ∈ S, (18:ℝ) := Finset.sum_le_sum fun i _ ↦
      sum_crossoverShiftedWickTriple_covariance_le e a b i
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

/-- The mean-square contribution of omitted sites is proportional
to their number, uniformly in their positions and the Wick lags. -/
theorem integral_sq_crossoverWeightedWickSubset_le {A : Type*} (F : Finset A)
    (e : Equiv.Perm I) (a : A → Fin 3 → ℕ) (c : A → ℝ) (S : Finset I) :
    (∫ x : I → ℝ, (∑ j ∈ F, c j*(∑ i ∈ S, crossoverShiftedWickTriple e (a j) i x))^2
      ∂Measure.pi (fun _ : I ↦ gaussianReal 0 1)) ≤ 18*(S.card:ℝ)*(∑ j ∈ F, |c j|)^2 := by
  let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
  let f (j : A) (x : I → ℝ) := ∑ i ∈ S, crossoverShiftedWickTriple e (a j) i x
  let H (i j : A) := ∫ x, f i x*f j x ∂μ
  have hI (i j : A) : Integrable (fun x ↦ (c i*f i x)*(c j*f j x)) μ := by
    simp_rw [f,mul_mul_mul_comm (c i) _ (c j) _,Finset.sum_mul,Finset.mul_sum]
    refine integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ ?_
    exact (integrable_crossoverWickTriple_mul (fun k ↦ (e^(a i k)) s)
      (fun k ↦ (e^(a j k)) t)).const_mul _
  have hBound (i j : A) : c i*c j*H i j ≤ 18*(S.card:ℝ)*(|c i| * |c j|) := by
    calc
      _ ≤ |c i*c j*H i j| := le_abs_self _
      _ = (|c i| * |c j|) * |H i j| := by simp only [abs_mul]
      _ ≤ (|c i| * |c j|)*(18*(S.card:ℝ)) := mul_le_mul_of_nonneg_left
        (integral_crossoverShiftedWickSubsets_mul_abs_le e (a i) (a j) S S) (by positivity)
      _ = _ := mul_comm _ _
  change (∫ x, (∑ j ∈ F, c j*f j x)^2 ∂μ) ≤ _
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j),mul_mul_mul_comm (c _) (f _ _) (c _) (f _ _),
    integral_const_mul]
  exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hBound i j))

end NHBandPoisson
