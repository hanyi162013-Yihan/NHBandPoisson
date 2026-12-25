module

public import NHBandPoisson.CrossoverCubicRegressionRandomWeight

/-! A coefficient may include a random coordinate from a different
row. Square integrability of those weights suffices to use the cyclic
Gaussian second moment after conditioning on the other rows. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

theorem crossoverCubicLinearRegression_random_weight_secondMoment
    {Ω : Type*} [MeasurableSpace Ω] (θ : Measure Ω) [IsProbabilityMeasure θ]
    {n : ℕ} {q δ : ℝ} (hq : 0 ≤ q) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hBulk : q ≤ 1 - δ) (hn : 0 < n)
    (e : Equiv.Perm (Fin n)) (u : Ω → Fin n → ℝ)
    (hu : ∀ j, MemLp (fun a ↦ u a j) 2 θ) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    let w := crossoverScalarARWeight q n
    let F (p : Ω × EuclideanSpace ℝ (Fin n)) := ∑ j, u p.1 j * crossoverScalarFilterDual w (e j) p.2
    MemLp F 2 (θ.prod μ) ∧
      (∫ p, (F p) ^ 2 ∂θ.prod μ) ≤ (12 / δ ^ 2) ^ 2 * ∑ j, ∫ a, (u a j) ^ 2 ∂θ := by
  intro μ w F
  let X := fun j : Fin n ↦ crossoverScalarFilterDual w (e j)
  have hX (j : Fin n) : MemLp (X j : EuclideanSpace ℝ (Fin n) → ℝ) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp (X j)
  have hF : MemLp F 2 (θ.prod μ) := by
    apply memLp_finsetSum
    exact fun j _ ↦ memLp_two_crossover_prod_mul (hu j) (hX j)
  refine ⟨hF, ?_⟩
  have hI := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hUI (j : Fin n) : Integrable (fun a ↦ (u a j) ^ 2) θ :=
    (memLp_two_iff_integrable_sq (hu j).aestronglyMeasurable).mp (hu j)
  have hS := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk hn (Nat.zero_le n)
  rw [Nat.Ico_zero_eq_range, pow_zero, mul_one, ← Fin.sum_univ_eq_sum_range] at hS
  have hRow (i : Fin n) : (∑ j : Fin n, |∫ z, X i z * X j z ∂μ|) ≤ (12 / δ ^ 2) ^ 2 := by
    change (∑ j, |∫ z, crossoverScalarFilterDual w (e i) z *
      crossoverScalarFilterDual w (e j) z ∂μ|) ≤ _
    have hCov (j : Fin n) : (∫ z, crossoverScalarFilterDual w (e i) z *
        crossoverScalarFilterDual w (e j) z ∂μ) =
        covariance (crossoverScalarFilterDual w (e i)) (crossoverScalarFilterDual w (e j)) μ :=
      integral_crossoverScalarFilterDual_mul_eq_covariance w (e i) (e j)
    simp only [hCov]
    rw [Equiv.sum_comp e (fun j ↦ |covariance (crossoverScalarFilterDual w (e i))
      (crossoverScalarFilterDual w j) μ|)]
    exact (sum_abs_crossoverScalarFilterDual_covariance_le w (e i)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hS 2)
  rw [integral_prod (fun p ↦ (F p) ^ 2) hI]
  calc
    _ ≤ ∫ a : Ω, (12 / δ ^ 2) ^ 2 * ∑ j, (u a j) ^ 2 ∂θ := by
      apply integral_mono_of_nonneg (ae_of_all _ fun a ↦ integral_nonneg fun _ ↦ sq_nonneg _)
        ((integrable_finsetSum _ fun j _ ↦ hUI j).const_mul _)
      exact ae_of_all _ fun a ↦ integral_sq_crossoverRegressionLinear_le μ
        (fun j ↦ X j) hX (u a) hRow
    _ = _ := by rw [integral_const_mul, integral_finsetSum _ (fun j _ ↦ hUI j)]

end NHBandPoisson
