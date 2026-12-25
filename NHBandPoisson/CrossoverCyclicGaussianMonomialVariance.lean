module

public import NHBandPoisson.CrossoverGaussianMonomialCovariance

/-! The variance of a sum of shifted Gaussian monomials is
linear in the number of sites, uniformly in all their lags. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {d : ℕ}
local notation "μ" => Measure.pi (fun _ : I ↦ gaussianReal 0 1)

def crossoverCyclicMonomialVarianceBound (d : ℕ) : ℝ :=
  (d:ℝ)^2*(2*(crossoverGaussianMomentBound (2*d))^(2*d))

theorem crossoverCyclicMonomialVarianceBound_nonneg (d : ℕ) :
    0 ≤ crossoverCyclicMonomialVarianceBound d := by
  have hb := zero_le_one.trans (one_le_crossoverGaussianMomentBound (2*d))
  unfold crossoverCyclicMonomialVarianceBound
  positivity

def crossoverShiftedCenteredInnovationMonomial (e : Equiv.Perm I) (a : Fin d → ℕ)
    (i : I) (x : I → ℝ) : ℝ :=
  crossoverCenteredInnovationMonomial (fun k ↦ (e^(a k)) i) x

theorem sum_abs_crossoverShiftedCenteredMonomial_covariance_le (e : Equiv.Perm I)
    (a b : Fin d → ℕ) (i : I) :
    (∑ j, |∫ x : I → ℝ, crossoverShiftedCenteredInnovationMonomial e a i x*
      crossoverShiftedCenteredInnovationMonomial e b j x ∂μ|) ≤ crossoverCyclicMonomialVarianceBound d := by
  let u (k : Fin d) := (e^(a k)) i
  let v (j : I) (k : Fin d) := (e^(b k)) j
  let H (j : I) := ∫ x : I → ℝ, crossoverCenteredInnovationMonomial u x*
    crossoverCenteredInnovationMonomial (v j) x ∂μ
  let S := (Finset.univ : Finset (Fin d × Fin d)).image (fun k ↦ (e^(b k.2)).symm (u k.1))
  have hCard : S.card ≤ d^2 := Finset.card_image_le.trans_eq (by simp [pow_two])
  have hZero (j : I) (hj : j ∉ S) : H j=0 := by
    apply integral_crossoverCenteredInnovationMonomial_mul_eq_zero
    intro k r he
    exact hj (Finset.mem_image.mpr ⟨(k,r),Finset.mem_univ _,(Equiv.symm_apply_eq _).mpr he⟩)
  change (∑ j, |H j|) ≤ _
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by rw [hZero j hj,abs_zero])]
  calc
    _ ≤ ∑ _ ∈ S, 2*(crossoverGaussianMomentBound (2*d))^(2*d) :=
      Finset.sum_le_sum fun j _ ↦ abs_integral_crossoverCenteredInnovationMonomial_mul_le u (v j)
    _ = (S.card:ℝ)*(2*(crossoverGaussianMomentBound (2*d))^(2*d)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ crossoverCyclicMonomialVarianceBound d := by
      have hb := zero_le_one.trans (one_le_crossoverGaussianMomentBound (2*d))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)

theorem integral_crossoverShiftedCenteredMonomialSums_mul_abs_le (e : Equiv.Perm I)
    (a b : Fin d → ℕ) (S T : Finset I) :
    |∫ x : I → ℝ, (∑ i ∈ S, crossoverShiftedCenteredInnovationMonomial e a i x)*
      (∑ j ∈ T, crossoverShiftedCenteredInnovationMonomial e b j x) ∂μ| ≤
        (S.card:ℝ)*crossoverCyclicMonomialVarianceBound d := by
  let u (i : I) := crossoverShiftedCenteredInnovationMonomial e a i
  let v (j : I) := crossoverShiftedCenteredInnovationMonomial e b j
  let H (i j : I) := ∫ x : I → ℝ, u i x*v j x ∂μ
  have hI (i j : I) : Integrable (fun x ↦ u i x*v j x) μ :=
    integrable_crossoverCenteredInnovationMonomial_mul _ _
  change |∫ x : I → ℝ, (∑ i ∈ S, u i x)*(∑ j ∈ T, v j x) ∂μ| ≤ _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j)]
  change |∑ i ∈ S, ∑ j ∈ T, H i j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, |H i j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j, |H i j| :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun j _ _ ↦ abs_nonneg _)
    _ ≤ ∑ _ ∈ S, crossoverCyclicMonomialVarianceBound d :=
      Finset.sum_le_sum fun i _ ↦ sum_abs_crossoverShiftedCenteredMonomial_covariance_le e a b i
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem integral_sq_crossoverCyclicGaussianMonomialSum_le {K : Type*} (B : Finset K)
    (e : Equiv.Perm I) (a : K → Fin d → ℕ) (c : K → ℝ) (S : Finset I) :
    (∫ x : I → ℝ, (∑ k ∈ B, c k*(∑ i ∈ S, crossoverShiftedCenteredInnovationMonomial e (a k) i x))^2
      ∂μ) ≤ (S.card:ℝ)*crossoverCyclicMonomialVarianceBound d*(∑ k ∈ B, |c k|)^2 := by
  let f (j : K) (x : I → ℝ) := ∑ i ∈ S, crossoverShiftedCenteredInnovationMonomial e (a j) i x
  let H (i j : K) := ∫ x : I → ℝ, f i x*f j x ∂μ
  have hI (i j : K) : Integrable (fun x ↦ (c i*f i x)*(c j*f j x)) μ := by
    simp_rw [f,mul_mul_mul_comm (c i) _ (c j) _,Finset.sum_mul,Finset.mul_sum]
    refine integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ ?_
    exact (integrable_crossoverCenteredInnovationMonomial_mul (fun k ↦ (e^(a i k)) s)
      (fun k ↦ (e^(a j k)) t)).const_mul _
  let V := (S.card:ℝ)*crossoverCyclicMonomialVarianceBound d
  have hV : 0≤V := mul_nonneg (Nat.cast_nonneg _) (crossoverCyclicMonomialVarianceBound_nonneg d)
  have hBound (i j : K) : c i*c j*H i j ≤ V*(|c i| * |c j|) := by
    calc
      _ ≤ |c i*c j*H i j| := le_abs_self _
      _ = (|c i| * |c j|)*|H i j| := by simp only [abs_mul]
      _ ≤ (|c i| * |c j|)*V := mul_le_mul_of_nonneg_left
        (integral_crossoverShiftedCenteredMonomialSums_mul_abs_le e (a i) (a j) S S) (by positivity)
      _ = _ := mul_comm _ _
  change (∫ x : I → ℝ, (∑ j ∈ B, c j*f j x)^2 ∂μ) ≤ V*(∑ k ∈ B, |c k|)^2
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j),mul_mul_mul_comm (c _) (f _ _) (c _) (f _ _),
    integral_const_mul]
  exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hBound i j))

end NHBandPoisson
