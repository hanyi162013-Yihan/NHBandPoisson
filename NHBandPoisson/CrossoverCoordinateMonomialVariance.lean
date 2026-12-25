module

public import NHBandPoisson.CrossoverCyclicGaussianMonomialVariance

/-! Centered monomials in a finite family of independent Gaussian
coordinates have summable cyclic covariances, even when their labels differ. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
variable {d : ℕ}
local notation "μ" => Measure.pi (fun _ : J×I ↦ gaussianReal 0 1)

def crossoverCoordinateCenteredMonomial (e : Equiv.Perm J) (a : Fin d→ℕ) (u : Fin d→I)
    (j : J) (x : J×I→ℝ) : ℝ :=
  crossoverCenteredInnovationMonomial (fun r ↦ ((e^(a r)) j,u r)) x

theorem sum_abs_crossoverCoordinateMonomial_covariance_le
    (e : Equiv.Perm J) (a b : Fin d→ℕ) (u v : Fin d→I) (j : J) :
    (∑ k,|∫ x : J×I→ℝ,crossoverCoordinateCenteredMonomial e a u j x*
      crossoverCoordinateCenteredMonomial e b v k x ∂μ|)≤crossoverCyclicMonomialVarianceBound d := by
  let A (r : Fin d) := ((e^(a r)) j,u r)
  let B (k : J) (r : Fin d) := ((e^(b r)) k,v r)
  let F (k : J) := ∫ x : J×I→ℝ,crossoverCenteredInnovationMonomial A x*
    crossoverCenteredInnovationMonomial (B k) x ∂μ
  let S := (Finset.univ : Finset (Fin d×Fin d)).image (fun r ↦ (e^(b r.2)).symm (A r.1).1)
  have hCard : S.card≤d^2 := Finset.card_image_le.trans_eq (by simp [pow_two])
  have hZero (k : J) (hk : k∉S) : F k=0 := by
    apply integral_crossoverCenteredInnovationMonomial_mul_eq_zero
    intro x y he
    exact hk (Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,
      (Equiv.symm_apply_eq _).mpr (congrArg Prod.fst he)⟩)
  change (∑ k,|F k|)≤_
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk ↦ by rw [hZero k hk,abs_zero])]
  calc
    _ ≤ ∑ _ ∈ S,2*(crossoverGaussianMomentBound (2*d))^(2*d) :=
      Finset.sum_le_sum fun k _ ↦ abs_integral_crossoverCenteredInnovationMonomial_mul_le A (B k)
    _ = (S.card:ℝ)*(2*(crossoverGaussianMomentBound (2*d))^(2*d)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ crossoverCyclicMonomialVarianceBound d := by
      have hM := zero_le_one.trans (one_le_crossoverGaussianMomentBound (2*d))
      unfold crossoverCyclicMonomialVarianceBound
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)

theorem integral_crossoverCoordinateMonomialSums_mul_abs_le
    (e : Equiv.Perm J) (a b : Fin d→ℕ) (u v : Fin d→I) (S T : Finset J) :
    |∫ x : J×I→ℝ,(∑ i∈S,crossoverCoordinateCenteredMonomial e a u i x)*
      (∑ j∈T,crossoverCoordinateCenteredMonomial e b v j x) ∂μ|≤
        (S.card:ℝ)*crossoverCyclicMonomialVarianceBound d := by
  let A (i : J) := crossoverCoordinateCenteredMonomial e a u i
  let B (j : J) := crossoverCoordinateCenteredMonomial e b v j
  let H (i j : J) := ∫ x : J×I→ℝ,A i x*B j x ∂μ
  have hI (i j : J) : Integrable (fun x ↦ A i x*B j x) μ :=
    integrable_crossoverCenteredInnovationMonomial_mul _ _
  change |∫ x : J×I→ℝ,(∑ i∈S,A i x)*(∑ j∈T,B j x) ∂μ|≤_
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j)]
  change |∑ i∈S,∑ j∈T,H i j|≤_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i∈S,∑ j∈T,|H i j| := Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈S,∑ j,|H i j| := Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _ ↦ abs_nonneg _)
    _ ≤ ∑ _∈S,crossoverCyclicMonomialVarianceBound d := Finset.sum_le_sum fun i _ ↦
      sum_abs_crossoverCoordinateMonomial_covariance_le e a b u v i
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem integral_sq_crossoverCoordinateMonomialSum_le {K : Type*} (B : Finset K)
    (e : Equiv.Perm J) (a : K→Fin d→ℕ) (u : K→Fin d→I)
    (c : K→ℝ) (S : Finset J) :
    (∫ x : J×I→ℝ, (∑ k ∈ B, c k*(∑ i ∈ S, crossoverCoordinateCenteredMonomial e (a k) (u k) i x))^2
      ∂μ) ≤ (S.card:ℝ)*crossoverCyclicMonomialVarianceBound d*(∑ k ∈ B, |c k|)^2 := by
  let f (j : K) (x : J×I→ℝ) := ∑ i ∈ S, crossoverCoordinateCenteredMonomial e (a j) (u j) i x
  let H (i j : K) := ∫ x : J×I→ℝ, f i x*f j x ∂μ
  have hI (i j : K) : Integrable (fun x ↦ (c i*f i x)*(c j*f j x)) μ := by
    simp_rw [f,mul_mul_mul_comm (c i) _ (c j) _,Finset.sum_mul,Finset.mul_sum]
    refine integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ ?_
    exact (integrable_crossoverCenteredInnovationMonomial_mul (fun k ↦ ((e^(a i k)) s,u i k))
      (fun k ↦ ((e^(a j k)) t,u j k))).const_mul _
  let V := (S.card:ℝ)*crossoverCyclicMonomialVarianceBound d
  have hV : 0≤V := mul_nonneg (Nat.cast_nonneg _) (crossoverCyclicMonomialVarianceBound_nonneg d)
  have hBound (i j : K) : c i*c j*H i j ≤ V*(|c i| * |c j|) := by
    calc
      _ ≤ |c i*c j*H i j| := le_abs_self _
      _ = (|c i| * |c j|)*|H i j| := by simp only [abs_mul]
      _ ≤ (|c i| * |c j|)*V := mul_le_mul_of_nonneg_left
        (integral_crossoverCoordinateMonomialSums_mul_abs_le e (a i) (a j) (u i) (u j) S S) (by positivity)
      _ = _ := mul_comm _ _
  change (∫ x : J×I→ℝ, (∑ j ∈ B, c j*f j x)^2 ∂μ) ≤ V*(∑ k ∈ B, |c k|)^2
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hI i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hI _ j),mul_mul_mul_comm (c _) (f _ _) (c _) (f _ _),
    integral_const_mul]
  exact Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hBound i j))


end NHBandPoisson
