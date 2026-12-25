module

public import NHBandPoisson.CrossoverCubicRegressionVariance
public import NHBandPoisson.CrossoverScalarQuadraticLimit

/-! The covariance bounds for cubic regression apply uniformly to
the cyclic Gaussian filters used in the free reference law. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory

namespace NHBandPoisson

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

theorem sum_abs_crossoverScalarFilterDual_covariance_le (w : ℕ→ℝ) (i : Fin n) :
    (∑ j,|covariance (crossoverScalarFilterDual w i) (crossoverScalarFilterDual w j)
      (stdGaussian E)|)≤(∑ j : Fin n,|w j.val|)^2 := by
  let _ : NeZero n := i.neZero
  let C := ∑ j : Fin n,|w j.val|
  have hShift (j : Fin n) : (∑ k : Fin n,|w (k-j).val|)=C := by
    let e : Equiv.Perm (Fin n) := Equiv.addRight (-j)
    have h : ∀ k : Fin n,e k=k-j := fun k ↦ by simp [e,sub_eq_add_neg]
    simpa only [h] using Equiv.sum_comp e (fun k : Fin n ↦ |w k.val|)
  have hAbs (j : Fin n) : |covariance (crossoverScalarFilterDual w i)
      (crossoverScalarFilterDual w j) (stdGaussian E)|≤
        ∑ k : Fin n,|w (i-k).val| * |w (j-k).val| := by
    rw [crossoverScalarFilterDual_covariance]
    simp only [← abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  calc
    _ ≤ ∑ j : Fin n,∑ k : Fin n,|w (i-k).val| * |w (j-k).val| :=
      Finset.sum_le_sum fun j _ ↦ hAbs j
    _ = C^2 := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,hShift,← Finset.sum_mul]
      let e : Equiv.Perm (Fin n) := (Equiv.neg (Fin n)).trans (Equiv.addLeft i)
      have he : ∀ k : Fin n,e k=i-k := by intro k; simp [e,sub_eq_add_neg]
      have h := Equiv.sum_comp e (fun k : Fin n ↦ |w k.val|)
      rw [show (∑ k : Fin n,|w (i-k).val|)=C by simpa only [he] using h,pow_two]

theorem integral_crossoverScalarFilterDual_mul_eq_covariance (w : ℕ→ℝ) (i j : Fin n) :
    (∫ x,crossoverScalarFilterDual w i x*crossoverScalarFilterDual w j x ∂stdGaussian E)=
      covariance (crossoverScalarFilterDual w i) (crossoverScalarFilterDual w j) (stdGaussian E) := by
  let X := crossoverScalarFilterDual w i
  let Y := crossoverScalarFilterDual w j
  have hX := IsGaussian.memLp_two_id.continuousLinearMap_comp (μ:=stdGaussian E) X
  have hY := IsGaussian.memLp_two_id.continuousLinearMap_comp (μ:=stdGaussian E) Y
  have h := covariance_eq_sub hX hY
  change covariance X Y (stdGaussian E)=
    (∫ x,X x*Y x ∂stdGaussian E)-(∫ x,X x ∂stdGaussian E)*(∫ x,Y x ∂stdGaussian E) at h
  rw [show (∫ x,X x ∂stdGaussian E)=0 from integral_crossoverScalarFilterDual w i,zero_mul,sub_zero] at h
  exact h.symm

theorem integral_sq_crossoverCubicSingleRegression_filtered_le
    (w v : ℕ→ℝ) (e f : Equiv.Perm (Fin n)) (u : Fin n→ℝ) :
    (∫ p : E×E,(∑ j,u j*(crossoverScalarFilterDual w (e j) p.1*
      crossoverScalarFilterDual v (f j) p.2))^2 ∂(stdGaussian E).prod (stdGaussian E))≤
        (∑ j : Fin n,|w j.val|)^2*(∑ j : Fin n,|v j.val|)^2*∑ j,(u j)^2 := by
  let μ := stdGaussian E
  let X (j : Fin n) := crossoverScalarFilterDual w (e j)
  let Y (j : Fin n) := crossoverScalarFilterDual v (f j)
  let w₁ := ∑ j : Fin n,|w j.val|
  let v₁ := ∑ j : Fin n,|v j.val|
  have hLp (A : E→L[ℝ]ℝ) : MemLp (A:E→ℝ) 2 μ :=
    (IsGaussian.memLp_two_id (μ:=μ)).continuousLinearMap_comp A
  apply integral_sq_crossoverRegressionProduct_le μ μ (fun j ↦ X j) (fun j ↦ Y j)
    (fun j ↦ hLp (X j)) (fun j ↦ hLp (Y j)) (sq_nonneg v₁) u
  · intro i
    simp only [X,μ,integral_crossoverScalarFilterDual_mul_eq_covariance]
    rw [Equiv.sum_comp e (fun j : Fin n ↦ |covariance (crossoverScalarFilterDual w (e i))
      (crossoverScalarFilterDual w j) (stdGaussian E)|)]
    exact sum_abs_crossoverScalarFilterDual_covariance_le w (e i)
  · classical
    intro i j
    simp only [Y,μ,integral_crossoverScalarFilterDual_mul_eq_covariance]
    exact (Finset.single_le_sum
      (f := fun m : Fin n ↦ |covariance (crossoverScalarFilterDual v (f i))
        (crossoverScalarFilterDual v m) (stdGaussian E)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (f j))).trans
      (sum_abs_crossoverScalarFilterDual_covariance_le v (f i))

theorem integral_sq_crossoverCubicSingleRegression_AR_le {q δ : ℝ}
    (hq : 0≤q) (hδ : 0<δ) (hδ' : δ≤1) (hBulk : q≤1-δ) (hn : 0<n)
    (e f : Equiv.Perm (Fin n)) (u : Fin n→ℝ) :
    let w := crossoverScalarARWeight q n
    (∫ p : E×E,(∑ j,u j*(crossoverScalarFilterDual w (e j) p.1*
      crossoverScalarFilterDual w (f j) p.2))^2 ∂(stdGaussian E).prod (stdGaussian E))≤
        (12/δ^2)^4*∑ j,(u j)^2 := by
  intro w
  have hS := sum_abs_crossoverScalarARWeight_tail_le hq hδ hδ' hBulk hn (Nat.zero_le n)
  rw [Nat.Ico_zero_eq_range,pow_zero,mul_one,← Fin.sum_univ_eq_sum_range] at hS
  have hP : (∑ j : Fin n,|w j.val|)^4≤(12/δ^2)^4 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hS _
  refine (integral_sq_crossoverCubicSingleRegression_filtered_le w w e f u).trans ?_
  rw [← pow_add]
  exact mul_le_mul_of_nonneg_right hP (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end NHBandPoisson
