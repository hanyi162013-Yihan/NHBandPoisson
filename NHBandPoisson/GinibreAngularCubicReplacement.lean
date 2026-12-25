module

public import NHBandPoisson.GinibreAngularMixedCubicBounds
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! A quadratic displacement of the angles changes the summed cubic by
a fourth-order error. The geometric memory bounds control its sum. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

private theorem max_pow_le_add_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (d : ℕ) :
    (max x y)^d ≤ x^d+y^d := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pow_nonneg hx _)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pow_nonneg hy _)

theorem abs_sum_ginibreAngularMixedCubic_replace_le {J : Type*} [Fintype J]
    (prev : J ≃ J) (X Y : J → M) :
    |∑ i : J, ((ginibreAngularMixedCubic (X (prev i)) (X i)).re -
          (ginibreAngularMixedCubic (Y (prev i)) (Y i)).re)| ≤
      6*(k:ℝ)*((∑ i : J, ‖X i‖^4)+(∑ i : J, ‖Y i‖^4)+∑ i : J, ‖X i-Y i‖^2) := by
  let E (i : J) := (ginibreAngularMixedCubic (X (prev i)) (X i)).re-
    (ginibreAngularMixedCubic (Y (prev i)) (Y i)).re
  let P (i : J) := ‖X i‖^4+‖Y i‖^4+‖X i-Y i‖^2
  have hOne (i : J) : |E i| ≤ 3*(k:ℝ)*(P (prev i)+P i) := by
    let R := max (max ‖X (prev i)‖ ‖X i‖) (max ‖Y (prev i)‖ ‖Y i‖)
    let D := max ‖X (prev i)-Y (prev i)‖ ‖X i-Y i‖
    have hX₀ : ‖X (prev i)‖ ≤ R := (le_max_left _ _).trans (le_max_left _ _)
    have hX₁ : ‖X i‖ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    have hY₀ : ‖Y (prev i)‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hY₁ : ‖Y i‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hRpow : R^4 ≤ (‖X (prev i)‖^4+‖X i‖^4)+(‖Y (prev i)‖^4+‖Y i‖^4) := by
      apply (max_pow_le_add_pow
        ((norm_nonneg _).trans (le_max_left _ _)) ((norm_nonneg _).trans (le_max_left _ _)) 4).trans
      exact add_le_add
        (max_pow_le_add_pow (norm_nonneg _) (norm_nonneg _) 4)
        (max_pow_le_add_pow (norm_nonneg _) (norm_nonneg _) 4)
    have hDpow : D^2 ≤ ‖X (prev i)-Y (prev i)‖^2+‖X i-Y i‖^2 :=
      max_pow_le_add_pow (norm_nonneg _) (norm_nonneg _) 2
    have hk : 0 ≤ (3:ℝ)*k := by positivity
    calc
      _ ≤ 6*(k:ℝ)*R^2*D := by
        unfold E
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans
          (norm_ginibreAngularMixedCubic_sub_le _ _ _ _ hX₀ hX₁ hY₀ hY₁
            (le_max_left _ _) (le_max_right _ _))
      _ ≤ 3*(k:ℝ)*(R^4+D^2) := by
        nlinarith only [mul_nonneg hk (sq_nonneg (R^2-D))]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hk
        unfold P
        linarith only [hRpow,hDpow]
  change |∑ i : J, E i| ≤ _
  calc
    _ ≤ ∑ i : J, |E i| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ E
    _ ≤ ∑ i : J, 3*(k:ℝ)*(P (prev i)+P i) := Finset.sum_le_sum fun i _ ↦ hOne i
    _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,prev.sum_comp P]; unfold P; simp only [Finset.sum_add_distrib]; ring

theorem abs_sum_ginibreAngularMixedCubic_replace_of_memory_le
    {J : Type*} [Fintype J] (prev : J ≃ J) (X Y : J → M)
    {a K D : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (v : J → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hx : ∀ i, ‖X i‖ ≤ K*ginibreGeometricMemory prev a v i)
    (hy : ∀ i, ‖Y i‖ ≤ K*ginibreGeometricMemory prev a v i)
    (hxy : ∀ i, ‖X i-Y i‖ ≤ D*ginibreGeometricMemory prev a (fun j ↦ (v j)^2) i) :
    |∑ i : J, ((ginibreAngularMixedCubic (X (prev i)) (X i)).re -
          (ginibreAngularMixedCubic (Y (prev i)) (Y i)).re)| ≤
      6*(k:ℝ)*(2*(K/(1-a))^4+(D/(1-a))^2)*∑ i : J, (v i)^4 := by
  have hX := (sum_pow_ginibreGeometricMemory_bounds prev ha ha' hK _ v
    (fun i ↦ norm_nonneg (X i)) hv hx).2
  have hY := (sum_pow_ginibreGeometricMemory_bounds prev ha ha' hK _ v
    (fun i ↦ norm_nonneg (Y i)) hv hy).2
  have hD₂ := (sum_pow_ginibreGeometricMemory_bounds prev ha ha' hD _ (fun i ↦ (v i)^2)
    (fun i ↦ norm_nonneg (X i-Y i)) (fun i ↦ sq_nonneg _) hxy).1
  simp only [← pow_mul] at hD₂
  refine (abs_sum_ginibreAngularMixedCubic_replace_le prev X Y).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hX hY) hD₂) (by positivity)).trans_eq ?_
  ring

end NHBandPoisson
