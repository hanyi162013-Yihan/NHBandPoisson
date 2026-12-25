module

public import NHBandPoisson.CrossoverCompactFrobeniusCoordinates
public import NHBandPoisson.CrossoverCompactLogDetQuadratic

/-! The determinant quadratic is a continuous degree-two score
in the standardized adjacent Frobenius coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "V[" k "]" => (Fin k×Fin k→ℝ)

def crossoverCompactStandardizedDetQuadratic (x : V[k]×V[k]) : ℝ :=
  let a := ginibreAngularIncrementWeight 0
  let y := a • x.1+(1-a) • x.2
  (-(1/3:ℝ))*∑ i,(y i)^2

theorem continuous_crossoverCompactStandardizedDetQuadratic :
    Continuous (@crossoverCompactStandardizedDetQuadratic k) := by
  unfold crossoverCompactStandardizedDetQuadratic
  fun_prop

theorem crossoverCompactStandardizedDetQuadratic_eq (x : V[k]×V[k]) :
    crossoverCompactStandardizedDetQuadratic x=
      (-(1/3:ℝ))*ginibreHilbertSchmidtSq
        (ginibreAngularIncrementWeight 0 • crossoverCompactFrobeniusCoordinates k x.1+
          (1-ginibreAngularIncrementWeight 0) • crossoverCompactFrobeniusCoordinates k x.2) := by
  rw [← map_smul,← map_smul,← map_add,ginibreHilbertSchmidtSq_crossoverCompactFrobeniusCoordinates]
  rfl

theorem exists_norm_crossoverCompactStandardizedDetQuadratic_bounds (k : ℕ) :
    ∃ D : ℝ,0≤D ∧
      (∀ x : V[k]×V[k],‖crossoverCompactStandardizedDetQuadratic x‖≤D*‖x‖^2) ∧
      (∀ x y : V[k]×V[k],|crossoverCompactStandardizedDetQuadratic x-crossoverCompactStandardizedDetQuadratic y|≤
        D*max ‖x‖ ‖y‖*‖x-y‖) := by
  let a := ginibreAngularIncrementWeight 0
  let b := 1-a
  let U (x : V[k]×V[k]) : V[k] := a • x.1+b • x.2
  let B := |a| + |b|
  let D := (1/3:ℝ)*(k:ℝ)^2*(2*B^2)
  have hB : 0≤B := by dsimp only [B]; positivity
  have hD : 0≤D := by dsimp only [D]; positivity
  have hU (x : V[k]×V[k]) : ‖U x‖≤B*‖x‖ := by
    change ‖a • x.1+b • x.2‖≤_
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul_of_nonneg_left (show ‖x.1‖≤‖x‖ from le_max_left _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (show ‖x.2‖≤‖x‖ from le_max_right _ _) (abs_nonneg _))).trans_eq
        (by dsimp only [B]; ring)
  have hSub (x y : V[k]×V[k]) : U x-U y=U (x-y) := by
    funext i
    change a*x.1 i+b*x.2 i-(a*y.1 i+b*y.2 i)=a*(x.1 i-y.1 i)+b*(x.2 i-y.2 i)
    ring
  have hDiff (x y : V[k]×V[k]) : |crossoverCompactStandardizedDetQuadratic x-crossoverCompactStandardizedDetQuadratic y|≤
      D*max ‖x‖ ‖y‖*‖x-y‖ := by
    change |(-(1/3:ℝ))*(∑ i,(U x i)^2)-(-(1/3:ℝ))*(∑ i,(U y i)^2)|≤_
    rw [← mul_sub,abs_mul,abs_of_neg (by norm_num : -(1/3:ℝ)<0),neg_neg,← Finset.sum_sub_distrib]
    have hSite (i : Fin k×Fin k) :
        |(U x i)^2-(U y i)^2|≤(2*B*max ‖x‖ ‖y‖)*(B*‖x-y‖) := by
      rw [sq_sub_sq,abs_mul]
      have h₁ : |U x i+U y i|≤2*B*max ‖x‖ ‖y‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [← Real.norm_eq_abs,← Real.norm_eq_abs]
        have hx := ((norm_le_pi_norm (U x) i).trans (hU x)).trans
          (mul_le_mul_of_nonneg_left (le_max_left ‖x‖ ‖y‖) hB)
        have hy := ((norm_le_pi_norm (U y) i).trans (hU y)).trans
          (mul_le_mul_of_nonneg_left (le_max_right ‖x‖ ‖y‖) hB)
        exact (add_le_add hx hy).trans_eq (by ring)
      have h₂ : |U x i-U y i|≤B*‖x-y‖ := by
        rw [← Real.norm_eq_abs,← Pi.sub_apply,hSub]
        exact (norm_le_pi_norm (U (x-y)) i).trans (hU _)
      exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
    have hSum := (Finset.abs_sum_le_sum_abs (fun i ↦ (U x i)^2-(U y i)^2) Finset.univ).trans
      (Finset.sum_le_sum fun i _ ↦ hSite i)
    refine (mul_le_mul_of_nonneg_left hSum (by norm_num)).trans_eq ?_
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    dsimp only [D]
    ring
  refine ⟨D,hD,fun x ↦ ?_,hDiff⟩
  have hZero : crossoverCompactStandardizedDetQuadratic (0:V[k]×V[k])=0 := by
    simp [crossoverCompactStandardizedDetQuadratic]
  have h := hDiff x 0
  rw [hZero,sub_zero,norm_zero,max_eq_left (norm_nonneg x),sub_zero,← Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end NHBandPoisson
