module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-! After taking a fixed moment root, dyadic maxima form a geometric
series on the square-root length scale. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

private theorem ginibre_sqrt_two_pow (b : ℕ) : Real.sqrt ((2:ℝ)^b)=(Real.sqrt 2)^b := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num),Real.sqrt_eq_rpow]

private theorem ginibre_quarter_two_pow (b : ℕ) :
    ((2:ℝ)^b)^(1/4:ℝ)=((2:ℝ)^(1/4:ℝ))^b := by
  rw [← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num)]

theorem exists_sum_ginibreDyadicMomentScale_le :
    ∃ C : ℝ, 0<C ∧ ∀ d : ℕ,
      (∑ b∈Finset.range (d+1), ((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b))≤
        C*Real.sqrt ((2:ℝ)^d) := by
  let ρ := (2:ℝ)^(1/4:ℝ)/Real.sqrt 2
  have hρ : 0<ρ := by unfold ρ; positivity
  have hρ₁ : ρ<1 := by
    unfold ρ
    apply (div_lt_one (by positivity)).mpr
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let C := (1-ρ)⁻¹
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro d
  let f (b : ℕ) := ((2:ℝ)^(d-b))^(1/4:ℝ)*Real.sqrt ((2:ℝ)^b)
  change (∑ b∈Finset.range (d+1), f b)≤_
  rw [← Finset.sum_range_reflect f (d+1)]
  have he (j : ℕ) (hj : j∈Finset.range (d+1)) : f (d+1-1-j)=
      Real.sqrt ((2:ℝ)^d)*ρ^j := by
    have hJ : j≤d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hD : d+1-1-j=d-j := by omega
    rw [hD]
    unfold f ρ
    rw [show d-(d-j)=j by omega,ginibre_quarter_two_pow,ginibre_sqrt_two_pow,
      ginibre_sqrt_two_pow,div_pow,← show (Real.sqrt 2)^(d-j)*(Real.sqrt 2)^j=(Real.sqrt 2)^d by
        rw [← pow_add,Nat.sub_add_cancel hJ]]
    field_simp
  rw [Finset.sum_congr rfl he,← Finset.mul_sum,mul_comm C]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have hs := (summable_geometric_of_lt_one hρ.le hρ₁).sum_le_tsum
    (Finset.range (d+1)) (fun j _ ↦ pow_nonneg hρ.le j)
  rw [tsum_geometric_of_lt_one hρ.le hρ₁] at hs
  exact hs

end NHBandPoisson
