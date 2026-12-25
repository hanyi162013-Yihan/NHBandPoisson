module

public import NHBandPoisson.InversePowerTaylor

/-! The inverse fourth-root specialization of the reciprocal-power Taylor bound. -/

@[expose] public noncomputable section

open Set
open scoped Nat

namespace NHBandPoisson

def inverseQuarterDerivativeCoefficient (n : ℕ) : ℝ :=
  inversePowerDerivativeCoefficient (1/4) n

def inverseQuarterTaylorCoefficient (n : ℕ) : ℝ :=
  inversePowerTaylorCoefficient (1/4) n

theorem inverseQuarterTaylorCoefficient_eq_product (n : ℕ) :
    inverseQuarterTaylorCoefficient n =
      (-1:ℝ)^n*(∏ j ∈ Finset.range n, (1/4+(j:ℝ)))/(n ! : ℝ) :=
  inversePowerTaylorCoefficient_eq_product (1/4) n

theorem exists_inverseQuarter_taylor_remainder (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∃ y ∈ Icc (0:ℝ) z,
      (1+z)^(-(1/4):ℝ)-(∑ j ∈ Finset.range n, inverseQuarterTaylorCoefficient j*z^j) =
        inverseQuarterTaylorCoefficient n*z^n*(1+y)^(-(1/4:ℝ)-(n:ℝ)) :=
  exists_inversePower_taylor_remainder (1/4) n hz

theorem abs_inverseQuarter_taylor_remainder_le (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |(1+z)^(-(1/4):ℝ)-(∑ j ∈ Finset.range n, inverseQuarterTaylorCoefficient j*z^j)| ≤
      |inverseQuarterTaylorCoefficient n| * z^n :=
  abs_inversePower_taylor_remainder_le (1/4) (by norm_num) n hz

end NHBandPoisson
