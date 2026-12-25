module

public import NHBandPoisson.GinibreAngularPolynomialSubstitution
public import NHBandPoisson.GinibreAngularExponentialDeviation

/-! The local angular logarithm has the stated cubic expansion with uniform fourth-order error. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ

theorem exists_norm_ginibreAngularLogExpansion_le (hk : 0 < k) :
    ∃ δ > 0, ∃ C > 0, ∀ (X Y : M) (r : ℝ), 0 ≤ r → r ≤ δ →
      ginibreMatrixOperatorNorm X ≤ r → ginibreMatrixOperatorNorm Y ≤ r →
      ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      let Γ := (1:M)+ginibreAngularExponentialDeviation X Y
      ‖Complex.log Γ.det+(q:ℂ)*(Γ⁻¹-1).trace-
        (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+
          ginibreAngularLogCubic q X Y)‖ ≤ C*r^4 := by
  obtain ⟨r₀,hr₀,hLog⟩ := exists_norm_ginibreAngularLog_sub_cubicInDeviation_le (k:=k)
  let e := Real.exp 1
  let d := 3+e
  let δ := min 1 (r₀/d)
  let C := 4*(k:ℝ)^5*d^4+2*(k:ℝ)*(e+(d^2+2*d)+(d^3+d^2+d))
  have hd : 0 < d := by positivity
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hC : 0 < C := by positivity
  refine ⟨δ,lt_min zero_lt_one (div_pos hr₀ hd),C,hC,?_⟩
  intro X Y r hr hrδ hx hy q hq hq' Γ
  let E := ginibreAngularExponentialDeviation X Y
  have hr1 : r ≤ 1 := hrδ.trans (min_le_left _ _)
  obtain ⟨hA,hB,hC'⟩ := norm_ginibreAngularDeviation_coefficients_le hk X Y hr hx hy
  have hRem := norm_ginibreAngularExponentialDeviation_sub_cubic_le hk X Y hr hr1 hx hy
  have hCC := norm_ginibreAngularCubic_components_le E _ _ _ hr hr1 (Real.exp_nonneg 1) hA hB hC' hRem
  have hNorm := (norm_le_ginibreMatrixOperatorNorm E).trans hCC.1
  have hRad : d*r ≤ r₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hd).mp (hrδ.trans (min_le_right _ _))
  have hTaylor := hLog E (hNorm.trans hRad) q hq hq'
  have hSub := norm_ginibreAngularLogCubic_substitution_le E X Y q hr hr1 (Real.exp_nonneg 1) hq hq' hA hB hC' hRem
  calc
    _ ≤ ‖Complex.log Γ.det+(q:ℂ)*(Γ⁻¹-1).trace-ginibreAngularLogCubicInDeviation q E‖+
        ‖ginibreAngularLogCubicInDeviation q E-
          (ginibreAngularLogLinear q X Y+ginibreAngularLogQuadratic q X Y+
            ginibreAngularLogCubic q X Y)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (4*(k:ℝ)^5)*(d*r)^4+
        (2*(k:ℝ)*(e+(d^2+2*d)+(d^3+d^2+d)))*r^4 := by
      apply add_le_add _ hSub
      exact hTaylor.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hNorm _) (by positivity))
    _ = _ := by unfold C; ring

end NHBandPoisson
