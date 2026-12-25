module

public import NHBandPoisson.ReciprocalGaussianGammaShiftedPowerTaylor
public import NHBandPoisson.InverseQuarterTaylor

/-! The leading small-energy integral has explicit Taylor coefficients
and a remainder bound at each order. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology Nat

namespace NHBandPoisson

def reciprocalGaussianGammaTaylorCoefficient (β : ℝ) (n : ℕ) : ℝ :=
  inverseQuarterTaylorCoefficient n*Real.Gamma (3/4+(n:ℝ))/(Real.Gamma (3/4)*β^n)

theorem reciprocalGaussianGammaTaylorCoefficient_eq_shiftedPower (β : ℝ) (n : ℕ) :
    reciprocalGaussianGammaTaylorCoefficient β n = reciprocalGaussianGammaShiftedPowerCoefficient β (1/4) 0 n := by
  simp only [reciprocalGaussianGammaTaylorCoefficient,reciprocalGaussianGammaShiftedPowerCoefficient,
    inverseQuarterTaylorCoefficient,Nat.zero_add]

private theorem reciprocalGaussianGammaFactor_eq_shiftedPowerIntegral (b x : ℝ) :
    reciprocalGaussianGammaFactor b x = reciprocalGaussianGammaShiftedPowerIntegral b (1/4) 0 x := by
  unfold reciprocalGaussianGammaFactor reciprocalGaussianGammaShiftedPowerIntegral
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    unfold reciprocalGaussianGammaMomentIntegrand
    simp only [pow_zero,mul_one]
    rw [show (-1:ℝ)/4 = -(1/4:ℝ) by ring]
    exact mul_right_comm _ _ _

theorem abs_reciprocalGaussianGammaFactor_taylor_remainder_le {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x)
    (n : ℕ) :
    |reciprocalGaussianGammaFactor b x-reciprocalGaussianGammaFactor b 0*
      (∑ j ∈ Finset.range n, reciprocalGaussianGammaTaylorCoefficient (b^2) j*x^j)| ≤
      reciprocalGaussianGammaFactor b 0*|reciprocalGaussianGammaTaylorCoefficient (b^2) n| * x^n := by
  simpa only [← reciprocalGaussianGammaFactor_eq_shiftedPowerIntegral,
    ← reciprocalGaussianGammaTaylorCoefficient_eq_shiftedPower] using
    abs_reciprocalGaussianGammaShiftedPowerIntegral_taylor_remainder_le hb hx
      (p:=1/4) (by norm_num) 0 n

theorem reciprocalGaussianGammaTaylorCoefficient_eq_product {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    reciprocalGaussianGammaTaylorCoefficient β n =
      (-1:ℝ)^n*(∏ j ∈ Finset.range n, (1/4+(j:ℝ)))*
        (∏ j ∈ Finset.range n, (3/4+(j:ℝ)))/((n ! : ℝ)*β^n) := by
  have hΓ (k : ℕ) : Real.Gamma (3/4+(k:ℝ)) =
      Real.Gamma (3/4)*(∏ j ∈ Finset.range k, (3/4+(j:ℝ))) := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Nat.cast_succ,← add_assoc,Real.Gamma_add_one (by positivity),hk,Finset.prod_range_succ]
      ring
  rw [reciprocalGaussianGammaTaylorCoefficient,inverseQuarterTaylorCoefficient_eq_product,hΓ]
  have hΓ₀ : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hΓ₀,hβ.ne']

theorem reciprocalGaussianGammaTaylorCoefficient_div {β scale : ℝ} (hβ : 0 < β) (hs : 0 < scale)
    (n : ℕ) :
    reciprocalGaussianGammaTaylorCoefficient (β/scale) n =
      scale^n*reciprocalGaussianGammaTaylorCoefficient β n := by
  unfold reciprocalGaussianGammaTaylorCoefficient
  rw [div_pow]
  have hΓ : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hΓ,hβ.ne',hs.ne']

theorem tendsto_reciprocalGaussianGammaFactor_taylor_remainder {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (reciprocalGaussianGammaFactor b x-reciprocalGaussianGammaFactor b 0*
      (∑ j ∈ Finset.range n, reciprocalGaussianGammaTaylorCoefficient (b^2) j*x^j))/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (reciprocalGaussianGammaFactor b 0*reciprocalGaussianGammaTaylorCoefficient (b^2) n)) := by
  simpa only [← reciprocalGaussianGammaFactor_eq_shiftedPowerIntegral,
    ← reciprocalGaussianGammaTaylorCoefficient_eq_shiftedPower] using
    tendsto_reciprocalGaussianGammaShiftedPowerIntegral_taylor_remainder hb
      (p:=1/4) (by norm_num) 0 n

end NHBandPoisson
