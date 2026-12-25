module

public import NHBandPoisson.ReciprocalGaussianGammaFactorSlope

/-! The coefficients of the derivative of the leading gamma
integral are the termwise derivatives of its Taylor coefficients. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem reciprocalGaussianGammaFactorSlope_eq_shiftedPowerIntegral (b x : ℝ) :
    reciprocalGaussianGammaFactorSlope b x =
      (-(1/4):ℝ)*reciprocalGaussianGammaShiftedPowerIntegral b (5/4) 1 x := by
  unfold reciprocalGaussianGammaFactorSlope reciprocalGaussianGammaShiftedPowerIntegral
  rw [mul_left_comm (-(1/4):ℝ),← integral_const_mul (-(1/4):ℝ)]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun t ↦ by
    unfold reciprocalGaussianGammaFactorSlopeIntegrand reciprocalGaussianGammaMomentIntegrand
    simp only [pow_one]
    rw [show (-5:ℝ)/4 = -(5/4:ℝ) by ring,show (-1:ℝ)/4 = -(1/4:ℝ) by ring]
    ring

theorem reciprocalGaussianGammaShiftedPowerCoefficient_fiveQuarters (β : ℝ) (n : ℕ) :
    (-(1/4):ℝ)*reciprocalGaussianGammaShiftedPowerCoefficient β (5/4) 1 n =
      ((n:ℝ)+1)*reciprocalGaussianGammaTaylorCoefficient β (n+1) := by
  rw [reciprocalGaussianGammaTaylorCoefficient_eq_shiftedPower]
  unfold reciprocalGaussianGammaShiftedPowerCoefficient
  simp only [Nat.zero_add,Nat.add_comm 1 n]
  rw [← mul_div_assoc,← mul_assoc,← mul_div_assoc,← mul_assoc]
  rw [natSucc_mul_inversePowerTaylorCoefficient_succ (1/4) n,
    show (1/4:ℝ)+1 = 5/4 by norm_num]

theorem tendsto_reciprocalGaussianGammaFactorSlope_taylor_remainder {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (reciprocalGaussianGammaFactorSlope b x-reciprocalGaussianGammaFactor b 0*
      (∑ j ∈ Finset.range n, ((j:ℝ)+1)*reciprocalGaussianGammaTaylorCoefficient (b^2) (j+1)*x^j))/x^n)
      (𝓝[>] (0:ℝ)) (𝓝 (reciprocalGaussianGammaFactor b 0*
        (((n:ℝ)+1)*reciprocalGaussianGammaTaylorCoefficient (b^2) (n+1)))) := by
  let Z := reciprocalGaussianGammaFactor b 0
  let I := reciprocalGaussianGammaShiftedPowerIntegral b (5/4) 1
  let B := reciprocalGaussianGammaShiftedPowerCoefficient (b^2) (5/4) 1
  let A := reciprocalGaussianGammaTaylorCoefficient (b^2)
  let c : ℝ := -(1/4)
  have h := (tendsto_reciprocalGaussianGammaShiftedPowerIntegral_taylor_remainder hb
    (p:=5/4) (by norm_num) 1 n).const_mul c
  change Tendsto (fun x : ℝ ↦ c*((I x-Z*(∑ j ∈ Finset.range n, B j*x^j))/x^n))
    (𝓝[>] 0) (𝓝 (c*(Z*B n))) at h
  have hB (j : ℕ) : c*B j = ((j:ℝ)+1)*A (j+1) :=
    reciprocalGaussianGammaShiftedPowerCoefficient_fiveQuarters (b^2) j
  rw [← mul_left_comm Z,hB] at h
  refine h.congr fun x ↦ ?_
  have hP : c*(∑ j ∈ Finset.range n, B j*x^j) =
      ∑ j ∈ Finset.range n, ((j:ℝ)+1)*A (j+1)*x^j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc,hB]
  rw [reciprocalGaussianGammaFactorSlope_eq_shiftedPowerIntegral b x,← hP]
  change c*((I x-Z*(∑ j ∈ Finset.range n, B j*x^j))/x^n) =
    (c*I x-Z*(c*(∑ j ∈ Finset.range n, B j*x^j)))/x^n
  ring

end NHBandPoisson
