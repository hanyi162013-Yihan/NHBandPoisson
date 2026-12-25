module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailSeries
public import NHBandPoisson.ReciprocalGaussianGammaFactorLimit

/-! The scaled small-tail series has a summable real representation
with an exponentially small error after its first term. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyScaledSmallTailTerm (x : ℝ) (n : ℕ) : ℝ :=
  reciprocalSqrtSeriesCoefficient n*
    Real.exp (((poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2-
      (poissonSwitchBridgeEnergySmallTailSeriesParameter n)^2)/x)*
    reciprocalGaussianGammaFactor (poissonSwitchBridgeEnergySmallTailSeriesParameter n) x

theorem poissonSwitchBridgeEnergyScaledSmallTailTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ poissonSwitchBridgeEnergyScaledSmallTailTerm x n :=
  mul_nonneg (mul_nonneg (reciprocalSqrtSeriesCoefficient_pos n).le (Real.exp_pos _).le)
    (reciprocalGaussianGammaFactor_bounds (poissonSwitchBridgeEnergySmallTailSeriesParameter_pos n) hx).1

theorem poissonSwitchBridgeEnergyScaledSmallTailTerm_zero (x : ℝ) :
    poissonSwitchBridgeEnergyScaledSmallTailTerm x 0 =
      reciprocalGaussianGammaFactor (poissonSwitchBridgeEnergySmallTailSeriesParameter 0) x := by
  simp only [poissonSwitchBridgeEnergyScaledSmallTailTerm,reciprocalSqrtSeriesCoefficient_zero,
    sub_self,zero_div,Real.exp_zero,one_mul]

set_option maxHeartbeats 4200000 in
theorem exp_mul_poissonSwitchBridgeEnergySmallTailSeries_eq_tsum {x : ℝ} (hx : 0 < x)
    (hSum : Summable (poissonSwitchBridgeEnergyScaledSmallTailTerm x)) :
    let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal =
      K*(∑' n, poissonSwitchBridgeEnergyScaledSmallTailTerm x n) := by
  intro β K
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
  let C := reciprocalSqrtSeriesCoefficient
  let F := poissonSwitchBridgeEnergyScaledSmallTailTerm
  have hb (n : ℕ) : 0 < b n := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos n
  have hF₀ (n : ℕ) : 0 ≤ F x n := poissonSwitchBridgeEnergyScaledSmallTailTerm_nonneg hx.le n
  have hSum₀ : 0 ≤ ∑' n, F x n := tsum_nonneg hF₀
  have hEq (n : ℕ) :
      C n*(Real.exp (-(b n)^2/x)*reciprocalGaussianGammaFactor (b n) x) =
        Real.exp (-β/x)*F x n := by
    have hExp : Real.exp (-(b n)^2/x) =
        Real.exp (-β/x)*Real.exp ((β-(b n)^2)/x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hExp]
    unfold F poissonSwitchBridgeEnergyScaledSmallTailTerm
    ring
  have hC (n : ℕ) : 0 ≤ C n := (reciprocalSqrtSeriesCoefficient_pos n).le
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have he : poissonSwitchBridgeEnergySmallTailSeries x =
      ENNReal.ofReal (K*(Real.exp (-β/x)*(∑' n, F x n))) := by
    unfold poissonSwitchBridgeEnergySmallTailSeries
    change ENNReal.ofReal K*(∑' n, ENNReal.ofReal (C n)*reciprocalGaussianGammaKernel (b n) x) = _
    simp_rw [fun n ↦ reciprocalGaussianGammaKernel_eq_of_pos (hb n) hx,← ENNReal.ofReal_mul (hC _),hEq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (Real.exp_pos _).le (hF₀ n)) (hSum.mul_left _),tsum_mul_left,
      ENNReal.ofReal_mul hK]
  rw [he,ENNReal.toReal_ofReal (mul_nonneg hK (mul_nonneg (Real.exp_pos _).le hSum₀))]
  have hExp : Real.exp (β/x)*Real.exp (-β/x) = 1 := by
    rw [← Real.exp_add,show β/x + -β/x = 0 by ring,Real.exp_zero]
  symm
  calc
    K*(∑' n, F x n) = K*((Real.exp (β/x)*Real.exp (-β/x))*(∑' n, F x n)) := by rw [hExp,one_mul]
    _ = _ := by ring

theorem poissonSwitchBridgeEnergySeriesParameter_sq_sub_ge (n : ℕ) :
    let b := poissonSwitchBridgeEnergySmallTailSeriesParameter
    8*(b 0)^2*(n:ℝ) ≤ (b n)^2-(b 0)^2 := by
  intro b
  have he : b n = b 0*(4*(n:ℝ)+1) := by
    unfold b poissonSwitchBridgeEnergySmallTailSeriesParameter
    push_cast
    ring
  rw [he]
  have hd : (b 0*(4*(n:ℝ)+1))^2-(b 0)^2 =
      8*(b 0)^2*(n:ℝ)+16*(b 0)^2*(n:ℝ)^2 := by ring
  rw [hd]
  exact le_add_of_nonneg_right (by positivity)

end NHBandPoisson.PlanarPoissonSample
