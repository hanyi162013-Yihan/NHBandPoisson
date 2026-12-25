module

public import NHBandPoisson.PoissonSwitchBridgeEnergyQuadratureCubic

/-! The quadrature underestimates the omitted mean and the sixth
power sum. Both defects have positive squared-polynomial formulas. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

local notation "S" => poissonSwitchBridgeSineVariancePowerTail
local notation "node" => poissonSwitchBridgeEnergyQuadratureNode
local notation "weight" => poissonSwitchBridgeEnergyQuadratureWeight

def poissonSwitchBridgeEnergyTwoGammaShift (N : ℕ) : ℝ :=
  poissonSwitchBridgeEnergyOmittedMean N -
    (weight N false/node N false+weight N true/node N true)

theorem poissonSwitchBridgeEnergyTwoGammaShift_nonneg (N : ℕ) :
    0 ≤ poissonSwitchBridgeEnergyTwoGammaShift N := by
  let A := poissonSwitchBridgeEnergyQuadratureSlope N
  let B := poissonSwitchBridgeEnergyQuadratureConstant N
  let P := poissonSwitchBridgeEnergyQuadraturePolynomial N
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let a := 2*A*B/B^2
  let b := -(A^2+2*B)/B^2
  let c := 2*A/B^2
  let d := -1/B^2
  let f (t : ℝ) := a+b*t+c*t^2+d*t^3
  have hB : 0 < B := poissonSwitchBridgeEnergyQuadratureConstant_pos N
  have hPoly (t : ℝ) : 1-t*f t = (P t)^2/B^2 := by
    change 1-t*(a+b*t+c*t^2+d*t^3) = (t^2-A*t+B)^2/B^2
    unfold a b c d
    field_simp [hB.ne']
    ring
  obtain ⟨hL,hLm,hmU,hFac⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  change ∀ t : ℝ, P t = (t-node N false)*(t-node N true) at hFac
  have hU : 0 < node N true := hL.trans (hLm.trans hmU)
  have hl : f (node N false) = 1/node N false := by
    have h := hPoly (node N false)
    change 1-node N false*f (node N false) = (P (node N false))^2/B^2 at h
    rw [hFac,sub_self,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at h
    apply (eq_div_iff hL.ne').mpr
    linarith [mul_comm (node N false) (f (node N false))]
  have hu : f (node N true) = 1/node N true := by
    have h := hPoly (node N true)
    change 1-node N true*f (node N true) = (P (node N true))^2/B^2 at h
    rw [hFac,sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div] at h
    apply (eq_div_iff hU.ne').mpr
    linarith [mul_comm (node N true) (f (node N true))]
  have hx (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos _
  obtain ⟨hI,hSum⟩ := summable_and_tsum_poissonSwitchBridgeSine_weighted_cubic N a b c d
  have hI' : Summable (fun k ↦ x k) := by
    simpa only [pow_one] using summable_poissonSwitchBridgeSineVariance_pow_tail (q:=1) (by decide) N
  have hPoint (k : ℕ) : (x k)^2*f (x k) ≤ x k := by
    have h := mul_nonneg (hx k).le (show 0 ≤ (P (x k))^2/B^2 by positivity)
    rw [← hPoly] at h
    nlinarith
  have hQ := poissonSwitchBridgeEnergyQuadrature_exact_cubic N a b c d
  change weight N false*f (node N false)+weight N true*f (node N true) = _ at hQ
  rw [hl,hu,mul_one_div,mul_one_div] at hQ
  have h := hI.tsum_le_tsum hPoint hI'
  change (∑' k, (x k)^2*f (x k)) ≤ ∑' k, x k at h
  change (∑' k, (x k)^2*f (x k)) = _ at hSum
  rw [hSum,← hQ,← poissonSwitchBridgeEnergyOmittedMean_eq_tsum] at h
  exact sub_nonneg.mpr h

def poissonSwitchBridgeEnergyQuadratureSixthDefect (N : ℕ) : ℝ :=
  S 6 N-poissonSwitchBridgeEnergyQuadratureMoment N 4

theorem poissonSwitchBridgeEnergyQuadratureMoment_four_eq (N : ℕ) :
    let A := poissonSwitchBridgeEnergyQuadratureSlope N
    let B := poissonSwitchBridgeEnergyQuadratureConstant N
    poissonSwitchBridgeEnergyQuadratureMoment N 4 =
      2*A*S 5 N-(A^2+2*B)*S 4 N+2*A*B*S 3 N-B^2*S 2 N := by
  intro A B
  let P := poissonSwitchBridgeEnergyQuadraturePolynomial N
  let f (t : ℝ) := -B^2+(2*A*B)*t+(-(A^2+2*B))*t^2+(2*A)*t^3
  have he (t : ℝ) : t^4-(P t)^2 = f t := by
    change t^4-(t^2-A*t+B)^2 = _
    unfold f
    ring
  obtain ⟨_,_,_,hFac⟩ := poissonSwitchBridgeEnergyQuadrature_nodes N
  change ∀ t : ℝ, P t = (t-node N false)*(t-node N true) at hFac
  have hL : f (node N false) = (node N false)^4 := by
    rw [← he,hFac,sub_self,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  have hU : f (node N true) = (node N true)^4 := by
    rw [← he,hFac,sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
  have hQ := poissonSwitchBridgeEnergyQuadrature_exact_cubic N (-B^2) (2*A*B) (-(A^2+2*B)) (2*A)
  change weight N false*f (node N false)+weight N true*f (node N true) = _ at hQ
  rw [hL,hU] at hQ
  unfold poissonSwitchBridgeEnergyQuadratureMoment
  rw [hQ]
  ring

theorem poissonSwitchBridgeEnergyQuadratureSixthDefect_eq_tsum (N : ℕ) :
    poissonSwitchBridgeEnergyQuadratureSixthDefect N =
      ∑' k : ℕ, (poissonSwitchBridgeSineVariance (N+k))^2*
        (poissonSwitchBridgeEnergyQuadraturePolynomial N (poissonSwitchBridgeSineVariance (N+k)))^2 := by
  let A := poissonSwitchBridgeEnergyQuadratureSlope N
  let B := poissonSwitchBridgeEnergyQuadratureConstant N
  let P := poissonSwitchBridgeEnergyQuadraturePolynomial N
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let a := -B^2
  let b := 2*A*B
  let c := -(A^2+2*B)
  let d := 2*A
  let f (t : ℝ) := a+b*t+c*t^2+d*t^3
  have he (t : ℝ) : t^4-(P t)^2 = f t := by
    change t^4-(t^2-A*t+B)^2 = a+b*t+c*t^2+d*t^3
    unfold a b c d
    ring
  obtain ⟨hF,hSum⟩ := summable_and_tsum_poissonSwitchBridgeSine_weighted_cubic N a b c d
  have h₆ := summable_poissonSwitchBridgeSineVariance_pow_tail (q:=6) (by decide) N
  have hEq (k : ℕ) : (x k)^2*(P (x k))^2 = (x k)^6-(x k)^2*f (x k) := by
    rw [← he]
    ring
  change S 6 N-poissonSwitchBridgeEnergyQuadratureMoment N 4 = ∑' k, (x k)^2*(P (x k))^2
  simp_rw [hEq]
  rw [h₆.tsum_sub hF,hSum,poissonSwitchBridgeEnergyQuadratureMoment_four_eq]
  change S 6 N-_ = S 6 N-_
  unfold a b c d
  ring

theorem poissonSwitchBridgeEnergyQuadratureSixthDefect_nonneg (N : ℕ) :
    0 ≤ poissonSwitchBridgeEnergyQuadratureSixthDefect N := by
  rw [poissonSwitchBridgeEnergyQuadratureSixthDefect_eq_tsum]
  exact tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

end NHBandPoisson.PlanarPoissonSample
