module

public import NHBandPoisson.CrossoverCompactBridgeLogLikelihoodLimit
public import NHBandPoisson.CrossoverCompactCriticalPressureConstants

/-! At the critical filter the checked compact log-amplitude and
cubic variance give the paper's pressure plus the determinant correction. -/

@[expose] public noncomputable section

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem crossoverCompactLogAmplitudeLimit_sub_cubicVariance_critical (k : ℕ) (τ : ℝ) :
    crossoverCompactLogAmplitudeLimit k (3*τ/2) (3/2) 0-τ*crossoverCompactCriticalCubicVariance k/2=
      τ*((-14*(k:ℝ)^3+7*(k:ℝ))/48+(k:ℝ)^3/2) := by
  let s := Real.sqrt 3
  let T := 3*τ/2
  let a := ginibreAngularIncrementWeight 0
  let b := 1-a
  let d := -a/b
  let r := Real.sqrt ((b⁻¹)^2/(1-d^2))
  let v := 3*s/2
  let K := (k:ℝ)*((k:ℝ)^2-1)
  let J := 2*(k:ℝ)*((k:ℝ)^2-1)
  let C := K/2
  let U := (s/4-1/2)*(k:ℝ)^3-(k:ℝ)/16
  let P := (-14*(k:ℝ)^3+7*(k:ℝ))/48
  let W := crossoverCompactCriticalCubicVariance k
  let D := crossoverCompactGaussianQuarticMean k 0 r b⁻¹ (d*r)
  have hParameters : a=(1-s/3)/2 ∧ b=(1+s/3)/2 ∧ d=s-2 ∧ r^2=s ∧
      (b⁻¹)^2=s*(1-d^2) ∧ 0<b ∧ 0<1-d^2 := crossoverCompactCriticalAngularFilter_parameters
  obtain ⟨ha,hb,hd,hr,hi,hb₀,hd₀⟩ := hParameters
  have hQuart : (9/4)*D=U := crossoverCompactGaussianQuarticMean_critical_filter k
  have hQuartScaled : (T*(3/2))*D=τ*U := by
    calc
      _ = τ*((9/4)*D) := by unfold T; ring
      _ = _ := by rw [hQuart]
  have hMag : (9/4)*(r*b⁻¹)^2=v^2*(1-d^2) := by
    rw [mul_pow,hr,hi]
    unfold v
    ring
  have hCommScaled : (T*(3/2))*((r*b⁻¹)^2*J)=τ*(J*v^2*(1-d^2)) := by
    calc
      _ = τ*(J*((9/4)*(r*b⁻¹)^2)) := by unfold T; ring
      _ = _ := by rw [hMag]; ring
  have hdb : b*d= -a := by
    change b*(-a/b)= -a
    rw [← mul_div_assoc,mul_comm b (-a),mul_div_cancel_right₀ _ hb₀.ne']
  have hNull : a*r+b*(d*r)=0 := by
    calc
      _ = (a+b*d)*r := by ring
      _ = _ := by rw [hdb,add_neg_cancel,zero_mul]
  have hDet : (b*b⁻¹)^2+(a*r+b*(d*r))^2=1 := by
    rw [mul_inv_cancel₀ hb₀.ne',hNull]
    norm_num
  have hReal : crossoverCompactLinearActionRealLimit k T (3/2) 0 =
      τ*(U-((a*b)^2/36)*(J*v^2*(1-d^2))+(k:ℝ)^3/2) := by
    have h := crossoverCompactLinearActionRealLimit_eq_geometryConstants k T (3/2) 0
    change crossoverCompactLinearActionRealLimit k T (3/2) 0=
      (T*(3/2))*D-((1-0)/36)*((a*b)^2*((T*(3/2))*((r*b⁻¹)^2*J)))+
        ((k:ℝ)^3*T/3)*((b*b⁻¹)^2+(a*r+b*(d*r))^2) at h
    rw [h,hQuartScaled,hCommScaled,hDet]
    unfold T
    ring
  have hVar : (b⁻¹)^2/(1-d^2)=s := by rw [hi,mul_div_cancel_right₀ _ hd₀.ne']
  have hHaar : crossoverCompactHaarJacobianLimitConstant k T 0=τ*((1-b^2)*v*C/6) := by
    change (b^2-1)*(T*(((b⁻¹)^2/(1-d^2))*(-2*crossoverCompactHeatTimeCoefficient k)))=_
    rw [hVar,crossoverCompactHeatTimeCoefficient]
    unfold v T C K
    ring
  have hHeat : 2*T*crossoverCompactHeatTimeCoefficient k=τ*(C/4) := by
    rw [crossoverCompactHeatTimeCoefficient]
    unfold T C K
    ring
  have hB : b=1-(1-s/3)/2 := by change 1-a=_; rw [ha]
  have hPressure :
      U-W/2-((a*b)^2/36)*(J*v^2*(1-d^2))-(1-b^2)*v*C/6-C/4=P := by
    rw [ha,hB,hd]
    exact crossoverCompactCriticalPressure_constants k
  change crossoverCompactLogAmplitudeLimit k T (3/2) 0-τ*W/2=τ*(P+(k:ℝ)^3/2)
  rw [crossoverCompactLogAmplitudeLimit,hReal,hHaar,hHeat]
  linear_combination τ*hPressure

end NHBandPoisson
