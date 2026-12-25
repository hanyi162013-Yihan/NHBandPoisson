module

public import NHBandPoisson.CrossoverCompactPeriodizedCubic
public import NHBandPoisson.CrossoverCompactVaryingGeometricLimits

/-! The cyclic Gaussian lag sum converges to the two-sided
geometric covariance sum, allowing the filter parameter to vary. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology Matrix

namespace NHBandPoisson

private theorem crossoverCompactCubicLongRun_eq (r : ℝ) (hr : |r|<1) (hne : r≠0) :
    crossoverCompactCubicCrossing 1 r r 1+(12-6*(r+r⁻¹))*(2*(r^3/(1-r^3)))=
      4*(1-r)*(1-r^2)^2/(1+r+r^2) := by
  have hr₃ : |r^3|<1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr (by decide)
  have h := crossoverCompactCubicCrossing_total r hr
  have hSum : (∑' n : ℕ,crossoverCompactCubicCrossing (r^(n+1)) (r^(n+2)) (r^n) (r^(n+1)))=
      (-6*r^2*(1-r)^2)*(1-r^3)⁻¹ := by
    rw [show (fun n : ℕ ↦ crossoverCompactCubicCrossing (r^(n+1)) (r^(n+2)) (r^n) (r^(n+1)))=_
      from funext (crossoverCompactCubicCrossing_lag r),tsum_mul_left,tsum_geometric_of_abs_lt_one hr₃]
  rw [hSum] at h
  rw [← h]
  have hInv : r⁻¹*r^3=r^2 := by
    rw [show r^3=r*r^2 by ring,← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  have hCoeff : (12-6*(r+r⁻¹))*r^3=(-6*r^2*(1-r)^2) := by
    calc
      _ = 12*r^3-6*r^4-6*(r⁻¹*r^3) := by ring
      _ = _ := by rw [hInv]; ring
  have hExpr : (12-6*(r+r⁻¹))*(2*(r^3/(1-r^3)))=
      2*((12-6*(r+r⁻¹))*r^3)*(1-r^3)⁻¹ := by ring
  rw [hExpr,hCoeff]
  ring

set_option maxHeartbeats 5200000 in
theorem tendsto_crossoverCompactPeriodizedCubicCrossing {r : ℕ→ℝ} {r₀ : ℝ}
    (hr : Tendsto r atTop (𝓝 r₀)) (hr₀ : |r₀|<1) (hne : r₀≠0)
    {N : ℕ→ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n ↦ crossoverCompactPeriodizedCubicCrossing (r n) (N n))
      atTop (𝓝 (4*(1-r₀)*(1-r₀^2)^2/(1+r₀+r₀^2))) := by
  let x (n h : ℕ) := crossoverCompactPeriodizedAR (r n) (N n+1) h
  let S (n : ℕ) := ∑ h∈Finset.range (N n),(r n)^(h+1)
  let P (n : ℕ) := ∑ h∈Finset.range (N n),((r n)^3)^(h+1)
  let e (n : ℕ) := r n+(r n)⁻¹
  let e₀ := r₀+r₀⁻¹
  have hNp : Tendsto (fun n ↦ N n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hN
  have hNm : Tendsto (fun n ↦ N n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [(tendsto_atTop.1 hN) (j+1)] with n hn
    omega
  have hPlus := tendsto_pow_varying_crossoverCompact hr hr₀ hNp
  have hMinus := tendsto_pow_varying_crossoverCompact hr hr₀ hNm
  have hBase := tendsto_pow_varying_crossoverCompact hr hr₀ hN
  have hX₀ : Tendsto (fun n ↦ x n 0) atTop (𝓝 1) := by
    simpa only [x,crossoverCompactPeriodizedAR,pow_zero,Nat.sub_zero,add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add hPlus
  have hX₁ : Tendsto (fun n ↦ x n 1) atTop (𝓝 r₀) := by
    simpa only [x,crossoverCompactPeriodizedAR,pow_one,Nat.add_sub_cancel,add_zero] using hr.add hBase
  have hS : Tendsto S atTop (𝓝 (r₀/(1-r₀))) := tendsto_sum_range_geometric_succ_varying hr hr₀ hN
  have hr₃ : |r₀^3|<1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hr₀ (by decide)
  have hP : Tendsto P atTop (𝓝 (r₀^3/(1-r₀^3))) :=
    tendsto_sum_range_geometric_succ_varying (hr.pow 3) hr₃ hN
  have he : Tendsto e atTop (𝓝 e₀) := hr.add (hr.inv₀ hne)
  let F (u : Fin 8→ℝ) : ℝ :=
    crossoverCompactCubicCrossing (u 0) (u 1) (u 1) (u 0)+
      (12-6*u 2)*(2*u 3+6*u 5*u 4)+(8-2*u 2)*u 6*(1-(u 7)^2)^2*(2*u 4)
  let u (n : ℕ) : Fin 8→ℝ := ![x n 0,x n 1,e n,P n,S n,(r n)^(N n+1),(r n)^(N n-1),r n]
  let u₀ : Fin 8→ℝ := ![1,r₀,e₀,r₀^3/(1-r₀^3),r₀/(1-r₀),0,0,r₀]
  have hF : Continuous F := by unfold F crossoverCompactCubicCrossing; fun_prop
  have hu : Tendsto u atTop (𝓝 u₀) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact hX₀
    · exact hX₁
    · exact he
    · exact hP
    · exact hS
    · exact hPlus
    · exact hMinus
    · exact hr
  have hFinal : F u₀=4*(1-r₀)*(1-r₀^2)^2/(1+r₀+r₀^2) := by
    change crossoverCompactCubicCrossing 1 r₀ r₀ 1+
      (12-6*e₀)*(2*(r₀^3/(1-r₀^3))+6*0*(r₀/(1-r₀)))+
        (8-2*e₀)*0*(1-r₀^2)^2*(2*(r₀/(1-r₀)))=_
    simpa only [mul_zero,zero_mul,add_zero,e₀] using crossoverCompactCubicLongRun_eq r₀ hr₀ hne
  have h := hF.continuousAt.tendsto.comp hu
  rw [hFinal] at h
  refine h.congr' ?_
  filter_upwards [hr.eventually_ne hne] with n hn
  exact (crossoverCompactPeriodizedCubicCrossing_eq (r n) hn (N n)).symm

end NHBandPoisson
