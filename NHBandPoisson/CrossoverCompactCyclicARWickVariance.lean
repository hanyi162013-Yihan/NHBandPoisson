module

public import NHBandPoisson.CrossoverCompactCyclicARReadout
public import NHBandPoisson.CrossoverCompactPeriodizedCubicLimit
public import NHBandPoisson.CrossoverCompactWickGaussianLimit
public import NHBandPoisson.CrossoverCompactCriticalPressureConstants
public import NHBandPoisson.CrossoverCompactCriticalFilterVariance

/-! Evaluating the scalar lag covariance of the full periodized
AR filter identifies the Gaussian variance in the compact Wick limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace NHBandPoisson

local notation "I[" k "]" => Fin k×Fin k

private theorem crossoverScalarFilterLagCovariance_zero_eq_variance (L : ℕ) (w : ℕ→ℝ) :
    crossoverScalarFilterLagCovariance L w 0=crossoverScalarFilterVariance L w := by
  unfold crossoverScalarFilterLagCovariance crossoverScalarFilterVariance
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ w j^2) L]
  apply Finset.sum_congr rfl
  intro j hj
  rw [add_zero,Nat.mod_eq_of_lt (Finset.mem_range.mp hj),pow_two]

set_option maxHeartbeats 10000000 in
theorem tendsto_integral_sq_crossoverCompactWickScore_critical (k : ℕ)
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 0))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ ∫ x,(crossoverCompactWickScore (crossoverCompactHermitianBasis k)
      (crossoverScalarARWeight (q n) (L n)) (L n) x)^2
      ∂Measure.pi (fun _ : Fin (L n)×I[k] ↦ gaussianReal 0 1))
      atTop (𝓝 (crossoverCompactCriticalCubicVariance k)) := by
  let N n := L n-1
  let r n := crossoverScalarARParameter (q n)
  let r₀ := crossoverScalarARParameter 0
  let W n := crossoverScalarARWeight (q n) (N n+1)
  let V n := crossoverScalarFilterVariance (N n+1) (W n)
  let D := (((k:ℝ)^3+k)/2)/(54:ℝ)^2
  have h₀ : (0:ℝ)≤1-δ := by linarith only [hδ₁]
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [(tendsto_atTop.1 hL) (j+1)] with n hn
    unfold N
    omega
  have hR : Tendsto r atTop (𝓝 r₀) :=
    (continuousAt_crossoverScalarARParameter (by norm_num) hδ hδ₁ h₀).tendsto.comp hq
  have hR₀ : |r₀|<1 :=
    (crossoverScalarAR_coefficients (by norm_num) hδ hδ₁ h₀).2.1.trans_lt (by linarith only [hδ])
  have hRne : r₀≠0 := by
    unfold r₀
    rw [crossoverScalarARParameter_critical]
    have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
    intro h
    nlinarith
  have hV : Tendsto V atTop (𝓝 (crossoverScalarInfiniteVariance 0)) := by
    have h := tendsto_crossoverScalarAR_lag_covariance hδ hδ₁ (by norm_num) h₀ q hq hBulk N hN 0
    simpa only [pow_zero,one_mul,crossoverScalarFilterLagCovariance_zero_eq_variance,V,W] using h
  have hPlus : Tendsto (fun n ↦ N n+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) hN
  have hDen := (tendsto_pow_varying_crossoverCompact hR hR₀ hPlus).const_add (1:ℝ)
  rw [add_zero] at hDen
  have hC := tendsto_crossoverCompactPeriodizedCubicCrossing hR hR₀ hRne hN
  have hMom := (((hV.div hDen one_ne_zero).pow 3).mul hC).const_mul D
  have hLimit : D*((crossoverScalarInfiniteVariance 0/1)^3*(4*(1-r₀)*(1-r₀^2)^2/(1+r₀+r₀^2)))=
      crossoverCompactCriticalCubicVariance k := by
    rw [div_one,crossoverScalarInfiniteVariance_critical]
    have h : r₀=Real.sqrt 3-2 := crossoverScalarARParameter_critical
    rw [h]
    let s := Real.sqrt 3
    let z := s-2
    let v := 3*s/2
    have hp : (v^3/(54:ℝ)^2)*(4*(1-z)*(1-z^2)^2/(1+z+z^2))=s/2-5/6 :=
      crossoverCompactCubicCrossing_critical_scalar
    change D*(v^3*(4*(1-z)*(1-z^2)^2/(1+z+z^2)))=_
    calc
      _ = (((k:ℝ)^3+k)/2)*((v^3/(54:ℝ)^2)*(4*(1-z)*(1-z^2)^2/(1+z+z^2))) := by
        unfold D
        ring
      _ = _ := by rw [hp,crossoverCompactCriticalCubicVariance]; exact mul_comm _ _
  rw [hLimit] at hMom
  refine hMom.congr' ?_
  filter_upwards [hBulk,(tendsto_atTop.1 hL) 2] with n hn hLn
  have hEq : L n=N n+1 := by unfold N; omega
  have hPos : 0<N n := by unfold N; omega
  have hRn : |r n|<1 :=
    (crossoverScalarAR_coefficients hn.1 hδ hδ₁ hn.2).2.1.trans_lt (by linarith only [hδ])
  rw [hEq]
  rw [integral_sq_crossoverCompactWickScore_cyclic,
    sum_crossoverCompactCyclicWickCrossing_AR (q n) (N n) hPos hRn]
  rfl

theorem tendstoInDistribution_crossoverCompactWickScore_critical (k : ℕ) (hk : 0<k)
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (q : ℕ→ℝ) (hq : Tendsto q atTop (𝓝 0))
    (hBulk : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ) (L : ℕ→ℕ) (hL : Tendsto L atTop atTop) :
    TendstoInDistribution
      (fun n ↦ crossoverCompactWickScore (crossoverCompactHermitianBasis k)
        (crossoverScalarARWeight (q n) (L n)) (L n))
      atTop (id : ℝ→ℝ) (fun n ↦ Measure.pi (fun _ : Fin (L n)×I[k] ↦ gaussianReal 0 1))
      (gaussianReal 0 (crossoverCompactCriticalCubicVariance k).toNNReal) := by
  have h₀ : (0:ℝ)≤1-δ := by linarith only [hδ₁]
  let : Nonempty I[k] := ⟨⟨⟨0,hk⟩,⟨0,hk⟩⟩⟩
  obtain ⟨σ,hG,hM⟩ := exists_gaussianLimit_and_secondMoment_crossoverCompactWickScore
    (crossoverCompactHermitianBasis k) hδ hδ₁ (by norm_num) h₀ q hq hBulk L hL
  have h := tendsto_integral_sq_crossoverCompactWickScore_critical k hδ hδ₁ q hq hBulk L hL
  have hσ : (σ:ℝ)=crossoverCompactCriticalCubicVariance k := tendsto_nhds_unique hM h
  have hEq : σ=(crossoverCompactCriticalCubicVariance k).toNNReal := by
    apply NNReal.eq
    rw [hσ,Real.coe_toNNReal _ (crossoverCompactCriticalCubicVariance_nonneg k)]
  rwa [← hEq]

end NHBandPoisson
