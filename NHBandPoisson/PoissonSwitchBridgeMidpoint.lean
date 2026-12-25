module

public import NHBandPoisson.PoissonSwitchBridgeMarginals
public import NHBandPoisson.UnitDyadicPathLaw
public import NHBandPoisson.PoissonSwitchVariancePositive

/-! The Gaussian midpoint can be split off as an independent
scalar times the unit tent function. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace NHBandPoisson

def unitIntervalBridgeMidpoint : unitInterval :=
  unitDyadicGrid 1 1

@[simp] theorem coe_unitIntervalBridgeMidpoint : (unitIntervalBridgeMidpoint:ℝ) = 1/2 := by
  norm_num [unitIntervalBridgeMidpoint,unitDyadicGrid_val]

def unitIntervalBridgeMidpointTent : C(unitInterval, ℝ) :=
  ⟨fun t ↦ 2*min (t:ℝ) (1-(t:ℝ)),
    (continuous_subtype_val.min (continuous_const.sub continuous_subtype_val)).const_mul 2⟩

theorem unitIntervalBridgeMidpointTent_apply (t : unitInterval) :
    unitIntervalBridgeMidpointTent t = 2*min (t:ℝ) (1-(t:ℝ)) := rfl

def unitIntervalBridgeMidpointResidual (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  f-f unitIntervalBridgeMidpoint • unitIntervalBridgeMidpointTent

theorem continuous_unitIntervalBridgeMidpointResidual : Continuous unitIntervalBridgeMidpointResidual := by
  let D : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      (ContinuousMap.evalCLM ℝ unitIntervalBridgeMidpoint).smulRight unitIntervalBridgeMidpointTent
  exact D.continuous

@[simp] theorem unitIntervalBridgeMidpointResidual_apply (f : C(unitInterval, ℝ)) (t : unitInterval) :
    unitIntervalBridgeMidpointResidual f t =
      f t-unitIntervalBridgeMidpointTent t*f unitIntervalBridgeMidpoint := by
  change f t-f unitIntervalBridgeMidpoint*unitIntervalBridgeMidpointTent t = _
  rw [mul_comm (f unitIntervalBridgeMidpoint)]

theorem unitIntervalBridgeMidpointResidual_add (f : C(unitInterval, ℝ)) :
    unitIntervalBridgeMidpointResidual f+f unitIntervalBridgeMidpoint • unitIntervalBridgeMidpointTent = f := by
  unfold unitIntervalBridgeMidpointResidual
  exact sub_add_cancel _ _

private theorem midpointTent_covariance (t : unitInterval) :
    min (1/2:ℝ) (t:ℝ)-(1/2:ℝ)*(t:ℝ) = unitIntervalBridgeMidpointTent t/4 := by
  rw [unitIntervalBridgeMidpointTent_apply]
  rcases le_total (t:ℝ) (1/2) with h | h
  · rw [min_eq_right h,min_eq_left (by linarith)]
    ring
  · rw [min_eq_left h,min_eq_right (by linarith)]
    ring

namespace PlanarPoissonSample

private theorem hasGaussianLaw_poissonSwitchBrownianBridgeEval {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) (h₁ : t (Fin.last k) = 1) :
    HasGaussianLaw (poissonInterpolatedSwitchPathEval t) (poissonSwitchBrownianBridgePathLaw:Measure _) where
  aemeasurable := (continuous_poissonInterpolatedSwitchPathEval t).measurable.aemeasurable
  isGaussian_map := (poissonSwitchBrownianBridgePathLaw_gaussian_marginal t hT h₀ h₁).1

theorem covariance_poissonSwitchBrownianBridgeEval {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) (h₁ : t (Fin.last k) = 1)
    (i j : Fin (k+1)) :
    cov[fun f : C(unitInterval, ℝ) ↦ f (t i),fun f ↦ f (t j);(poissonSwitchBrownianBridgePathLaw:Measure _)] =
      poissonSwitchVarianceRate*(min (t i:ℝ) (t j:ℝ)-(t i:ℝ)*(t j:ℝ)) := by
  have h := (poissonSwitchBrownianBridgePathLaw_gaussian_marginal t hT h₀ h₁).2.2 i j
  change cov[fun x ↦ x i,fun x ↦ x j;(poissonSwitchBrownianBridgePathLaw:Measure _).map
    (poissonInterpolatedSwitchPathEval t)] = _ at h
  rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
    (continuous_poissonInterpolatedSwitchPathEval t).measurable.aemeasurable] at h
  exact h

set_option maxHeartbeats 8500000 in
theorem indepFun_poissonSwitchBrownianBridgeMidpoint_residualEval (m : ℕ) (hm : 1 ≤ m) :
    IndepFun (fun f : C(unitInterval, ℝ) ↦ f unitIntervalBridgeMidpoint)
      (unitDyadicPathEval m ∘ unitIntervalBridgeMidpointResidual) (poissonSwitchBrownianBridgePathLaw:Measure _) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let t := unitDyadicGrid m
  let j := unitDyadicInclusion hm (1:Fin 3)
  have hj : t j = unitIntervalBridgeMidpoint := unitDyadicGrid_inclusion hm 1
  let X (i : Fin (2^m+1)) (f : C(unitInterval, ℝ)) := f (t i)
  let a (i : Fin (2^m+1)) := unitIntervalBridgeMidpointTent (t i)
  let Y (i : Fin (2^m+1)) (f : C(unitInterval, ℝ)) := X i f-a i*X j f
  let D₀ : (Fin (2^m+1) → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj (R:=ℝ) j
  let D₁ : (Fin (2^m+1) → ℝ) →L[ℝ] (Fin (2^m+1) → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R:=ℝ) i-a i • ContinuousLinearMap.proj (R:=ℝ) j
  have hG := hasGaussianLaw_poissonSwitchBrownianBridgeEval t (monotone_unitDyadicGrid m)
    (unitDyadicGrid_zero m) (unitDyadicGrid_last m)
  have hX i : MemLp (X i) 2 μ := (hG.eval i).memLp_two
  have hGY : HasGaussianLaw (fun f ↦ ((fun _ : Fin 1 ↦ X j f),fun i ↦ Y i f)) μ := hG.map_fun (D₀.prod D₁)
  have hCov (i : Fin (2^m+1)) : cov[X j,Y i;μ] = 0 := by
    change cov[X j,X i-(fun f ↦ a i*X j f);μ] = 0
    rw [covariance_sub_right (hX j) (hX i) ((hX j).const_mul _),covariance_const_mul_right]
    have hK := covariance_poissonSwitchBrownianBridgeEval t (monotone_unitDyadicGrid m)
      (unitDyadicGrid_zero m) (unitDyadicGrid_last m)
    have hKi : cov[X j,X i;μ] = poissonSwitchVarianceRate*(min (t j:ℝ) (t i:ℝ)-(t j:ℝ)*(t i:ℝ)) := hK j i
    have hKj : cov[X j,X j;μ] = poissonSwitchVarianceRate*(min (t j:ℝ) (t j:ℝ)-(t j:ℝ)*(t j:ℝ)) := hK j j
    rw [hKi,hKj,hj,coe_unitIntervalBridgeMidpoint,midpointTent_covariance,min_self]
    change poissonSwitchVarianceRate*(a i/4)-a i*(poissonSwitchVarianceRate*(1/2-1/2*(1/2))) = 0
    ring
  have hI := (hGY.indepFun_of_covariance_eval (fun _ i ↦ hCov i)).comp
    (measurable_pi_apply (0:Fin 1)) (measurable_id : Measurable (id : (Fin (2^m+1) → ℝ) → _))
  have hA : (fun f : C(unitInterval, ℝ) ↦ X j f) = fun f ↦ f unitIntervalBridgeMidpoint :=
    funext fun f ↦ congrArg f hj
  have hB : (fun f i ↦ Y i f) = unitDyadicPathEval m ∘ unitIntervalBridgeMidpointResidual := by
    funext f i
    change f (t i)-a i*f (t j) = unitIntervalBridgeMidpointResidual f (t i)
    rw [unitIntervalBridgeMidpointResidual_apply,hj]
  change IndepFun (fun f ↦ X j f) (fun f i ↦ Y i f) μ at hI
  rw [hA,hB] at hI
  exact hI

theorem indepFun_poissonSwitchBrownianBridgeMidpoint_residual :
    IndepFun (fun f : C(unitInterval, ℝ) ↦ f unitIntervalBridgeMidpoint)
      unitIntervalBridgeMidpointResidual (poissonSwitchBrownianBridgePathLaw:Measure _) := by
  apply indepFun_of_unitDyadicPathEval continuous_unitIntervalBridgeMidpointResidual.measurable
  intro m
  let E (g : Fin (2^(m+1)+1) → ℝ) (i : Fin (2^m+1)) := g (unitDyadicInclusion (Nat.le_succ m) i)
  have hE : Measurable E := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have h := (indepFun_poissonSwitchBrownianBridgeMidpoint_residualEval (m+1) (by omega)).comp measurable_id hE
  have he : E ∘ (unitDyadicPathEval (m+1) ∘ unitIntervalBridgeMidpointResidual) =
      unitDyadicPathEval m ∘ unitIntervalBridgeMidpointResidual := by
    funext f i
    change unitIntervalBridgeMidpointResidual f (unitDyadicGrid (m+1) (unitDyadicInclusion (Nat.le_succ m) i)) =
      unitIntervalBridgeMidpointResidual f (unitDyadicGrid m i)
    rw [unitDyadicGrid_inclusion]
  rw [he] at h
  exact h

theorem poissonSwitchBrownianBridgePathLaw_map_midpoint :
    (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map (fun f ↦ f unitIntervalBridgeMidpoint) =
      gaussianReal 0 (poissonSwitchVarianceRate/4).toNNReal := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let t := unitDyadicGrid 1
  let j : Fin 3 := 1
  let Y (f : C(unitInterval, ℝ)) := f unitIntervalBridgeMidpoint
  have hG : HasGaussianLaw Y μ :=
    (hasGaussianLaw_poissonSwitchBrownianBridgeEval t (monotone_unitDyadicGrid 1)
      (unitDyadicGrid_zero 1) (unitDyadicGrid_last 1)).eval j
  have hMean : (∫ f, Y f ∂μ) = 0 := by
    have h := (poissonSwitchBrownianBridgePathLaw_gaussian_marginal t (monotone_unitDyadicGrid 1)
      (unitDyadicGrid_zero 1) (unitDyadicGrid_last 1)).2.1 j
    change (∫ g : Fin (2^1+1) → ℝ, g j ∂μ.map (poissonInterpolatedSwitchPathEval t)) = 0 at h
    rw [integral_map (continuous_poissonInterpolatedSwitchPathEval t).measurable.aemeasurable
      (measurable_pi_apply j).aestronglyMeasurable] at h
    exact h
  have hVar : Var[Y;μ] = poissonSwitchVarianceRate/4 := by
    have h := covariance_poissonSwitchBrownianBridgeEval t (monotone_unitDyadicGrid 1)
      (unitDyadicGrid_zero 1) (unitDyadicGrid_last 1) j j
    change cov[Y,Y;μ] = poissonSwitchVarianceRate*(min (unitIntervalBridgeMidpoint:ℝ) (unitIntervalBridgeMidpoint:ℝ)-
      (unitIntervalBridgeMidpoint:ℝ)*(unitIntervalBridgeMidpoint:ℝ)) at h
    rw [covariance_self hG.aemeasurable,coe_unitIntervalBridgeMidpoint,min_self] at h
    rw [h]
    ring
  change μ.map Y = _
  rw [hG.map_eq_gaussianReal,hMean,hVar]

end PlanarPoissonSample

end NHBandPoisson
