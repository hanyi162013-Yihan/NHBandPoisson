module

public import NHBandPoisson.RealDensityDerivativeChain
public import NHBandPoisson.ProbabilityTailDensityBehavior

/-! Every continuous derivative in a density chain of a nonnegative
law vanishes at nonpositive thresholds and at positive infinity. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson.RealDensityDerivativeChain

theorem value_eq_zero_of_nonpos {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℕ}
    (D : RealDensityDerivativeChain P m) (hP : ∀ᵐ x ∂P, 0 ≤ x) {j : ℕ} (hj : j ≤ m)
    {t : ℝ} (ht : t ≤ 0) : D.value j t = 0 := by
  apply eq_zero_on_Iic_of_continuous_of_eq_zero_on_Iio (D.bounds j hj).continuous _ t ht
  induction j with
  | zero =>
    let F (x : ℝ) := 1-P.real (Ioi x)
    have hZ (x : ℝ) (hx : x < 0) : F x = 0 := by
      have hA : Ioi x =ᵐ[P] (univ : Set ℝ) := hP.mono fun y hy ↦
        propext ⟨fun _ ↦ mem_univ y,fun _ ↦ hx.trans_le hy⟩
      unfold F
      rw [measureReal_congr hA,probReal_univ,sub_self]
    exact derivative_eq_zero_on_Iio hZ
      (hasDerivAt_cdf_of_tail_integral (D.bounds 0 (Nat.zero_le m)).continuous D.tailIntegral)
  | succ k hk =>
    exact derivative_eq_zero_on_Iio (hk (by omega)) (D.hasDeriv k (by omega))

theorem tendsto_value_atTop_zero {P : Measure ℝ} [IsProbabilityMeasure P] {m : ℕ}
    (D : RealDensityDerivativeChain P m) {j : ℕ} (hj : j ≤ m) :
    Tendsto (D.value j) atTop (𝓝 0) := by
  have hShift (a : ℝ) : Tendsto (fun x : ℝ ↦ x+a) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  induction j with
  | zero =>
    have hC : Tendsto (fun x ↦ 1-P.real (Ioi x)) atTop (𝓝 1) := by
      refine (tendsto_cdf_atTop P).congr fun x ↦ ?_
      rw [cdf_eq_real,← compl_Ioi,measureReal_compl measurableSet_Ioi,probReal_univ]
    exact tendsto_zero_of_lipschitz_derivative_of_tendsto (D.bounds 0 hj).nonneg hShift hC
      (hasDerivAt_cdf_of_tail_integral (D.bounds 0 hj).continuous D.tailIntegral) (D.bounds 0 hj).lipschitz
  | succ k hk =>
    exact tendsto_zero_of_lipschitz_derivative_of_tendsto (D.bounds (k+1) hj).nonneg hShift
      (hk (by omega)) (D.hasDeriv k (by omega)) (D.bounds (k+1) hj).lipschitz

end NHBandPoisson.RealDensityDerivativeChain
