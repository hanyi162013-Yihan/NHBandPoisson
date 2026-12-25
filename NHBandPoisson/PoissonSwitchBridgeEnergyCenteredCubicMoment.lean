module

public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredRemainderMoments
public import NHBandPoisson.PoissonSwitchBridgeSinePowerSums
public import NHBandPoisson.StandardGaussianSquareGammaLaw
public import NHBandPoisson.RealShapeGammaCentralMoments

/-! The omitted centered energy has an exact cubic moment, obtained
by summing the centered cubic moments of its independent squared modes. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

theorem integral_standardGaussian_centered_square_cube :
    (∫ x, (x^2-1)^3 ∂gaussianReal 0 1) = 8 := by
  have hX : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const _
  have hG : Measurable (fun x : ℝ ↦ (x-1)^3) := (measurable_id.sub_const _).pow_const _
  change (∫ x, (fun y : ℝ ↦ (y-1)^3) (x^2) ∂gaussianReal 0 1) = _
  rw [← integral_map hX.aemeasurable hG.aestronglyMeasurable,standardGaussian_map_square_eq_gamma]
  have h := (integral_realShapeGamma_centered_cube_and_fourth
    (a:=1/2) (θ:=2) (by norm_num) (by norm_num)).1
  norm_num [one_div] at h ⊢
  exact h

theorem standardGaussianCenteredSquareFourthMoment_eq :
    standardGaussianCenteredSquareFourthMoment = 60 := by
  have hX : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const _
  have hG : Measurable (fun x : ℝ ↦ (x-1)^4) := (measurable_id.sub_const _).pow_const _
  change (∫ x, (fun y : ℝ ↦ (y-1)^4) (x^2) ∂gaussianReal 0 1) = _
  rw [← integral_map hX.aemeasurable hG.aestronglyMeasurable,standardGaussian_map_square_eq_gamma]
  have h := (integral_realShapeGamma_centered_cube_and_fourth
    (a:=1/2) (θ:=2) (by norm_num) (by norm_num)).2
  norm_num [one_div] at h ⊢
  exact h

theorem integral_cube_poissonSwitchBridgeCenteredSineSquare (k : ℕ) :
    (∫ f, (poissonSwitchBridgeCenteredSineSquare k f)^3
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) =
      8*(poissonSwitchBridgeSineVariance k)^3 := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let Z := poissonSwitchBridgeStandardSineCoordinate k
  let v := poissonSwitchBridgeSineVariance k
  have hv : 0 < v := poissonSwitchBridgeSineVariance_pos k
  have hE (f : C(unitInterval, ℝ)) :
      poissonSwitchBridgeCenteredSineSquare k f = v*((Z f)^2-1) := by
    unfold poissonSwitchBridgeCenteredSineSquare Z poissonSwitchBridgeStandardSineCoordinate
    rw [mul_pow,inv_pow,Real.sq_sqrt hv.le]
    change _ = v*(v⁻¹*(unitIntervalSineCoordinate k f)^2-1)
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul,mul_one]
  have hG : Measurable (fun x : ℝ ↦ (x^2-1)^3) := by fun_prop
  simp_rw [hE, mul_pow, integral_const_mul]
  change v^3*(∫ f, (fun x : ℝ ↦ (x^2-1)^3) (Z f) ∂μ) = _
  rw [← integral_map (measurable_poissonSwitchBridgeStandardSineCoordinate k).aemeasurable hG.aestronglyMeasurable,
    map_poissonSwitchBridgeStandardSineCoordinate,integral_standardGaussian_centered_square_cube,mul_comm]

theorem integral_cube_poissonSwitchBridgeCenteredEnergyBlock (N M : ℕ) :
    (∫ f, (poissonSwitchBridgeCenteredEnergyBlock N M f)^3
      ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) =
      ∑ k ∈ Finset.range M, 8*poissonSwitchBridgeSineVariance (N+k)^3 := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let X (i : ℕ) := poissonSwitchBridgeCenteredSineSquare (N+i)
  let B (M : ℕ) := poissonSwitchBridgeCenteredEnergyBlock N M
  have hX₄ (k : ℕ) : MemLp (X k) 4 μ := (memLp_four_and_centered_sine_moments (N+k)).1
  have hX₀ (k : ℕ) : (∫ f, X k f ∂μ) = 0 := (memLp_four_and_centered_sine_moments (N+k)).2.1
  have hB (M : ℕ) : B M = ∑ i ∈ Finset.range M, X i := by
    funext f
    simp only [B,X,poissonSwitchBridgeCenteredEnergyBlock,Finset.sum_apply]
  have hB₄ (M : ℕ) : MemLp (B M) 4 μ := by
    have he : B M = fun f ↦ ∑ i ∈ Finset.range M, X i f := by
      funext f
      rw [hB, Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum _ fun k _ ↦ hX₄ k
  have hB₀ (M : ℕ) : (∫ f, B M f ∂μ) = 0 := by
    unfold B
    change (∫ f, ∑ k ∈ Finset.range M, X k f ∂μ) = 0
    rw [integral_finsetSum _ (fun k _ ↦ (hX₄ k).integrable (by norm_num))]
    simp only [hX₀, Finset.sum_const_zero]
  induction M with
  | zero => simp [poissonSwitchBridgeCenteredEnergyBlock]
  | succ M ih =>
    have he (f : C(unitInterval, ℝ)) : B (M+1) f = B M f+X M f := by
      unfold B X poissonSwitchBridgeCenteredEnergyBlock
      rw [Finset.sum_range_succ]
    change (∫ f, (B (M+1) f)^3 ∂μ) = _
    simp_rw [he]
    rw [integral_cube_add_of_indepFun_zero_mean (measurable_poissonSwitchBridgeCenteredEnergyBlock N M)
      (measurable_poissonSwitchBridgeCenteredSineSquare (N+M))
      (indepFun_poissonSwitchBridgeCenteredEnergyBlock_next N M)
      (hB₄ M) (hX₄ M) (hB₀ M) (hX₀ M)]
    change (∫ f, (poissonSwitchBridgeCenteredEnergyBlock N M f)^3 ∂μ)+
      _ = _
    rw [ih, integral_cube_poissonSwitchBridgeCenteredSineSquare, Finset.sum_range_succ]

theorem integral_cube_poissonSwitchBridgeEnergy_centered_remainder (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-
      poissonSwitchBridgeEnergyOmittedMean N
    (∫ f, (D f)^3 ∂μ) = 8*poissonSwitchBridgeSineVariancePowerTail 3 N := by
  intro μ D
  let B := poissonSwitchBridgeCenteredEnergyBlock N
  let b := poissonSwitchVarianceRate/6
  let E := unitIntervalPathEnergy
  have hb : 0 ≤ b := div_nonneg poissonSwitchVarianceRate_pos.le (by norm_num)
  have hI : Integrable (fun f ↦ 1+(E f+b)^4) μ :=
    (integrable_const _).add (integrable_poissonSwitchBridgeEnergy_add_const_fourth b hb)
  have hDom (M : ℕ) (f : C(unitInterval, ℝ)) : ‖(B M f)^3‖ ≤ 1+(E f+b)^4 := by
    have hB : |B M f| ≤ E f+b := abs_poissonSwitchBridgeCenteredEnergyBlock_le N M f
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hB 4
    rw [norm_pow,Real.norm_eq_abs]
    rcases le_or_gt |B M f| 1 with h | h
    · exact ((pow_le_pow_left₀ (abs_nonneg _) h 3).trans_eq (one_pow _)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hL : |B M f|^3 ≤ |B M f|^4 := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) h.le
      exact (hL.trans h4).trans (le_add_of_nonneg_left zero_le_one)
  have hT : Tendsto (fun M ↦ ∫ f, (B M f)^3 ∂μ) atTop (𝓝 (∫ f, (D f)^3 ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ (fun M ↦
      ((measurable_poissonSwitchBridgeCenteredEnergyBlock N M).pow_const 3).aestronglyMeasurable)
      hI (fun M ↦ ae_of_all _ (hDom M))
      (ae_of_all _ fun f ↦ (tendsto_poissonSwitchBridgeCenteredEnergyBlock N f).pow 3)
  have hS := (summable_poissonSwitchBridgeSineVariance_pow_tail (q:=3) (by decide) N).hasSum.tendsto_sum_nat.const_mul (8:ℝ)
  apply tendsto_nhds_unique hT
  refine hS.congr fun M ↦ ?_
  rw [Finset.mul_sum]
  exact (integral_cube_poissonSwitchBridgeCenteredEnergyBlock N M).symm

end NHBandPoisson.PlanarPoissonSample
