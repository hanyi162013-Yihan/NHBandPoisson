module

public import NHBandPoisson.PoissonSwitchBridgeRangeMean
public import NHBandPoisson.ExponentialLinearTailIntegral
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Probability.Moments.Variance

/-! The squared range tail can be integrated term by term. Its
absolute integral majorant is a multiple of the convergent zeta series. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem ae_poissonSwitchBrownianBridgeRangeLaw_pos :
    ∀ᵐ x ∂(poissonSwitchBrownianBridgeRangeLaw : Measure ℝ), 0 < x := by
  let G := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
  have hTail : G (Ioi 0) = 1 := by
    apply (ENNReal.toReal_eq_one_iff _).mp
    rw [← measureReal_def,measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi]
    simp [poissonSwitchBridgeKuiperTail]
  rw [ae_iff]
  change G (Ioi 0)ᶜ = 0
  rw [measure_compl measurableSet_Ioi (measure_ne_top _ _),measure_univ,hTail,tsub_self]

theorem measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi_le {x : ℝ} (hx : 0 ≤ x) :
    (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ).real (Ioi x) ≤
      2*switchBridgeGaussianKernel (x/2) := by
  let Q := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  let U := (poissonSwitchBrownianBridgeUpperMaximumLaw : Measure ℝ)
  let Y (p : ℝ × ℝ) := p.1+p.2
  let A : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi (x/2)
  let B : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioi (x/2)
  have hY : Measurable Y := measurable_fst.add measurable_snd
  have hA : Q.real A = switchBridgeGaussianKernel (x/2) := by
    have he : Q.map Prod.fst = U := congrArg ProbabilityMeasure.toMeasure
      poissonSwitchBrownianBridgeExtremePairLaw_map_fst
    unfold A
    rw [measureReal_def,← Measure.map_apply measurable_fst measurableSet_Ioi,he,← measureReal_def]
    exact measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi (by positivity)
  have hB : Q.real B = switchBridgeGaussianKernel (x/2) := by
    have he : Q.map Prod.snd = U := congrArg ProbabilityMeasure.toMeasure
      poissonSwitchBrownianBridgeExtremePairLaw_map_snd
    unfold B
    rw [measureReal_def,← Measure.map_apply measurable_snd measurableSet_Ioi,he,← measureReal_def]
    exact measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi (by positivity)
  have hSub : Y ⁻¹' Ioi x ⊆ A ∪ B := by
    intro p hp
    change x < p.1+p.2 at hp
    change x/2 < p.1 ∨ x/2 < p.2
    by_contra! h
    linarith [h.1,h.2]
  change (Q.map Y).real (Ioi x) ≤ _
  rw [measureReal_def,Measure.map_apply hY measurableSet_Ioi,← measureReal_def]
  exact (measureReal_mono hSub).trans ((measureReal_union_le A B).trans_eq (by rw [hA,hB,two_mul]))

private theorem measureReal_range_square_gt_eq {t : ℝ} (ht : 0 < t) :
    let μ := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
    μ.real {x | t < x^2} = μ.real (Ioi (Real.sqrt t)) := by
  intro μ
  apply measureReal_congr
  filter_upwards [ae_poissonSwitchBrownianBridgeRangeLaw_pos] with x hx
  change (t < x^2) = (Real.sqrt t < x)
  apply propext
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg _) hx.le,Real.sq_sqrt ht.le]

theorem integrable_sq_poissonSwitchBrownianBridgeRangeLaw :
    Integrable (fun x ↦ x^2) (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ) := by
  let c := 1/(2*poissonSwitchVarianceRate)
  have hc : 0 < c := one_div_pos.mpr (mul_pos (by norm_num) poissonSwitchVarianceRate_pos)
  refine integrable_of_nonnegative_tail_le _ (continuous_id.pow 2).measurable.aemeasurable
    (ae_of_all _ fun x ↦ sq_nonneg x) ((integrableOn_exp_neg_linear hc).const_mul 2) ?_
  intro t ht
  rw [measureReal_range_square_gt_eq ht]
  refine (measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi_le (Real.sqrt_nonneg _)).trans_eq ?_
  congr 1
  unfold switchBridgeGaussianKernel c
  congr 1
  rw [div_pow,Real.sq_sqrt ht.le]
  ring

private def rangeSquareTailRate (n : ℕ) : ℝ :=
  2*(((n+1:ℕ):ℝ))^2/poissonSwitchVarianceRate

private theorem rangeSquareTailRate_pos (n : ℕ) : 0 < rangeSquareTailRate n := by
  unfold rangeSquareTailRate
  exact div_pos (by positivity) poissonSwitchVarianceRate_pos

private theorem rangeSquareTailRate_inv (n : ℕ) :
    (rangeSquareTailRate n)⁻¹ = (poissonSwitchVarianceRate/2)*(1/(((n+1:ℕ):ℝ))^2) := by
  have h : (((n+1:ℕ):ℝ)) ≠ 0 := by positivity
  unfold rangeSquareTailRate
  field_simp [h,poissonSwitchVarianceRate_pos.ne']

private theorem measureReal_range_square_gt_eq_series {t : ℝ} (ht : 0 < t) :
    (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ).real {x | t < x^2} =
      2*(∑' n : ℕ, exponentialLinearTailTerm (rangeSquareTailRate n) t) := by
  rw [measureReal_range_square_gt_eq ht,measureReal_poissonSwitchBrownianBridgeRangeLaw_Ioi,
    poissonSwitchBridgeKuiperTail,ite_eq_left (Real.sqrt_pos.mpr ht)]
  congr 1
  apply tsum_congr
  intro n
  unfold exponentialLinearTailTerm rangeSquareTailRate switchBridgeGaussianKernel
  rw [mul_pow,Real.sq_sqrt ht.le]
  congr 1
  · ring
  · congr 1
    ring

private theorem hasSum_inverse_natSucc_sq :
    HasSum (fun n : ℕ ↦ 1/(((n+1:ℕ):ℝ))^2) (Real.pi^2/6) := by
  have h := (hasSum_nat_add_iff' (f:=fun n : ℕ ↦ 1/(n:ℝ)^2) 1).mpr hasSum_zeta_two
  simpa only [Finset.sum_range_one,Nat.cast_zero,zero_pow (by decide : (2:ℕ) ≠ 0),div_zero,sub_zero] using h

set_option maxHeartbeats 7000000 in
theorem integral_sq_poissonSwitchBrownianBridgeRangeLaw :
    (∫ x, x^2 ∂(poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)) =
      poissonSwitchVarianceRate*Real.pi^2/6 := by
  let F (n : ℕ) := exponentialLinearTailTerm (rangeSquareTailRate n)
  have hInt (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    integrableOn_exponentialLinearTailTerm (rangeSquareTailRate_pos n)
  have hV : 0 ≤ poissonSwitchVarianceRate := poissonSwitchVarianceRate_pos.le
  have hMaj := hasSum_inverse_natSucc_sq.summable.mul_left (3*(poissonSwitchVarianceRate/2))
  have hSum : Summable (fun n ↦ ∫ t in Ioi (0:ℝ), ‖F n t‖) := by
    refine hMaj.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) fun n ↦ ?_
    have h := integral_norm_exponentialLinearTailTerm_le (rangeSquareTailRate_pos n)
    rw [rangeSquareTailRate_inv] at h
    exact h.trans_eq (by ring)
  have hEq := integral_tsum_of_summable_integral_norm (μ:=volume.restrict (Ioi 0)) hInt hSum
  rw [integrable_sq_poissonSwitchBrownianBridgeRangeLaw.integral_eq_integral_meas_lt
    (ae_of_all _ fun x ↦ sq_nonneg x)]
  calc
    _ = ∫ t in Ioi (0:ℝ), 2*(∑' n : ℕ, F n t) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with t ht
      exact measureReal_range_square_gt_eq_series ht
    _ = 2*(∑' n : ℕ, ∫ t in Ioi (0:ℝ), F n t) := by rw [integral_const_mul,← hEq]
    _ = _ := by
      have hEach (n : ℕ) : (∫ t in Ioi (0:ℝ), F n t) =
          (poissonSwitchVarianceRate/2)*(1/(((n+1:ℕ):ℝ))^2) :=
        (integral_exponentialLinearTailTerm (rangeSquareTailRate_pos n)).trans (rangeSquareTailRate_inv n)
      simp_rw [hEach]
      rw [tsum_mul_left,hasSum_inverse_natSucc_sq.tsum_eq]
      ring

theorem variance_id_poissonSwitchBrownianBridgeRangeLaw :
    Var[id; (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)] =
      poissonSwitchVarianceRate*(Real.pi^2/6-Real.pi/2) := by
  have hLp := (memLp_two_iff_integrable_sq (μ:=(poissonSwitchBrownianBridgeRangeLaw : Measure ℝ))
    (f:=id) measurable_id.aestronglyMeasurable).mpr integrable_sq_poissonSwitchBrownianBridgeRangeLaw
  rw [variance_eq_sub hLp]
  simp only [Pi.pow_apply,id_eq,integral_sq_poissonSwitchBrownianBridgeRangeLaw,
    integral_id_poissonSwitchBrownianBridgeRangeLaw]
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg Real.pi_pos.le poissonSwitchVarianceRate_pos.le) (by norm_num))]
  ring

end NHBandPoisson.PlanarPoissonSample
