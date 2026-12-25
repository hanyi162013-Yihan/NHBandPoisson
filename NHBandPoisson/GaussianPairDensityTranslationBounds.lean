module

public import NHBandPoisson.GaussianPairSquaredNormDensityDerivative
public import NHBandPoisson.PositiveHalfLineTranslationBounds

/-! Each rate-weighted two-mode density has an integrable linear
translation bound, from its jump at zero and its positive-side monotonicity. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem integrableTranslationBound_gaussianPairSquaredNormDensityPower
    {v w : ℝ≥0} (hv : v ≠ 0) (hw : w ≠ 0) (j : ℕ) :
    IntegrableTranslationBound (gaussianPairSquaredNormDensityPower v w j)
      (2*(gaussianPairSquaredNormDensityBound v w*(gaussianPairRadialRateBound v w)^j)) := by
  let g := gaussianPairSquaredNormDensityPower v w
  let q := gaussianPairRadialRate v w
  let Q := gaussianPairRadialRateBound v w
  let K := gaussianPairRadialDensityKernel v w
  let C := gaussianPairSquaredNormDensityBound v w
  let I := Ioo (-Real.pi) Real.pi
  have hg (k : ℕ) : Measurable (g k) := measurable_gaussianPairSquaredNormDensityPower v w k
  have hB (k : ℕ) (t : ℝ) : g k t ∈ Icc 0 (C*Q^k) := gaussianPairSquaredNormDensityPower_mem_Icc v w k t
  have hq : Continuous q := by unfold q gaussianPairRadialRate; fun_prop
  have hK (t : ℝ) : Continuous (K t) :=
    (continuous_gaussianPairRadialDensityKernel v w).comp (continuous_const.prodMk continuous_id)
  have hI (k : ℕ) (t : ℝ) : IntegrableOn (fun θ ↦ (q θ)^k*K t θ) I :=
    ((hq.pow k).mul (hK t)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have he (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : g k t = ∫ θ in I, (q θ)^k*K t θ :=
    indicator_of_mem (show t ∈ Ici (0:ℝ) from ht) _
  have hg₀ : Integrable (g 0) := by
    have hp : ∀ᵐ x ∂(volume:Measure ℝ), 0 ≤ g 0 x := ae_of_all _ fun x ↦ (hB 0 x).1
    refine ⟨(hg 0).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    have hEq : (∫⁻ t : ℝ, ENNReal.ofReal (g 0 t)) = 1 := by
      have hMap := gaussianReal_prod_map_squaredNorm_eq_withDensity hv hw
      change ((gaussianReal 0 v).prod (gaussianReal 0 w)).map
        (fun p : ℝ × ℝ ↦ p.1^2+p.2^2) = volume.withDensity
          (fun t ↦ ENNReal.ofReal (gaussianPairSquaredNormDensity v w t)) at hMap
      have hg₀ : g 0 = gaussianPairSquaredNormDensity v w := gaussianPairSquaredNormDensityPower_zero v w
      have h := withDensity_apply (μ := (volume:Measure ℝ)) (fun t ↦ ENNReal.ofReal (g 0 t)) MeasurableSet.univ
      rw [Measure.restrict_univ] at h
      rw [← h,hg₀,← hMap,Measure.map_apply (by fun_prop : Measurable (fun p : ℝ × ℝ ↦ p.1^2+p.2^2))
        MeasurableSet.univ,preimage_univ,measure_univ]
    rw [hEq]
    exact ENNReal.one_lt_top
  have hBound (t : ℝ) : g j t ≤ Q^j*g 0 t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [he j ht,he 0 ht]
      simp only [pow_zero,one_mul]
      rw [← integral_const_mul]
      refine integral_mono (hI j t) (((hK t).integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _) fun θ ↦ ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gaussianPairRadialRate_nonneg v w θ)
        (gaussianPairRadialRate_le v w θ) j) (gaussianPairRadialDensityKernel_nonneg v w t θ)
    · have hz (k : ℕ) : g k t = 0 := gaussianPairSquaredNormDensityPower_eq_zero_of_neg ht
      rw [hz j,hz 0,mul_zero]
  have hIn : Integrable (g j) := (hg₀.const_mul (Q^j)).mono' (hg j).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hB j t).1]; exact hBound t)
  refine integrableTranslationBound_of_antitoneOn_Ici (hg j) hIn
    ((hB j 0).1.trans (hB j 0).2) (hB j)
    (fun _ ht ↦ gaussianPairSquaredNormDensityPower_eq_zero_of_neg ht) ?_
  intro s hs t ht hst
  change g j t ≤ g j s
  rw [he j hs,he j ht]
  refine integral_mono (hI j t) (hI j s) fun θ ↦ ?_
  have hqθ : 0 ≤ q θ := gaussianPairRadialRate_nonneg v w θ
  have hC' : 0 ≤ gaussianRealDensityUpperBound v*gaussianRealDensityUpperBound w/2 := by
    unfold gaussianRealDensityUpperBound
    positivity
  change (q θ)^j*(gaussianRealDensityUpperBound v*gaussianRealDensityUpperBound w/2*Real.exp (-t*q θ)) ≤
    (q θ)^j*(gaussianRealDensityUpperBound v*gaussianRealDensityUpperBound w/2*Real.exp (-s*q θ))
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) hqθ)) hC')
    (pow_nonneg hqθ _)

end NHBandPoisson
