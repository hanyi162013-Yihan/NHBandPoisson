module

public import NHBandPoisson.GaussianBlockMassLaw
public import NHBandPoisson.LogMassVolume

/-! Logarithms and common radial scaling of positive gamma masses. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace NHBandPoisson

noncomputable def logGammaMassDensity (k : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ((k.factorial : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*x - Real.exp x))

theorem measurable_logGammaMassDensity (k : ℕ) : Measurable (logGammaMassDensity k) := by
  unfold logGammaMassDensity
  fun_prop

theorem lintegral_logGammaMass {k : ℕ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t, F (Real.log t) ∂gammaMeasure (k+1) 1) = ∫⁻ x, logGammaMassDensity k x * F x := by
  let G (x : ℝ) := logGammaMassDensity k x * F x
  let A (t : ℝ) := (ENNReal.ofReal t)⁻¹ * G (Real.log t)
  have hPDF : Measurable (gammaPDF (k+1) 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  have hLog : Measurable (fun t : ℝ ↦ F (Real.log t)) := hF.comp Real.measurable_log
  rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul _ hPDF hLog]
  change (∫⁻ t, gammaPDF (k+1) 1 t * F (Real.log t)) = ∫⁻ x, G x
  have h := lintegral_logMassRatio 1 zero_lt_one G
  simp only [Real.log_one,sub_zero] at h
  rw [← h]
  change (∫⁻ t, gammaPDF (k+1) 1 t * F (Real.log t)) = ∫⁻ t in Ioi (0 : ℝ), A t
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr_ae
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with t ht
  by_cases ht' : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht'),gammaPDF_natShape_one ht'.le]
    have hE : Real.exp (((k+1 : ℕ) : ℝ) * Real.log t - Real.exp (Real.log t)) =
        t * (t^k * Real.exp (-t)) := by
      rw [Real.exp_log ht', Real.exp_sub, Real.exp_nat_mul, Real.exp_log ht', pow_succ t k,
        div_eq_mul_inv, ← Real.exp_neg]
      ring
    unfold A G logGammaMassDensity
    rw [hE, ENNReal.ofReal_mul ht'.le]
    have hc : (ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t = 1 :=
      ENNReal.inv_mul_cancel (by simp [ht']) ENNReal.ofReal_ne_top
    calc
      _ = ((ENNReal.ofReal t)⁻¹ * ENNReal.ofReal t) *
          (((k.factorial : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (t^k * Real.exp (-t)) * F (Real.log t)) := by
        rw [hc,one_mul]
      _ = _ := by ac_rfl
  · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht'),
      gammaPDF_of_neg (lt_of_le_of_ne (le_of_not_gt ht') ht),zero_mul]

theorem map_gammaMeasure_log (k : ℕ) :
    (gammaMeasure (k+1) 1).map Real.log = volume.withDensity (logGammaMassDensity k) := by
  ext S hS
  let f := S.indicator (1 : ℝ → ℝ≥0∞)
  have hF : Measurable f := measurable_const.indicator hS
  have h := lintegral_logGammaMass (k := k) hF
  calc
    _ = ∫⁻ x, f x ∂(gammaMeasure (k+1) 1).map Real.log := (lintegral_indicator_one hS).symm
    _ = ∫⁻ x, f x ∂(volume : Measure ℝ).withDensity (logGammaMassDensity k) := by
      rw [lintegral_map hF Real.measurable_log,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_logGammaMassDensity k) hF]
      exact h
    _ = _ := lintegral_indicator_one hS

theorem lintegral_logGammaRadial_one (k : ℕ) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*t - Real.exp t))) =
      ((k.factorial : ℕ) : ℝ≥0∞) := by
  let M := ((k.factorial : ℕ) : ℝ≥0∞)
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*t - Real.exp t))
  have hf : Measurable f := by unfold f; fun_prop
  let : IsProbabilityMeasure (gammaMeasure (k+1) 1) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by positivity)
  have h := lintegral_logGammaMass (k := k) (F := fun _ ↦ 1) measurable_const
  simp only [lintegral_const,measure_univ,mul_one,logGammaMassDensity] at h
  change 1 = ∫⁻ t, M⁻¹ * f t at h
  rw [lintegral_const_mul _ hf] at h
  have hm : M*M⁻¹ = 1 := ENNReal.mul_inv_cancel (by unfold M; exact_mod_cast (Nat.factorial_pos k).ne')
    (by unfold M; finiteness)
  calc
    _ = (M*M⁻¹) * ∫⁻ t, f t := by rw [hm,one_mul]
    _ = _ := by rw [mul_assoc, ← h, mul_one]

theorem lintegral_logGammaRadial_scale (k : ℕ) {D : ℝ} (hD : 0 < D) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*t - D*Real.exp t))) =
      ENNReal.ofReal (D⁻¹^(k+1)) * ((k.factorial : ℕ) : ℝ≥0∞) := by
  let f (t : ℝ) := ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*t - Real.exp t))
  let d := ENNReal.ofReal (D⁻¹^(k+1))
  have hf : Measurable f := by unfold f; fun_prop
  have hF : Measurable (fun t : ℝ ↦ f (t+Real.log D)) :=
    hf.comp (measurable_id.add_const _)
  have he (t : ℝ) : ENNReal.ofReal (Real.exp (((k+1 : ℕ) : ℝ)*t - D*Real.exp t)) =
      d * f (t+Real.log D) := by
    have h : D⁻¹^(k+1) = Real.exp (-(((k+1 : ℕ) : ℝ)*Real.log D)) := by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hD,inv_pow]
    have ht : Real.exp (t+Real.log D) = D*Real.exp t := by
      rw [Real.exp_add,Real.exp_log hD,mul_comm]
    unfold d f
    rw [h,← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,ht]
    congr 2
    ring
  simp_rw [he]
  rw [lintegral_const_mul _ hF, lintegral_add_right_eq_self (μ := (volume : Measure ℝ))]
  exact congrArg (fun r : ℝ≥0∞ ↦ d*r) (lintegral_logGammaRadial_one k)

end NHBandPoisson
