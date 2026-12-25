module

public import NHBandPoisson.RealShapeGammaMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Exact exponential upper and lower deviations for the scalar Wishart projections. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem gammaLength_expMoment (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a < 1) :
    Integrable (fun x : ℝ ↦ Real.exp (a*x)) (gammaMeasure n 1) ∧
      (∫ x, Real.exp (a*x) ∂gammaMeasure n 1) = ((1-a)⁻¹)^n := by
  let f (x : ℝ) := Real.exp (a*x)
  have hf : Measurable f := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have hnn : 0 ≤ᵐ[gammaMeasure n 1] f := ae_of_all _ fun _ ↦ Real.exp_nonneg _
  have h := lintegral_exp_neg_mul_realShapeGamma
    (a := (n:ℝ)) (r := 1) (u := -a) (by exact_mod_cast hn) zero_lt_one (by linarith)
  have hL : (∫⁻ x, ENNReal.ofReal (f x) ∂gammaMeasure n 1) =
      ENNReal.ofReal (((1-a)⁻¹)^n) := by
    simpa only [f,neg_neg,sub_eq_add_neg,one_div,Real.rpow_natCast] using h
  have hI : Integrable f (gammaMeasure n 1) := (lintegral_ofReal_ne_top_iff_integrable
    hf.aestronglyMeasurable hnn).mp (hL.trans_ne ENNReal.ofReal_ne_top)
  exact ⟨hI,by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hI.aestronglyMeasurable,hL,ENNReal.toReal_ofReal]
    exact pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ha.le)) _⟩

private theorem measureReal_gammaLength_expTail (n : ℕ) (hn : 0 < n) (a s : ℝ) (ha : a < 1) :
    (gammaMeasure n 1).real {x | s ≤ a*x} ≤ Real.exp (-s)*((1-a)⁻¹)^n := by
  let μ := gammaMeasure n 1
  let f (x : ℝ) := Real.exp (a*x)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure (by exact_mod_cast hn) zero_lt_one
  obtain ⟨hf,hI⟩ := gammaLength_expMoment n hn a ha
  have hnn : 0 ≤ᵐ[μ] f := ae_of_all _ fun _ ↦ Real.exp_nonneg _
  have h := mul_meas_ge_le_integral_of_nonneg hnn hf (Real.exp s)
  have hEvent : {x : ℝ | s ≤ a*x} ⊆ {x | Real.exp s ≤ f x} :=
    fun _ hx ↦ Real.exp_le_exp.mpr hx
  have hBound := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hEvent)
    (Real.exp_nonneg s)).trans h
  change Real.exp s * μ.real {x : ℝ | s ≤ a*x} ≤ (∫ x, Real.exp (a*x) ∂μ) at hBound
  rw [hI] at hBound
  have hDiv : μ.real {x : ℝ | s ≤ a*x} ≤ ((1-a)⁻¹)^n / Real.exp s :=
    (le_div_iff₀ (Real.exp_pos s)).mpr (by simpa only [mul_comm] using hBound)
  simpa only [Real.exp_neg,div_eq_mul_inv,mul_comm] using hDiv

/-- The optimized upper Chernoff tail for a standard Gaussian squared length. -/
theorem measureReal_gammaLength_upperDeviation (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    (gammaMeasure n 1).real (Ici ((n:ℝ)*(1+ε))) ≤
      Real.exp (-((ε-Real.log (1+ε))*(n:ℝ))) := by
  let _ : IsProbabilityMeasure (gammaMeasure n 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast hn) zero_lt_one
  let a := ε/(1+ε)
  have hbase : 0 < 1+ε := by linarith
  have ha : 0 < a := div_pos hε hbase
  have ha' : a < 1 := (div_lt_iff₀ hbase).mpr (by linarith)
  let s := a*((n:ℝ)*(1+ε))
  have hEvent : Ici ((n:ℝ)*(1+ε)) ⊆ {x : ℝ | s ≤ a*x} :=
    fun _ hx ↦ mul_le_mul_of_nonneg_left hx ha.le
  refine (measureReal_mono (μ := gammaMeasure n 1) hEvent).trans
    ((measureReal_gammaLength_expTail n hn a s ha').trans_eq ?_)
  have hs : s = ε*(n:ℝ) := by unfold s a; field_simp
  have he : 1-a = (1+ε)⁻¹ := by unfold a; field_simp; ring
  rw [hs,he,inv_inv]
  conv_lhs => rw [← Real.exp_log hbase,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

/-- The optimized lower Chernoff tail for a standard Gaussian squared length. -/
theorem measureReal_gammaLength_lowerDeviation (n : ℕ) (hn : 0 < n) (ε : ℝ)
    (hε : 0 < ε) (hε₁ : ε < 1) :
    (gammaMeasure n 1).real (Iic ((n:ℝ)*(1-ε))) ≤
      Real.exp (-((-ε-Real.log (1-ε))*(n:ℝ))) := by
  let _ : IsProbabilityMeasure (gammaMeasure n 1) :=
    isProbabilityMeasure_gammaMeasure (by exact_mod_cast hn) zero_lt_one
  let a := -ε/(1-ε)
  have hbase : 0 < 1-ε := sub_pos.mpr hε₁
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hε) hbase
  let s := a*((n:ℝ)*(1-ε))
  have hEvent : Iic ((n:ℝ)*(1-ε)) ⊆ {x : ℝ | s ≤ a*x} :=
    fun _ hx ↦ mul_le_mul_of_nonpos_left hx ha.le
  refine (measureReal_mono (μ := gammaMeasure n 1) hEvent).trans
    ((measureReal_gammaLength_expTail n hn a s (ha.trans zero_lt_one)).trans_eq ?_)
  have hs : s = -ε*(n:ℝ) := by unfold s a; field_simp
  have he : 1-a = (1-ε)⁻¹ := by unfold a; field_simp; ring
  rw [hs,he,inv_inv]
  conv_lhs => rw [← Real.exp_log hbase,← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  ring

theorem ginibreGamma_upperDeviation_rate_pos {ε : ℝ} (hε : 0 < ε) :
    0 < ε-Real.log (1+ε) := by
  have h := Real.log_lt_sub_one_of_pos (show 0<1+ε by linarith) (show 1+ε ≠ 1 by linarith)
  linarith

theorem ginibreGamma_lowerDeviation_rate_pos {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    0 < -ε-Real.log (1-ε) := by
  have h := Real.log_lt_sub_one_of_pos (sub_pos.mpr hε₁) (show 1-ε ≠ 1 by linarith)
  linarith

end NHBandPoisson
