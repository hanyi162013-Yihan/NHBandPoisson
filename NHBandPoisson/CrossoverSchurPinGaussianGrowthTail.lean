module

public import NHBandPoisson.CrossoverSchurPinSpecialGrowth
public import NHBandPoisson.GaussianPencilGate
public import NHBandPoisson.CrossoverCanonicalRankTwoWick

/-! Gaussian integration of the full exponential pin majorant keeps
the radial tail explicit even when the determinant degree increases. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped NNReal ENNReal Matrix.Norms.L2Operator

namespace NHBandPoisson

private theorem pinGaussian_expNorm_le {σ : ℝ≥0} (hσ : 0 < σ) (b : ℝ) :
    (circularGaussian σ).withDensity (fun v ↦ ENNReal.ofReal (Real.exp (2*b*‖v‖))) ≤
      ENNReal.ofReal (2*Real.exp (4*(σ:ℝ)*b^2)) • circularGaussian (2*σ) := by
  have hσ₀ : 0 < (σ:ℝ) := hσ
  have hd : 0 < 2*σ := by positivity
  have hm : Measurable (fun v : ℂ ↦ ENNReal.ofReal (Real.exp (2*b*‖v‖))) := by fun_prop
  rw [circularGaussian_eq_withDensity hσ.ne',← withDensity_mul _ (measurable_circularGaussianDensity _) hm,
    circularGaussian_eq_withDensity hd.ne',← withDensity_smul _ (measurable_circularGaussianDensity _)]
  apply withDensity_mono
  apply ae_of_all
  intro v
  rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,circularGaussianDensity_eq_ofReal hσ,
    circularGaussianDensity_eq_ofReal hd,← ENNReal.ofReal_mul (circularGaussianDensityReal_nonneg _ _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*Real.exp (4*(σ:ℝ)*b^2))]
  apply ENNReal.ofReal_le_ofReal
  change (2*Real.pi*(σ:ℝ))⁻¹*Real.exp (-‖v‖^2/(2*(σ:ℝ)))*Real.exp (2*b*‖v‖) ≤
    2*Real.exp (4*(σ:ℝ)*b^2)*((2*Real.pi*(2*(σ:ℝ)))⁻¹*Real.exp (-‖v‖^2/(2*(2*(σ:ℝ)))))
  have hbase : (2*Real.pi*(σ:ℝ))⁻¹ = 2*(2*Real.pi*(2*(σ:ℝ)))⁻¹ := by field_simp [Real.pi_ne_zero]
  have hex : -‖v‖^2/(2*(σ:ℝ))+2*b*‖v‖ ≤ 4*(σ:ℝ)*b^2-‖v‖^2/(2*(2*(σ:ℝ))) := by
    field_simp
    nlinarith only [sq_nonneg (‖v‖-4*(σ:ℝ)*b)]
  have hh := Real.exp_le_exp.mpr hex
  rw [Real.exp_add,sub_eq_add_neg,Real.exp_add,← neg_div] at hh
  rw [hbase]
  nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*(2*Real.pi*(2*(σ:ℝ)))⁻¹)]

/-- A squared observable dominated by a linear exponential can be
integrated on any measurable pin event under a Gaussian of twice the
variance, with an explicit constant independent of its degree. -/
theorem setLIntegral_crossoverSchurPin_normSq_of_growth {σ : ℝ≥0} (hσ : 0 < σ) (b : ℝ)
    {H : ℝ} (_hH : 0 ≤ H) (f : ℂ → ℂ) (h : ∀ v, ‖f v‖ ≤ H*Real.exp (b*‖v‖))
    (D : Set ℂ) (hD : MeasurableSet D) :
    (∫⁻ u in D, ENNReal.ofReal (‖f u‖^2) ∂circularGaussian σ) ≤
      ENNReal.ofReal (H^2*(2*Real.exp (4*(σ:ℝ)*b^2))) * circularGaussian (2*σ) D := by
  let w (v : ℂ) := ENNReal.ofReal (Real.exp (2*b*‖v‖))
  have hm : Measurable w := by dsimp [w]; fun_prop
  have hpt (v : ℂ) : ENNReal.ofReal (‖f v‖^2) ≤ ENNReal.ofReal (H^2)*w v := by
    rw [← ENNReal.ofReal_mul (sq_nonneg H)]
    apply ENNReal.ofReal_le_ofReal
    have hh := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
    rw [mul_pow,← Real.exp_nat_mul] at hh
    simpa only [Nat.cast_ofNat,mul_assoc] using hh
  calc
    _ ≤ ∫⁻ v in D, ENNReal.ofReal (H^2)*w v ∂circularGaussian σ := lintegral_mono hpt
    _ = ENNReal.ofReal (H^2)*((circularGaussian σ).withDensity w) D := by
      rw [lintegral_const_mul _ hm,withDensity_apply _ hD]
    _ ≤ _ := by
      have hh := (pinGaussian_expNorm_le hσ b) D
      rw [Measure.smul_apply,smul_eq_mul] at hh
      rw [ENNReal.ofReal_mul (sq_nonneg H),mul_assoc]
      exact mul_le_mul' le_rfl hh

theorem setLIntegral_crossoverSchurPin_normSq_tail_of_growth {σ : ℝ≥0} (hσ : 0 < σ) (b : ℝ)
    {H : ℝ} (hH : 0 ≤ H) (f : ℂ → ℂ) (h : ∀ v, ‖f v‖ ≤ H*Real.exp (b*‖v‖)) {R : ℝ} (hR : 0 ≤ R) :
    (∫⁻ u in {u : ℂ | R < ‖u‖}, ENNReal.ofReal (‖f u‖^2) ∂circularGaussian σ) ≤
      ENNReal.ofReal (2*H^2*Real.exp (4*(σ:ℝ)*b^2 - R^2/(4*(σ:ℝ)))) := by
  have hh := setLIntegral_crossoverSchurPin_normSq_of_growth hσ b hH f h {u : ℂ | R < ‖u‖} (measurableSet_lt measurable_const continuous_norm.measurable)
  have htail := circularGaussian_measure_norm_gt (σ := 2*σ) (by positivity) (R:ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hR] at htail
  rw [htail,← ENNReal.ofReal_mul (by positivity)] at hh
  refine hh.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [sub_eq_add_neg,Real.exp_add]
  simp only [NNReal.coe_mul,NNReal.coe_ofNat]
  ring_nf

end NHBandPoisson
