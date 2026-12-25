module

public import NHBandPoisson.ReciprocalGaussianGammaFactorLimit

/-! Exact gamma moments of the reciprocal-Gaussian convolution weight. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def reciprocalGaussianGammaMomentIntegrand (b : ℝ) (n : ℕ) (t : ℝ) :=
  t^(-1/4:ℝ)*Real.exp (-b^2*t)*t^n

private theorem reciprocalGaussianGammaMomentIntegrand_eq {b : ℝ} (n : ℕ) {t : ℝ} (ht : 0 < t) :
    reciprocalGaussianGammaMomentIntegrand b n t = t^((3/4+(n:ℝ))-1)*Real.exp (-(b^2)*t) := by
  unfold reciprocalGaussianGammaMomentIntegrand
  rw [show (3/4+(n:ℝ))-1 = (-1/4:ℝ)+(n:ℝ) by ring,Real.rpow_add ht,Real.rpow_natCast]
  ring

theorem integrableOn_reciprocalGaussianGammaMomentIntegrand {b : ℝ} (hb : 0 < b) (n : ℕ) :
    IntegrableOn (reciprocalGaussianGammaMomentIntegrand b n) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(3/4+(n:ℝ))-1) (b:=b^2)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) zero_lt_one (sq_pos_of_pos hb)
  simp only [Real.rpow_one] at h
  exact h.congr_fun (fun t ht ↦ (reciprocalGaussianGammaMomentIntegrand_eq n ht).symm) measurableSet_Ioi

private theorem integral_reciprocalGaussianGammaMomentIntegrand {b : ℝ} (hb : 0 < b) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), reciprocalGaussianGammaMomentIntegrand b n t) =
      (1/b^2)^(3/4+(n:ℝ))*Real.Gamma (3/4+(n:ℝ)) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ reciprocalGaussianGammaMomentIntegrand_eq n ht)]
  simpa only [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a:=3/4+(n:ℝ)) (by positivity) (sq_pos_of_pos hb)

theorem normalized_reciprocalGaussianGammaMoment {b : ℝ} (hb : 0 < b) (n : ℕ) :
    b/(Real.sqrt Real.pi*Real.Gamma (3/4))*(∫ t in Ioi (0:ℝ), reciprocalGaussianGammaMomentIntegrand b n t) =
      reciprocalGaussianGammaFactor b 0*(Real.Gamma (3/4+(n:ℝ))/(Real.Gamma (3/4)*(b^2)^n)) := by
  have hZero : reciprocalGaussianGammaFactor b 0 =
      b/(Real.sqrt Real.pi*Real.Gamma (3/4))*(∫ t in Ioi (0:ℝ), reciprocalGaussianGammaMomentIntegrand b 0 t) := by
    simp [reciprocalGaussianGammaFactor,reciprocalGaussianGammaMomentIntegrand,Real.one_rpow]
  rw [hZero,integral_reciprocalGaussianGammaMomentIntegrand hb,integral_reciprocalGaussianGammaMomentIntegrand hb]
  simp only [Nat.cast_zero,add_zero]
  rw [Real.rpow_add (by positivity : 0 < 1/b^2),Real.rpow_natCast,div_pow,one_pow]
  have hΓ : Real.Gamma (3/4) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hΓ,hπ,hb.ne']

theorem continuousOn_reciprocalGaussianGammaMomentIntegrand (b : ℝ) (n : ℕ) :
    ContinuousOn (reciprocalGaussianGammaMomentIntegrand b n) (Ioi 0) := by
  have h₁ : ContinuousOn (fun t : ℝ ↦ t^(-1/4:ℝ)) (Ioi 0) :=
    continuous_id.continuousOn.rpow_const fun t ht ↦ Or.inl (show 0 < t from ht).ne'
  have h₂ : Continuous (fun t : ℝ ↦ Real.exp (-b^2*t)) :=
    Real.continuous_exp.comp (continuous_id.const_mul (-b^2))
  exact (h₁.mul h₂.continuousOn).mul (continuous_id.pow n).continuousOn

end NHBandPoisson
