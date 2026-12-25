module

public import NHBandPoisson.PinnedTraceCoordinateMoments
public import NHBandPoisson.BlockDecaySum

/-! Sums of fractional roots of exponential moment envelopes. -/

@[expose] public section

open MeasureTheory
open scoped Matrix BigOperators ENNReal

namespace NHBandPoisson

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {W ℓ : ℕ}

theorem sum_expMomentEnvelope_rpow (d : I → ℕ) (C h t : ℝ) (hC : 0≤C)
    {p : ℝ} (hp : 0≤p) :
    (∑ i, (ENNReal.ofReal (C*Real.exp (-h-t*(d i : ℝ))))^p)=
      ENNReal.ofReal (C^p*Real.exp (-h*p)*∑ i, Real.exp (-(t*p)*(d i : ℝ))) := by
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
  apply Finset.sum_congr rfl
  intro i _
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp,Real.mul_rpow hC (Real.exp_nonneg _),← Real.exp_mul]
  congr 1
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem sumRootCoordinateMoment_le_of_expEnvelope (μ : Measure Ω) (f : Ω → BandVector W ℓ)
    (q C h t : ℝ) (hC : 0≤C) (d : Site W ℓ → ℕ)
    (hM : ∀ i, (∫⁻ ω, scalarSquarePower q (f ω i) ∂μ)≤ENNReal.ofReal (C*Real.exp (-h-t*(d i : ℝ)))) :
    sumRootCoordinateMoment μ q f≤ENNReal.ofReal
      (C^(1/2 : ℝ)*Real.exp (-h/2)*∑ i, Real.exp (-(t/2)*(d i : ℝ))) := by
  unfold sumRootCoordinateMoment
  refine (Finset.sum_le_sum (fun i _ ↦ ENNReal.rpow_le_rpow (hM i) (by norm_num : (0:ℝ)≤1/2))).trans_eq ?_
  simpa only [mul_one_div,neg_div] using sum_expMomentEnvelope_rpow d C h t hC (by norm_num : (0:ℝ)≤1/2)

theorem lintegral_ofReal_trace_norm_pow_le_expEnvelope
    (μ : Measure Ω) (A : Ω → BandMatrix W ℓ) (hA : ∀ i, Measurable (fun ω ↦ A ω i i))
    (d : Site W ℓ → ℕ) (C h t : ℝ) (hC : 0≤C)
    {q B : ℝ} {k : ℕ} (hq : 0≤q) (hk : 0<k) (hqk : 2*q≤k)
    (hB : 0≤B) (hSup : ∀ i, ∀ᵐ ω ∂μ, ‖A ω i i‖≤B)
    (hMom : ∀ i, (∫⁻ ω, scalarSquarePower q (A ω i i) ∂μ)≤ENNReal.ofReal (C*Real.exp (-h-t*(d i : ℝ)))) :
    (∫⁻ ω, ENNReal.ofReal (‖(A ω).trace‖^k) ∂μ)≤
      ENNReal.ofReal (B^((k:ℝ)-2*q)*C*Real.exp (-h)*
        (∑ i, Real.exp (-(t/(k:ℝ))*(d i : ℝ)))^k) := by
  let D := B^((k:ℝ)-2*q)*C
  have hD : 0≤D := mul_nonneg (Real.rpow_nonneg hB _) hC
  have hkR : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  let E (i : Site W ℓ) := ENNReal.ofReal (C*Real.exp (-h-t*(d i : ℝ)))
  have hProd (i : Site W ℓ) : ENNReal.ofReal (B^((k:ℝ)-2*q))*E i=
      ENNReal.ofReal (D*Real.exp (-h-t*(d i : ℝ))) := by
    unfold E D
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hB _),mul_assoc]
  have hMoments := lintegral_ofReal_trace_norm_pow_le_of_diag μ A hA E hq hk hqk hB hSup hMom
  simp_rw [hProd] at hMoments
  rw [sum_expMomentEnvelope_rpow d D h t hD (show 0≤1/(k:ℝ) by positivity)] at hMoments
  refine hMoments.trans_eq ?_
  rw [← ENNReal.ofReal_pow (by positivity),mul_pow,mul_pow,← Real.exp_nat_mul]
  have heD : (D^(1/(k:ℝ)))^k=D := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hD,
      show (1/(k:ℝ))*(k:ℝ)=1 by field_simp [hkR.ne'],Real.rpow_one]
  have heH : (k:ℝ)*(-h*(1/(k:ℝ)))=-h := by
    field_simp [hkR.ne']
  rw [heD,heH,mul_one_div]

theorem sum_site_decay_le_of_block_decay (d : Fin ℓ → ℕ) (t B : ℝ)
    (h : (∑ b, Real.exp (-t*(d b : ℝ)))≤B) :
    (∑ i : Site W ℓ, Real.exp (-t*(d i.1 : ℝ)))≤(W:ℝ)*B := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg W)

end NHBandPoisson
