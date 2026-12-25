module

public import NHBandPoisson.PoissonProbeFreeLog

/-! The logarithmic estimate under the marked Gaussian row. The right
side only involves the shift at the test point and a weighted first
moment of the transverse derivative there. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def probeShiftCost (σ : ℝ≥0) (a : J → ℂ) (u : ℂ) :=
  ‖u‖ ^ 2 / probeGaussianScale σ a ^ 2

def probeLogMajorant (s E : ℝ) :=
  10 + 2*s + probePinConstant * (probeGaussianUnitMean + 1 + s) +
    (1 + probePinConstant) * E

theorem probeNormalizedForm_mean_le (σ : ℝ≥0) (a : J → ℂ) (u : ℂ)
    (ha : 0 < probeGaussianScale σ a) :
    probeAffineMean σ a (-u) / probeGaussianScale σ a ≤
      probeGaussianUnitMean + 1 + probeShiftCost σ a u := by
  refine (div_le_div_of_nonneg_right (probeAffineMean_bounds σ a (-u)).2.2 ha.le).trans ?_
  rw [norm_neg,add_div,mul_div_cancel_left₀ _ ha.ne',probeShiftCost,← div_pow]
  nlinarith [sq_nonneg (‖u‖ / probeGaussianScale σ a - 1)]

theorem probePinnedNormalizedForm_mean (σ : ℝ≥0) (l d : J → ℂ) (z c : ℂ)
    (hl : 0 < probeGaussianScale σ l) {D : ℝ} (hD : 0 < D) :
    let f := fun x ↦ ‖probeNormalizedForm d c D (gaussianRowAtAction l z x)‖
    Integrable f (probeGaussianLaw J σ) ∧
    probeGaussianPinWeight σ l z * (∫ x, f x ∂probeGaussianLaw J σ) ≤
      probePinConstant * (probeAffineMean σ d c / D) := by
  simp only [probeNormalizedForm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,
    integral_div,← mul_div_assoc]
  exact ⟨(integrable_probePinnedAffine σ l d z c).norm.div_const D,
    div_le_div_of_nonneg_right (probeGaussian_weighted_affine_le σ l d hl z c) hD.le⟩

def probeTransverseRatio (a d : J → ℂ) (u c : ℂ) (r D : ℝ) (x y : J → ℂ) :=
  probeDerivativeRatio (probeNormalizedForm a (-u) r x) (probeNormalizedForm a (-u) r y)
    (probeNormalizedForm d c D x) (probeNormalizedForm d c D y)

theorem probeTransverseRatio_log_le (σ : ℝ≥0) (l a d : J → ℂ) (z u c : ℂ)
    (hl : 0 < probeGaussianScale σ l) (ha : 0 < probeGaussianScale σ a)
    {D : ℝ} (hD : 0 < D) :
    let μ := probeGaussianLaw J σ
    ENNReal.ofReal (probeGaussianPinWeight σ l z) *
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (poissonProbeLog (probeTransverseRatio a d u c
        (probeGaussianScale σ a) D (gaussianRowAtAction l z x) y)) ∂μ ∂μ) ≤
      ENNReal.ofReal (probeLogMajorant (probeShiftCost σ a u)
        (probeGaussianPinWeight σ a u * (probeAffineMean σ d c / D))) := by
  intro μ
  let s := probeShiftCost σ a u
  let p := probeGaussianPinWeight σ a u
  let q := probeGaussianPinWeight σ l z
  let E := p * (probeAffineMean σ d c / D)
  have hs : 0 ≤ s := by unfold s probeShiftCost; positivity
  have hp : 0 < p := probeGaussianPinWeight_pos _ _ _
  have hq : 0 < q := probeGaussianPinWeight_pos _ _ _
  have hE : 0 ≤ E := mul_nonneg hp.le (div_nonneg (probeAffineMean_nonneg _ _ _) hD.le)
  let X (x : J → ℂ) := ‖probeNormalizedForm a (-u) (probeGaussianScale σ a)
    (gaussianRowAtAction l z x)‖
  let G (x : J → ℂ) := ‖probeNormalizedForm d c D (gaussianRowAtAction l z x)‖
  let f (x : J → ℂ) := 10 + 2*s + X x + p * G x + E
  have hf₀ (x : J → ℂ) : 0 ≤ f x := by unfold f X G; positivity
  obtain ⟨hX,hX'⟩ := probePinnedNormalizedForm_mean σ l a z (-u) hl ha
  obtain ⟨hG,hG'⟩ := probePinnedNormalizedForm_mean σ l d z c hl hD
  have h₁ : Integrable (fun x ↦ 10 + 2*s + X x) μ := (integrable_const _).add hX
  have h₂ : Integrable (fun x ↦ 10 + 2*s + X x + p*G x) μ := h₁.add (hG.const_mul p)
  have hf : Integrable f μ := h₂.add (integrable_const _)
  have he : (∫ x, f x ∂μ) = 10 + 2*s + (∫ x, X x ∂μ) + p * (∫ x, G x ∂μ) + E := by
    unfold f
    rw [integral_add h₂ (integrable_const _),integral_add h₁ (hG.const_mul _),
      integral_add (integrable_const _) hX,integral_const_mul,integral_const,integral_const,
      probReal_univ,one_smul,one_smul]
  refine le_trans (b := ENNReal.ofReal q * ∫⁻ x, ENNReal.ofReal (f x) ∂μ)
    (mul_le_mul_right (lintegral_mono (fun x ↦
      probeDerivativeRatio_free_log σ a d u c _ _ ha hD hs)) _) ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ hf₀),
    ← ENNReal.ofReal_mul hq.le,he]
  apply ENNReal.ofReal_le_ofReal
  have hx : q * (∫ x, X x ∂μ) ≤ probePinConstant * (probeGaussianUnitMean + 1 + s) :=
    hX'.trans (mul_le_mul_of_nonneg_left (probeNormalizedForm_mean_le σ a u ha)
      probePinConstant_pos.le)
  have hg : q * (p * (∫ x, G x ∂μ)) ≤ probePinConstant * E := by
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hG' hp.le).trans_eq (mul_left_comm _ _ _)
  have hk : q * (10 + 2*s + E) ≤ 10 + 2*s + E :=
    mul_le_of_le_one_left (by positivity) (probeGaussianPinWeight_le_one _ _ _)
  change _ ≤ probeLogMajorant s E
  unfold probeLogMajorant
  linarith only [hk,hx,hg]

end NHBandPoisson

