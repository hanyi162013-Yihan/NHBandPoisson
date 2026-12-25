module

public import NHBandPoisson.GinibreBridgeConvolution
public import NHBandPoisson.UnitaryHaarSymmetries

/-! A symmetric convolution kernel attains its maximum at the group identity. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

private theorem ennreal_mul_le_avg_squares (a b : ℝ≥0∞) (ha : a≠⊤) (hb : b≠⊤) :
    a*b≤(a*a+b*b)*(2:ℝ≥0∞)⁻¹ := by
  have h : a.toReal*b.toReal≤(a.toReal*a.toReal+b.toReal*b.toReal)/2 := by
    nlinarith only [sq_nonneg (a.toReal-b.toReal)]
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2),
    ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal ha,ENNReal.ofReal_toReal hb,ENNReal.ofReal_ofNat,div_eq_mul_inv] at h'
  exact h'

theorem ginibreKernelConvolutionSemigroup_le_at_one
    {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (p : ℝ → G → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t)) (hSG : ginibreKernelConvolutionSemigroup μ p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    (hPres : ∀ a : G, MeasurePreserving (fun x : G ↦ x⁻¹*a) μ μ) {t : ℝ} (ht : 0<t) (a : G) :
    p t a≤p t 1 := by
  let s := t/2
  have hs : 0<s := by dsimp [s]; positivity
  have hTime : s+s=t := by dsimp [s]; ring
  let f := p s
  let g (x : G) := f (x⁻¹*a)
  have hf : Measurable f := hMeas s
  have hg : Measurable g := hf.comp (hPres a).measurable
  have hInv : (∫⁻ x, g x*g x ∂μ)=∫⁻ x, f x*f x ∂μ := by
    have hF : Measurable (fun x ↦ f x*f x) := hf.mul hf
    have h := lintegral_map (μ:=μ) hF (hPres a).measurable
    rw [(hPres a).map_eq] at h
    exact h.symm
  have ha : (∫⁻ x, f x*g x ∂μ)=p t a := by
    rw [← hTime]
    exact hSG s s hs hs a
  have h1 : (∫⁻ x, f x*f x ∂μ)=p t 1 := by
    rw [← hTime,← hSG s s hs hs 1]
    apply lintegral_congr
    intro x
    simp only [f,mul_one,hSym s hs]
  rw [← ha,← h1]
  calc
    _ ≤ ∫⁻ x, (f x*f x+g x*g x)*(2:ℝ≥0∞)⁻¹ ∂μ :=
      lintegral_mono (fun x ↦ ennreal_mul_le_avg_squares _ _ (hFinite s hs x) (hFinite s hs _))
    _ = _ := by
      have hF : Measurable (fun x ↦ f x*f x) := hf.mul hf
      have hG : Measurable (fun x ↦ g x*g x) := hg.mul hg
      have hFG : Measurable (fun x ↦ f x*f x+g x*g x) := hF.add hG
      rw [lintegral_mul_const _ hFG,lintegral_add_left hF,
        hInv,← two_mul,mul_comm (2:ℝ≥0∞),mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num),mul_one]

theorem ginibreUnitaryKernelConvolutionSemigroup_le_at_one (k : ℕ)
    (p : ℝ → ComplexUnitary (Fin k) → ℝ≥0∞)
    (hMeas : ∀ t : ℝ, Measurable (p t))
    (hSG : ginibreKernelConvolutionSemigroup (complexUnitaryHaar (Fin k)) p)
    (hSym : ∀ t>0, ∀ a, p t a⁻¹=p t a) (hFinite : ∀ t>0, ∀ a, p t a≠⊤)
    {t : ℝ} (ht : 0<t) (a : ComplexUnitary (Fin k)) :
    p t a≤p t 1 := by
  apply ginibreKernelConvolutionSemigroup_le_at_one _ p hMeas hSG hSym hFinite _ ht a
  intro b
  let μ := complexUnitaryHaar (Fin k)
  have h := (measurePreserving_inv_complexUnitaryHaar (I:=Fin k)).comp
    (measurePreserving_mul_left μ b⁻¹)
  convert h using 1
  funext x
  simp only [Function.comp_apply,mul_inv_rev,inv_inv]

end NHBandPoisson
