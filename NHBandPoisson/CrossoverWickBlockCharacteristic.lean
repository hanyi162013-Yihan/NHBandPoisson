module

public import NHBandPoisson.CrossoverCharacteristicBlockCovariance
public import NHBandPoisson.CrossoverWickBlockMoments

/-! Fixed cubic Wick blocks decorrelate from observations whose
first-order term is linear in the Gaussian innovations. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {I K E : Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 8500000 in
theorem exists_norm_integral_crossoverWickBlock_characteristic_covariance_le
    (B : Finset K) (u : K→Fin 3→I) (c : K→ℝ) {C : ℝ} (hC : 0≤C) :
    let μ := Measure.pi (fun _ : I ↦ gaussianReal 0 1)
    let w := crossoverWickBlockPolynomial B u c
    let A (x : I→ℝ) := ∑ i, |x i|
    ∃ R>0,∀ {t α : ℝ},0<t → t≤1 → ∀ (V : (I→ℝ)→E) (D : (I→ℝ)→L[ℝ] E) (v : E),
      Integrable V μ →
      (∀ x,‖D x‖≤Real.sqrt t*C*A x) → (∀ x,‖V x-v-D x‖≤t*C*(A x)^2) →
      let f x := Complex.exp (Complex.I*(↑(α*w x):ℂ))
      ‖(∫ x,f x • V x ∂μ)-(∫ x,f x ∂μ) • (∫ x,V x ∂μ)‖≤
        R*(|α| * t+α^2*Real.sqrt t) := by
  intro μ w A
  let F (x : I→ℝ) := C*A x
  let G (x : I→ℝ) := C*(A x)^2
  have hA₀ (x : I→ℝ) : 0≤A x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hW₂ : MemLp w 2 μ := memLp_crossoverWickBlockPolynomial_two B u c
  have hW₄ : MemLp w 4 μ := memLp_crossoverWickBlockPolynomial_nat B u c 4
  have hA₂ : MemLp A 2 μ := memLp_sum_abs_standardGaussianCoordinates 2
  have hA₄ : MemLp A 4 μ := memLp_sum_abs_standardGaussianCoordinates 4
  have hWq : MemLp (fun x ↦ (w x)^2) 2 μ := by
    have h := hW₄.norm_rpow_div (2:ℝ≥0∞)
    have hE : (4:ℝ≥0∞)/2=2 := by
      rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    rw [hE] at h
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h
  have hAq : MemLp (fun x ↦ (A x)^2) 2 μ := by
    have h := hA₄.norm_rpow_div (2:ℝ≥0∞)
    have hE : (4:ℝ≥0∞)/2=2 := by
      rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top]
    rw [hE] at h
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h
  have hF : MemLp F 2 μ := hA₂.const_smul C
  have hG : MemLp G 2 μ := hAq.const_smul C
  have hWG : Integrable (fun x ↦ |w x| * G x) μ := by
    change Integrable ((fun x : I→ℝ ↦ |w x|) * G) μ
    simpa only [Real.norm_eq_abs] using hW₂.norm.integrable_mul hG
  have hWF : Integrable (fun x ↦ (w x)^2*F x) μ := hWq.integrable_mul hF
  obtain ⟨R,hR,hCov⟩ := exists_norm_integral_characteristic_block_covariance_le (E:=E) μ w F G
    (hW₂.integrable (by norm_num)) (hWq.integrable (by norm_num))
    (hF.integrable (by norm_num)) (hG.integrable (by norm_num))
    (fun x ↦ mul_nonneg hC (hA₀ x)) (fun x ↦ mul_nonneg hC (sq_nonneg _))
    hWG hWF (integral_crossoverWickBlockPolynomial B u c)
  refine ⟨R,hR,?_⟩
  intro t α ht ht₁ V D v hV hD hTail
  have hD₀ : (∫ x,(w x:ℂ) • D x ∂μ)=0 := by
    have hEq (x : I→ℝ) : (w x:ℂ) • D x=w x • D x :=
      (RCLike.real_smul_eq_coe_smul (K:=ℂ) (w x) (D x)).symm
    simp_rw [hEq]
    exact integral_crossoverWickBlockPolynomial_smul_continuousLinear B u c D
  exact hCov ht ht₁ V D v hV D.continuous.aestronglyMeasurable
    (fun x ↦ (hD x).trans_eq (mul_assoc _ _ _))
    (fun x ↦ (hTail x).trans_eq (mul_assoc _ _ _)) hD₀

end NHBandPoisson
