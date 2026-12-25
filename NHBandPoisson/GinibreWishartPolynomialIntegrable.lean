module

public import NHBandPoisson.GinibreWishartTraceMoments
public import NHBandPoisson.GaussianProductPowerMoments
public import NHBandPoisson.GinibreRadialMonomial

/-! Fixed-width scaled Wishart laws integrate all polynomially bounded functions. -/

@[expose] public noncomputable section

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

theorem integrable_ginibreScaledWishartLaw_of_norm_le (hk : 0 < k)
    {r : ℕ} (hkr : k ≤ r) (w : ℝ≥0) (hw : 0 < w)
    (f : M → ℂ) (hf : Measurable f) (p : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hGrow : ∀ A, ‖f A‖ ≤ C*(1+‖A‖)^p) :
    Integrable f (ginibreScaledWishartLaw (w:ℝ) r k) := by
  let μ := ginibreScaledWishartLaw (w:ℝ) r k
  let a := (w:ℝ)/(2*((p:ℝ)+1))
  let c := 1+a⁻¹
  have hw' : 0 < (w:ℝ) := hw
  have ha : 0 < a := by positivity
  have hc : 0 ≤ c := by positivity
  have haW : (p:ℝ)*a < (w:ℝ) := by
    have h : 0 < 2*((p:ℝ)+1) := by positivity
    change (p:ℝ)*((w:ℝ)/(2*((p:ℝ)+1))) < (w:ℝ)
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ h).mpr (by nlinarith only [hw',mul_nonneg (Nat.cast_nonneg p) hw'.le])
  have hP (A : M) (hA : A.PosDef) : ‖f A‖ ≤ C*c^p*Real.exp (((p:ℝ)*a)*A.trace.re) := by
    have hTr : 0 ≤ A.trace.re := (Complex.nonneg_iff.mp hA.posSemidef.trace_nonneg).1
    have hNorm : ‖A‖ ≤ A.trace.re := (Matrix.norm_le_iff hTr).mpr (norm_apply_le_trace_re_of_posDef hA)
    have h1 : 1+‖A‖ ≤ c*Real.exp (a*A.trace.re) := by
      calc
        _ ≤ c*(1+a*A.trace.re) := by
          unfold c
          have hEq : a⁻¹*(a*A.trace.re)=A.trace.re := by
            rw [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
          nlinarith only [hNorm,hEq,inv_nonneg.mpr ha.le,mul_nonneg ha.le hTr]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by simpa only [add_comm] using Real.add_one_le_exp (a*A.trace.re)) hc
    refine (hGrow A).trans ?_
    rw [mul_assoc,show (p:ℝ)*a*A.trace.re = (p:ℝ)*(a*A.trace.re) by ring,
      Real.exp_nat_mul,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 p) hC
  have hAE : ∀ᵐ A ∂μ, A.PosDef := ae_ginibreScaledWishartLaw_posDef_of_le w hw hkr
  have hCont : Continuous (fun A : M ↦ Real.exp (((p:ℝ)*a)*A.trace.re)) :=
    Real.continuous_exp.comp ((Complex.continuous_re.comp continuous_id.matrix_trace).const_mul _)
  refine ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_norm f).mpr ?_⟩
  calc
    _ ≤ ∫⁻ A : M, ENNReal.ofReal (C*c^p)*ENNReal.ofReal (Real.exp (((p:ℝ)*a)*A.trace.re)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hAE] with A hA
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hP A hA)
    _ < ⊤ := by
      rw [lintegral_const_mul _ hCont.measurable.ennreal_ofReal,
        lintegral_exp_ginibreScaledWishartLaw_trace hk (hk.trans_le hkr) (w:ℝ) hw' _ haW]
      exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).lt_top

theorem integrable_ginibreWishart_tilted_monomial (hk : 0 < k) (w : ℝ≥0) (hw : 0 < w)
    (n : ℕ) (Ξ : M) {p : ℕ} (a : Fin p → Option (Fin k × Fin k)) :
    Integrable (fun A : M ↦ (A+Ξ).det^n*ginibreRadialMonomial a A)
      (ginibreScaledWishartLaw (w:ℝ) k k) := by
  have hD : Continuous (fun A : M ↦ (A+Ξ).det^n) := (continuous_id.add continuous_const).matrix_det.pow n
  have hM := (differentiable_ginibreRadialMonomial a).continuous
  let C := ((k.factorial:ℝ)*(1+‖Ξ‖)^k)^n
  refine integrable_ginibreScaledWishartLaw_of_norm_le hk le_rfl w hw _ (hD.mul hM).measurable
    (k*n+p) (show 0 ≤ C by positivity) ?_
  intro A
  have hBound : ‖A+Ξ‖ ≤ (1+‖Ξ‖)*(1+‖A‖) := by
    nlinarith only [norm_add_le A Ξ,mul_nonneg (norm_nonneg Ξ) (norm_nonneg A)]
  have hDet : ‖(A+Ξ).det‖ ≤ (k.factorial:ℝ)*((1+‖Ξ‖)*(1+‖A‖))^k := by
    simpa only [Fintype.card_fin,Fintype.card_perm] using norm_det_le_of_entries_le (A+Ξ)
      (fun i j ↦ (Matrix.norm_entry_le_entrywise_sup_norm (A+Ξ) (i:=i) (j:=j)).trans hBound)
  rw [norm_mul,norm_pow]
  calc
    _ ≤ ((k.factorial:ℝ)*((1+‖Ξ‖)*(1+‖A‖))^k)^n*(1+‖A‖)^p :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hDet _) (norm_ginibreRadialMonomial_le a A)
        (norm_nonneg _) (by positivity)
    _ = _ := by unfold C; rw [pow_add,mul_pow (1+‖Ξ‖),← mul_assoc,mul_pow,← pow_mul,mul_assoc]

theorem integrable_ginibreWishart_shifted_monomial (hk : 0 < k) {r : ℕ} (hkr : k ≤ r)
    (w : ℝ≥0) (hw : 0 < w) (Ξ : M) {p : ℕ} (a : Fin p → Option (Fin k × Fin k)) :
    Integrable (fun A : M ↦ ginibreRadialMonomial a (A-Ξ)) (ginibreScaledWishartLaw (w:ℝ) r k) := by
  have hS : Continuous (fun A : M ↦ A-Ξ) := continuous_id.sub continuous_const
  have hM := (differentiable_ginibreRadialMonomial a).continuous.comp hS
  refine integrable_ginibreScaledWishartLaw_of_norm_le hk hkr w hw _ hM.measurable p
    (show 0 ≤ (1+‖Ξ‖)^p by positivity) ?_
  intro A
  rw [← mul_pow]
  refine (norm_ginibreRadialMonomial_le a _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
  nlinarith only [norm_sub_le A Ξ,mul_nonneg (norm_nonneg Ξ) (norm_nonneg A)]

end NHBandPoisson
