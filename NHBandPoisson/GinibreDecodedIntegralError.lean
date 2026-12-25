module

public import NHBandPoisson.GinibreAngularAbsoluteLikelihood
public import Mathlib.MeasureTheory.Integral.Prod

/-! The determinant error under the absolute angular measure controls
the original signed integral, with the angular normalization error
added separately. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 6500000 in
theorem integrable_and_enorm_ginibreDecodedIntegral_sub_le
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ω : Measure Y) [IsFiniteMeasure μ] [IsProbabilityMeasure ω]
    (M : Y→ℂ) (hM : Measurable M) (hMI : Integrable M ω)
    (F : X×Y→ℂ) (hF : Measurable F) (c : ℂ) {D : ℝ≥0∞} (hD : D≠⊤)
    (hL : (∫⁻ x : X×Y,‖F x-c‖ₑ ∂μ.prod (ω.withDensity (fun y ↦ ‖M y‖ₑ)))≤D) :
    Integrable (fun x : X×Y ↦ M x.2*F x) (μ.prod ω) ∧
      (∫⁻ x : X×Y,‖M x.2*F x‖ₑ ∂μ.prod ω)≤
        D+μ Set.univ*‖c‖ₑ*(∫⁻ y,‖M y‖ₑ ∂ω) ∧
      ‖(∫ x : X×Y,M x.2*F x ∂μ.prod ω)-(μ.real Set.univ:ℂ)*c‖ₑ ≤
        D+μ Set.univ*‖c‖ₑ*(∫⁻ y,‖M y-1‖ₑ ∂ω) := by
  let ν := μ.prod ω
  let W (x : X×Y) := M x.2*F x
  let B (x : X×Y) := M x.2*c
  let R (x : X×Y) := M x.2*(F x-c)
  have hWeight : μ.prod (ω.withDensity (fun y ↦ ‖M y‖ₑ)) =
      ν.withDensity (fun x ↦ ‖M x.2‖ₑ) := prod_withDensity_right hM.enorm
  have hB : Integrable B ν := by
    have h := (integrable_const (1:ℂ) (μ:=μ)).mul_prod (hMI.mul_const c)
    exact h.congr (ae_of_all _ fun x ↦ one_mul _)
  have hL' : (∫⁻ x,‖R x‖ₑ ∂ν)≤D := by
    have hWm : Measurable (fun x : X×Y ↦ ‖M x.2‖ₑ) := (hM.comp measurable_snd).enorm
    have hFm : Measurable (fun x : X×Y ↦ ‖F x-c‖ₑ) := (hF.sub_const c).enorm
    rw [hWeight,lintegral_withDensity_eq_lintegral_mul _ hWm hFm] at hL
    exact (lintegral_congr fun x ↦ enorm_mul (M x.2) (F x-c)).trans_le hL
  have hR : Integrable R ν :=
    ⟨((hM.comp measurable_snd).mul (hF.sub measurable_const)).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (hL'.trans_lt (lt_top_iff_ne_top.mpr hD))⟩
  have hSum (x : X×Y) : R x+B x=W x := by
    unfold R B W
    ring
  have hI : Integrable W ν := (hR.add hB).congr (ae_of_all _ hSum)
  have hBNorm : (∫⁻ x : X×Y,‖B x‖ₑ ∂ν)=μ Set.univ*‖c‖ₑ*(∫⁻ y,‖M y‖ₑ ∂ω) := by
    have hEq (x : X×Y) : ‖B x‖ₑ=(fun _ : X ↦ ‖c‖ₑ) x.1*(fun y ↦ ‖M y‖ₑ) x.2 := by
      change ‖M x.2*c‖ₑ=‖c‖ₑ*‖M x.2‖ₑ
      rw [enorm_mul,mul_comm]
    simp_rw [hEq]
    rw [lintegral_prod_mul measurable_const.aemeasurable hM.enorm.aemeasurable,lintegral_const,mul_comm ‖c‖ₑ]
  have hWNorm : (∫⁻ x : X×Y,‖W x‖ₑ ∂ν)≤D+μ Set.univ*‖c‖ₑ*(∫⁻ y,‖M y‖ₑ ∂ω) := by
    have hPt (x : X×Y) : ‖W x‖ₑ≤‖R x‖ₑ+‖B x‖ₑ := by
      rw [← hSum x]
      exact enorm_add_le _ _
    refine (lintegral_mono hPt).trans ?_
    have hBm : Measurable (fun x : X×Y ↦ ‖B x‖ₑ) := ((hM.comp measurable_snd).mul_const c).enorm
    rw [lintegral_add_right _ hBm,hBNorm]
    exact add_le_add hL' le_rfl
  refine ⟨hI,hWNorm,?_⟩
  have hIB : (∫ x,B x ∂ν)=(μ.real Set.univ:ℂ)*(∫ y,M y ∂ω)*c := by
    calc
      _ = ∫ x : X×Y,(1:ℂ)*((fun y ↦ M y*c) x.2) ∂ν :=
        integral_congr_ae (ae_of_all _ fun _ ↦ (one_mul _).symm)
      _ = (∫ _ : X,(1:ℂ) ∂μ)*(∫ y,M y*c ∂ω) :=
        integral_prod_mul (fun _ : X ↦ (1:ℂ)) (fun y ↦ M y*c)
      _ = _ := by
        rw [integral_const,integral_mul_const,Complex.real_smul,mul_one,mul_assoc]
  have hM' : (∫ y,M y-1 ∂ω)=(∫ y,M y ∂ω)-1 := by
    rw [integral_sub hMI (integrable_const (1:ℂ))]
    simp
  have hEq : (∫ x,W x ∂ν)-(μ.real Set.univ:ℂ)*c =
      (∫ x,R x ∂ν)+(μ.real Set.univ:ℂ)*c*(∫ y,M y-1 ∂ω) := by
    have hInt : (∫ x,W x ∂ν)=(∫ x,R x ∂ν)+∫ x,B x ∂ν := by
      rw [← integral_add hR hB]
      exact integral_congr_ae (ae_of_all _ fun x ↦ (hSum x).symm)
    rw [hInt,hIB,hM']
    ring
  have hNormMass : ‖(μ.real Set.univ:ℂ)‖ₑ = μ Set.univ := by
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg,ofReal_measureReal]
  calc
    _ = ‖(∫ x,R x ∂ν)+(μ.real Set.univ:ℂ)*c*(∫ y,M y-1 ∂ω)‖ₑ :=
      congrArg (fun z : ℂ ↦ ‖z‖ₑ) hEq
    _ ≤ ‖∫ x,R x ∂ν‖ₑ+‖(μ.real Set.univ:ℂ)*c*(∫ y,M y-1 ∂ω)‖ₑ := enorm_add_le _ _
    _ ≤ _ := by
      rw [enorm_mul,enorm_mul,hNormMass]
      exact add_le_add ((enorm_integral_le_lintegral_enorm R).trans hL')
        (mul_le_mul' le_rfl (enorm_integral_le_lintegral_enorm _))

end NHBandPoisson
