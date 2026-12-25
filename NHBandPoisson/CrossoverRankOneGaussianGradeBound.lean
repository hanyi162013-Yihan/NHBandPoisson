module

public import NHBandPoisson.GinibreDiagonalIntervalExponential
public import Mathlib.MeasureTheory.Function.L2Space

/-! Averaging the disjoint-interval minor bound preserves the factorial
denominator of each mixed determinant grade. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem memLp_two_mul_three_and_integral_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {a b c : Ω→ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) (hc : AEStronglyMeasurable c μ)
    (hA : Integrable (fun x ↦ a x^4) μ) (hB : Integrable (fun x ↦ b x^8) μ)
    (hC : Integrable (fun x ↦ c x^8) μ) :
    MemLp (fun x ↦ a x*b x*c x) 2 μ ∧
      (∫ x,(a x*b x*c x)^2 ∂μ) ≤
        (∫ x,a x^4 ∂μ)/2+((∫ x,b x^8 ∂μ)+(∫ x,c x^8 ∂μ))/4 := by
  let F (x : Ω) := (a x*b x*c x)^2
  let G (x : Ω) := a x^4/2+(b x^8+c x^8)/4
  have hG : Integrable G μ := (hA.div_const _).add ((hB.add hC).div_const _)
  have hPoint (x : Ω) : F x≤G x := by
    unfold F G
    nlinarith only [sq_nonneg (a x^2-b x^2*c x^2),sq_nonneg (b x^4-c x^4)]
  have hM := (ha.mul hb).mul hc
  have hF : Integrable F μ := hG.mono' (hM.pow 2) (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hPoint x)
  refine ⟨(memLp_two_iff_integrable_sq hM).mpr hF,(integral_mono hF hG hPoint).trans_eq ?_⟩
  unfold G
  have hA' : Integrable (fun x ↦ a x^4/2) μ := hA.div_const _
  have hBC : Integrable (fun x ↦ b x^8+c x^8) μ := hB.add hC
  have hBC' : Integrable (fun x ↦ (b x^8+c x^8)/4) μ := hBC.div_const _
  rw [integral_add hA' hBC',integral_div,integral_div,integral_add hB hC]

set_option maxHeartbeats 1300000 in
/-- The remaining regular-chart weight can be any nonnegative function
with a finite second moment under the zero-sum tangent Gaussian. -/
theorem exists_integral_crossoverRankOneGaussianGrade_comp_le {δ T : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ A>0, ∃ B>0, ∀ (l p : ℕ) {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ((l+1:ℝ)/W)≤T → ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        (ι : Ω→(Fin l→ℝ)), Measurable ι → μ.map ι=ginibreScalarTangentFreeLaw l q W →
      ∀ (t : ℂ) (w : Ω→ℝ) (g : Ω→ℂ),
      MemLp w 2 μ → (∀ x, 0≤w x) → AEStronglyMeasurable g μ →
      (∀ x, ‖g x‖≤
        (w x*Real.exp (ginibreScalarDiagonalIntervalSupport p (ι x)))*
          (((l+1:ℝ)*‖t‖)^p/(p.factorial:ℝ))) →
      Integrable g μ ∧
        (∫ x, ‖g x‖ ∂μ) ≤
          Real.sqrt (∫ x,w x^2 ∂μ)*A*((B*((l+1:ℝ)*‖t‖))^p/(p.factorial:ℝ)) := by
  obtain ⟨C,hC,D,hD,hExp⟩ := exists_integral_exp_ginibreScalarDiagonalIntervalSupport_le hδ hδ'
  let A := Real.exp (2*D*T)
  let B := Real.exp (C*Real.sqrt T)
  refine ⟨A,Real.exp_pos _,B,Real.exp_pos _,?_⟩
  intro l p q W hq hBulk hW hTime Ω _ μ ι hι hLaw t w g hw hNonneg hg hPoint
  let F (x : Ω) := ginibreScalarDiagonalIntervalSupport p (ι x)
  let E (x : Ω) := Real.exp (F x)
  let M := (((l+1:ℝ)*‖t‖)^p/(p.factorial:ℝ))
  let H (x : Ω) := w x*E x
  have hM : 0≤M := by unfold M; positivity
  have hGaussian := hExp l hq hBulk hW p (t:=2) (by norm_num)
  have hSq (x : Ω) : E x^2=Real.exp (2*F x) := by
    unfold E
    rw [← Real.exp_nat_mul]
    norm_num
  let G (v : Fin l→ℝ) := Real.exp (2*ginibreScalarDiagonalIntervalSupport p v)
  have hIG : Integrable G (μ.map ι) := hLaw.symm ▸ hGaussian.1
  have hIntSq : Integrable (fun x ↦ E x^2) μ := by
    simp_rw [hSq]
    exact (integrable_map_measure hIG.aestronglyMeasurable hι.aemeasurable).mp hIG
  have hMeas : AEStronglyMeasurable E μ := by
    have h := Real.continuous_sqrt.comp_aestronglyMeasurable hIntSq.aestronglyMeasurable
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    exact Real.sqrt_sq (Real.exp_nonneg _)
  have hE₂ : MemLp E 2 μ := (memLp_two_iff_integrable_sq hMeas).mpr hIntSq
  have hH : Integrable H μ := hw.integrable_mul hE₂
  have hgInt : Integrable g μ :=
    (hH.mul_const M).mono' hg (ae_of_all _ hPoint)
  refine ⟨hgInt,?_⟩
  have hComp : (∫ x, ‖g x‖ ∂μ)≤(∫ x,H x ∂μ)*M := by
    rw [← integral_mul_const]
    exact integral_mono hgInt.norm (hH.mul_const M) hPoint
  have hc : (2:ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hTwo : ENNReal.ofReal (2:ℝ)=2 := by norm_num
  have hProd : (∫ x,H x ∂μ)≤Real.sqrt (∫ x,w x^2 ∂μ)*Real.sqrt (∫ x,E x^2 ∂μ) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc (ae_of_all _ hNonneg)
      (ae_of_all _ (fun x ↦ Real.exp_nonneg (F x))) (hTwo.symm ▸ hw) (hTwo.symm ▸ hE₂)
    simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h
  have hG : Real.sqrt (∫ x,E x^2 ∂μ)≤A*B^p := by
    have hSquare : (∫ x,E x^2 ∂μ)≤
        Real.exp (C*2*(p:ℝ)*Real.sqrt ((l+1:ℝ)/W)+D*2^2*((l+1:ℝ)/W)) := by
      simp_rw [hSq]
      change (∫ x,G (ι x) ∂μ)≤_
      rw [← integral_map hι.aemeasurable hIG.aestronglyMeasurable,hLaw]
      exact hGaussian.2
    have h := Real.sqrt_le_sqrt hSquare
    rw [← Real.exp_half] at h
    refine h.trans ?_
    have hRoot := Real.sqrt_le_sqrt hTime
    have hLin : C*2*(p:ℝ)*Real.sqrt ((l+1:ℝ)/W)≤C*2*(p:ℝ)*Real.sqrt T :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    have hQuad : D*2^2*((l+1:ℝ)/W)≤D*2^2*T :=
      mul_le_mul_of_nonneg_left hTime (by positivity)
    unfold A B
    rw [← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hLin,hQuad]
  refine hComp.trans ((mul_le_mul_of_nonneg_right
    (hProd.trans (mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _))) hM).trans_eq ?_)
  unfold M
  rw [mul_pow B (((l+1:ℝ)*‖t‖))]
  ring

theorem exists_integral_crossoverRankOneGaussianGrade_le {δ T : ℝ}
    (hδ : 0<δ) (hδ' : δ≤1) :
    ∃ A>0, ∃ B>0, ∀ (l p : ℕ) {q W : ℝ}, 0≤q → q≤1-δ → 0<W →
      ((l+1:ℝ)/W)≤T → ∀ (t : ℂ) (w : (Fin l→ℝ)→ℝ) (g : (Fin l→ℝ)→ℂ),
      let μ := ginibreScalarTangentFreeLaw l q W
      MemLp w 2 μ → (∀ x, 0≤w x) → AEStronglyMeasurable g μ →
      (∀ x, ‖g x‖≤
        (w x*Real.exp (ginibreScalarDiagonalIntervalSupport p x))*
          (((l+1:ℝ)*‖t‖)^p/(p.factorial:ℝ))) →
      Integrable g μ ∧
        (∫ x, ‖g x‖ ∂μ) ≤
          Real.sqrt (∫ x,w x^2 ∂μ)*A*((B*((l+1:ℝ)*‖t‖))^p/(p.factorial:ℝ)) := by
  obtain ⟨A,hA,B,hB,H⟩ := exists_integral_crossoverRankOneGaussianGrade_comp_le (T:=T) hδ hδ'
  refine ⟨A,hA,B,hB,?_⟩
  intro l p q W hq hBulk hW hTime
  exact H l p hq hBulk hW hTime _ id measurable_id Measure.map_id

end NHBandPoisson
