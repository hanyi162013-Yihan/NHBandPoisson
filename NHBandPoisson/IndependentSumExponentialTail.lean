module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A sufficiently light independent nonnegative increment
multiplies a Gaussian-square-type tail by its exponential moment. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ}

theorem measureReal_map_add_Ioi_of_indepFun (hX : Measurable X) (hY : Measurable Y)
    (hInd : IndepFun X Y μ) (t : ℝ) :
    (μ.map (fun ω ↦ X ω+Y ω)).real (Ioi t) =
      ∫ ω, (μ.map X).real (Ioi (t-Y ω)) ∂μ := by
  let P (ω : Ω) := (X ω,Y ω)
  let F (p : ℝ × ℝ) := p.1+p.2
  let A := μ.map X
  let S := F ⁻¹' Ioi t
  have hP : Measurable P := hX.prodMk hY
  have hF : Measurable F := measurable_fst.add measurable_snd
  have hS : MeasurableSet S := hF measurableSet_Ioi
  have hMap : μ.map P = A.prod (μ.map Y) :=
    hInd.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  have hSection (y : ℝ) : (fun u ↦ (u,y)) ⁻¹' S = Ioi (t-y) := by
    ext u
    change t < u+y ↔ t-y < u
    exact sub_lt_iff_lt_add.symm
  have hM : Measurable (fun y ↦ A (Ioi (t-y))) :=
    (show Monotone (fun y ↦ A (Ioi (t-y))) from fun a b h ↦
      measure_mono (Ioi_subset_Ioi (sub_le_sub_left h _))).measurable
  have hFin : IsProbabilityMeasure A :=
    ⟨by rw [show A = μ.map X from rfl,Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change (μ.map (F ∘ P)).real (Ioi t) = _
  rw [measureReal_def,← Measure.map_map hF hP,hMap,Measure.map_apply hF measurableSet_Ioi,
    Measure.prod_apply_symm hS]
  simp_rw [hSection]
  rw [← integral_toReal hM.aemeasurable (ae_of_all _ fun _ ↦ measure_lt_top A _),
    integral_map hY.aemeasurable hM.ennreal_toReal.aestronglyMeasurable]
  rfl

set_option maxHeartbeats 2000000 in
theorem tendsto_scaled_tail_add_of_indepFun
    (hX : Measurable X) (hY : Measurable Y) (hInd : IndepFun X Y μ) {b K c : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) (hY₀ : ∀ ω, 0 ≤ Y ω)
    (hI : Integrable (fun ω ↦ Real.exp (3*b*Y ω)) μ)
    (hBound : ∀ t > (0:ℝ), Real.sqrt t*Real.exp (b*t)*(μ.map X).real (Ioi t) ≤ K)
    (hLimit : Tendsto (fun t : ℝ ↦ Real.sqrt t*Real.exp (b*t)*(μ.map X).real (Ioi t)) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ Real.sqrt t*Real.exp (b*t)*(μ.map (fun ω ↦ X ω+Y ω)).real (Ioi t))
      atTop (𝓝 (c*(∫ ω, Real.exp (b*Y ω) ∂μ))) := by
  let A := μ.map X
  let P (t : ℝ) := A.real (Ioi t)
  let W (t : ℝ) := Real.sqrt t*Real.exp (b*t)
  let F (t : ℝ) (ω : Ω) := W t*P (t-Y ω)
  let D := Real.sqrt 2*K+2/b
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : IsProbabilityMeasure A :=
    ⟨by rw [show A = μ.map X from rfl,Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hP₀ (t : ℝ) : 0 ≤ P t := ENNReal.toReal_nonneg
  have hP₁ (t : ℝ) : P t ≤ 1 := by
    have h := measureReal_mono (μ:=A) (subset_univ (Ioi t))
    change A.real (Ioi t) ≤ 1
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using h
  have hM (t : ℝ) : Measurable (fun y ↦ P (t-y)) :=
    (show Monotone (fun y ↦ P (t-y)) from fun a d h ↦
      measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left h _))).measurable
  have hWF (t y : ℝ) : Real.exp (b*t) = Real.exp (b*y)*Real.exp (b*(t-y)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hDom (t : ℝ) (ht : 1 ≤ t) (ω : Ω) : ‖F t ω‖ ≤ D*Real.exp (3*b*Y ω) := by
    let y := Y ω
    have hy : 0 ≤ y := hY₀ ω
    have ht₀ : 0 < t := zero_lt_one.trans_le ht
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (hP₀ _))]
    change W t*P (t-y) ≤ D*Real.exp (3*b*y)
    by_cases hHalf : 2*y ≤ t
    · have hS : 0 < t-y := by linarith
      have hSqrt : Real.sqrt t ≤ Real.sqrt 2*Real.sqrt (t-y) := by
        rw [← Real.sqrt_mul (by norm_num : 0 ≤ (2:ℝ))]
        exact Real.sqrt_le_sqrt (by linarith)
      have hBase := hBound (t-y) hS
      change W (t-y)*P (t-y) ≤ K at hBase
      calc
        W t*P (t-y) ≤ (Real.sqrt 2*Real.sqrt (t-y))*Real.exp (b*t)*P (t-y) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSqrt (Real.exp_pos _).le) (hP₀ _)
        _ = (Real.sqrt 2*Real.exp (b*y))*(W (t-y)*P (t-y)) := by
          unfold W
          rw [hWF t y]
          ring
        _ ≤ (Real.sqrt 2*Real.exp (b*y))*K := mul_le_mul_of_nonneg_left hBase (by positivity)
        _ ≤ D*Real.exp (3*b*y) := by
          have he : Real.exp (b*y) ≤ Real.exp (3*b*y) :=
            Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hb.le hy])
          have hh : Real.sqrt 2*K ≤ D := le_add_of_nonneg_right (by positivity)
          rw [show Real.sqrt 2*Real.exp (b*y)*K = (Real.sqrt 2*K)*Real.exp (b*y) by ring]
          exact mul_le_mul hh he (Real.exp_pos _).le hD
    · have hSqrt : Real.sqrt t ≤ t := Real.sqrt_le_self_iff.mpr (Or.inr ht)
      have hExp : t ≤ (2/b)*Real.exp (b*t/2) := by
        calc
          t = (2/b)*(b*t/2) := by field_simp [hb.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans (Real.add_one_le_exp _)) (by positivity)
      calc
        W t*P (t-y) ≤ W t*1 := mul_le_mul_of_nonneg_left (hP₁ _) (by unfold W; positivity)
        _ ≤ ((2/b)*Real.exp (b*t/2))*Real.exp (b*t) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (hSqrt.trans hExp) (Real.exp_pos _).le
        _ = (2/b)*Real.exp (3*b*t/2) := by rw [mul_assoc,← Real.exp_add]; congr 2; ring
        _ ≤ D*Real.exp (3*b*y) := by
          have hh : 2/b ≤ D := le_add_of_nonneg_left (by positivity)
          have he : 3*b*t/2 ≤ 3*b*y := by nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hHalf) hb.le]
          exact mul_le_mul hh (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hD
  have hPoint (ω : Ω) : Tendsto (fun t ↦ F t ω) atTop (𝓝 (c*Real.exp (b*Y ω))) := by
    let y := Y ω
    have hShift : Tendsto (fun t : ℝ ↦ t-y) atTop atTop :=
      tendsto_atTop_add_const_right _ (-y) tendsto_id
    have hL := hLimit.comp hShift
    have hInv : Tendsto (fun t : ℝ ↦ (t-y)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hShift
    have hR : Tendsto (fun t : ℝ ↦ Real.sqrt (1+y*(t-y)⁻¹)) atTop (𝓝 1) := by
      have h := (hInv.const_mul y).const_add 1
      simpa only [Function.comp_def,mul_zero,add_zero,Real.sqrt_one] using (Real.continuous_sqrt.tendsto _).comp h
    have h := (hR.mul hL).mul_const (Real.exp (b*y))
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (max 0 y)] with t ht
    have hS : 0 < t-y := sub_pos.mpr ((le_max_right _ _).trans_lt ht)
    have ht₀ : 0 < t := (le_max_left _ _).trans_lt ht
    have he : 1+y*(t-y)⁻¹ = t/(t-y) := by field_simp [hS.ne']; ring
    have hSqrt : Real.sqrt (1+y*(t-y)⁻¹)*Real.sqrt (t-y) = Real.sqrt t := by
      rw [he,Real.sqrt_div ht₀.le,div_mul_cancel₀ _ (Real.sqrt_pos_of_pos hS).ne']
    change Real.sqrt (1+y*(t-y)⁻¹)*(W (t-y)*P (t-y))*Real.exp (b*y) = W t*P (t-y)
    unfold W
    rw [hWF t y,← hSqrt]
    ring
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=μ) (F:=F) (f:=fun ω ↦ c*Real.exp (b*Y ω)) (fun ω ↦ D*Real.exp (3*b*Y ω))
    (Eventually.of_forall fun t ↦ ((hM t).comp hY |>.const_mul (W t)).aestronglyMeasurable)
    ((eventually_ge_atTop (1:ℝ)).mono fun t ht ↦ ae_of_all _ (hDom t ht))
    (hI.const_mul D) (ae_of_all _ hPoint)
  rw [integral_const_mul] at h
  refine h.congr fun t ↦ ?_
  rw [measureReal_map_add_Ioi_of_indepFun hX hY hInd]
  change (∫ ω, W t*P (t-Y ω) ∂μ) = W t*∫ ω, P (t-Y ω) ∂μ
  rw [integral_const_mul]

end NHBandPoisson
