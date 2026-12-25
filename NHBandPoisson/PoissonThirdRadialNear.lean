module

public import NHBandPoisson.PoissonRadialGapLaw
public import NHBandPoisson.UnitExponentialMoments

/-! Three Poisson atoms can compete for nearest position on a short
segment only if the first two positive radial spacings are small. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def thirdRadialNearEvent (r : ℝ) : Set State :=
  {x | ‖radialSpectralPoint x 2‖ ≤ ‖radialSpectralPoint x 0‖ + 2*r}

theorem measurableSet_thirdRadialNearEvent (r : ℝ) : MeasurableSet (thirdRadialNearEvent r) := by
  exact measurableSet_le (measurable_radialSpectralPoint 2).norm
    ((measurable_radialSpectralPoint 0).norm.add_const (2*r))

private theorem unitExp_Iic_le_ofReal (t : ℝ) : expMeasure 1 (Iic t) ≤ ENNReal.ofReal t := by
  have h : (expMeasure 1).real (Iic t) ≤ max t 0 := by
    rw [← cdf_eq_real, cdf_expMeasure_eq zero_lt_one]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, max_eq_left ht, one_mul]
      linarith only [Real.add_one_le_exp (-t)]
    · simp [ht, max_eq_right (le_of_not_ge ht)]
  rw [← ofReal_measureReal (measure_ne_top (expMeasure 1) (Iic t))]
  exact (ENNReal.ofReal_le_ofReal h).trans_eq (by simp)

private theorem integral_unitExp_sq_add_two :
    (∫ t : ℝ, (t+2)^2 ∂expMeasure 1) = 10 := by
  have h₁ : Integrable (fun t : ℝ ↦ 4*t) (expMeasure 1) := by
    simpa only [pow_one] using (integrable_unitExp_pow 1).const_mul 4
  have h₀ : Integrable (fun _ : ℝ ↦ (4 : ℝ)) (expMeasure 1) := integrable_const _
  have hEq : (fun t : ℝ ↦ (t+2)^2) = fun t ↦ t^2 + 4*t + 4 := by funext t; ring
  have hA : (∫ t : ℝ, t^2 + 4*t + 4 ∂expMeasure 1) =
      (∫ t : ℝ, t^2 + 4*t ∂expMeasure 1) + ∫ _ : ℝ, (4 : ℝ) ∂expMeasure 1 :=
    integral_add ((integrable_unitExp_pow 2).add h₁) h₀
  have hB : (∫ t : ℝ, t^2 + 4*t ∂expMeasure 1) =
      (∫ t : ℝ, t^2 ∂expMeasure 1) + ∫ t : ℝ, 4*t ∂expMeasure 1 :=
    integral_add (integrable_unitExp_pow 2) h₁
  rw [hEq, hA, hB, integral_const_mul, integral_const,
    integral_unitExp_pow, show (∫ t : ℝ,t ∂expMeasure 1) = 1 by simpa using integral_unitExp_pow 1,
    probReal_univ]
  norm_num

private theorem lintegral_unitExp_nearBound (c : ℝ) (hc : 0 ≤ c) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((c*(t+2))^2) ∂expMeasure 1) = ENNReal.ofReal (10*c^2) := by
  have h₁ : Integrable (fun t : ℝ ↦ 4*t) (expMeasure 1) := by
    simpa only [pow_one] using (integrable_unitExp_pow 1).const_mul 4
  have hI : Integrable (fun t : ℝ ↦ (t+2)^2) (expMeasure 1) := by
    have hEq : (fun t : ℝ ↦ (t+2)^2) = fun t ↦ t^2 + 4*t + 4 := by funext t; ring
    rw [hEq]
    exact ((integrable_unitExp_pow 2).add h₁).add (integrable_const _)
  have hEq (t : ℝ) : (c*(t+2))^2 = c^2*(t+2)^2 := by ring
  simp_rw [hEq]
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_unitExp_sq_add_two, mul_comm]

private theorem measure_pi_three_smallGaps (c : ℝ) (hc : 0 ≤ c) :
    (Measure.pi (fun _ : Fin 3 ↦ expMeasure 1))
      {u | u 1 ≤ c*(u 0+2) ∧ u 2 ≤ c*(u 0+2)} ≤ ENNReal.ofReal (10*c^2) := by
  let ν := expMeasure 1
  let f (t : ℝ) := c*(t+2)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let E : Set (ℝ × (Fin 2 → ℝ)) := {p | ∀ j, p.2 j ≤ f p.1}
  have hF : Measurable f := by unfold f; fun_prop
  have hE : MeasurableSet E := by
    have hS : E = ⋂ j : Fin 2, {p : ℝ × (Fin 2 → ℝ) | p.2 j ≤ f p.1} := by
      ext p
      simp only [E, mem_setOf_eq, mem_iInter]
    rw [hS]
    exact MeasurableSet.iInter fun j ↦
      measurableSet_le ((measurable_pi_apply j).comp measurable_snd) (hF.comp measurable_fst)
  have hPre : e ⁻¹' E = {u | u 1 ≤ c*(u 0+2) ∧ u 2 ≤ c*(u 0+2)} := by
    ext u
    change (∀ j : Fin 2, u ((0 : Fin 3).succAbove j) ≤ f (u 0)) ↔ _
    rw [Fin.forall_fin_two]
    rfl
  have hMap : Measure.map e (Measure.pi (fun _ : Fin 3 ↦ ν)) =
      ν.prod (Measure.pi (fun _ : Fin 2 ↦ ν)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ ν) 0).map_eq
  rw [← hPre, ← Measure.map_apply e.measurable hE, hMap, Measure.prod_apply hE,
    ← lintegral_unitExp_nearBound c hc]
  apply lintegral_mono_ae
  filter_upwards [ae_unitExp_nonneg] with t ht
  have hFiber : Prod.mk t ⁻¹' E = univ.pi (fun _ : Fin 2 ↦ Iic (f t)) := by
    ext u
    change (∀ j : Fin 2, u j ≤ f t) ↔ _
    simpa only [mem_univ_pi, mem_Iic]
  rw [hFiber, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (pow_le_pow_left' (unitExp_Iic_le_ofReal (f t)) 2).trans_eq
    (ENNReal.ofReal_pow (show 0 ≤ f t from mul_nonneg hc (by linarith)) _).symm

theorem real_thirdRadialNearEvent_le {r : ℝ} (hr : 0 ≤ r) (h₁ : r ≤ 1) :
    law.real (thirdRadialNearEvent r) ≤ 160*Real.pi^2*r^2 := by
  let c := 4*Real.pi*r
  let F (x : State) (j : Fin 3) := radialAreaGap x j.val
  let E : Set (Fin 3 → ℝ) := {u | u 1 ≤ c*(u 0+2) ∧ u 2 ≤ c*(u 0+2)}
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_radialAreaGap j.val
  have hc : 0 ≤ c := by unfold c; positivity
  have hE : MeasurableSet E := by
    have h₀ : Measurable (fun u : Fin 3 → ℝ ↦ u 0) :=
      measurable_pi_apply (0 : Fin 3)
    have hThreshold : Measurable (fun u : Fin 3 → ℝ ↦ c*(u 0+2)) :=
      measurable_const.mul (h₀.add_const (2 : ℝ))
    exact (measurableSet_le (measurable_pi_apply (1 : Fin 3)) hThreshold).inter
      (measurableSet_le (measurable_pi_apply (2 : Fin 3)) hThreshold)
  have hSub : ∀ᵐ x ∂law, x ∈ thirdRadialNearEvent r → x ∈ F ⁻¹' E := by
    filter_upwards [ae_radialAreaArrival_strictMono] with x hx hn
    let A := radialAreaArrival x
    let R := ‖radialSpectralPoint x 0‖
    let P := ‖radialSpectralPoint x 2‖
    have hR : 0 ≤ R := norm_nonneg _
    have hP : 0 ≤ P := norm_nonneg _
    have hPP : P ≤ R+2*r := hn
    have hPi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hRle : R ≤ A 0+1 := by
      change R ≤ Real.pi*R^2+1
      have h := le_mul_of_one_le_left (sq_nonneg R) hPi
      nlinarith only [h, sq_nonneg (R - 1/2)]
    have hArea : A 2 - A 0 ≤ c*(A 0+2) := by
      calc
        _ = Real.pi * (P^2 - R^2) := by
          change Real.pi*P^2 - Real.pi*R^2 = _
          ring
        _ ≤ Real.pi * ((R+2*r)^2-R^2) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_left₀ hP hPP 2) _) Real.pi_pos.le
        _ = c*(R+r) := by dsimp [c]; ring
        _ ≤ c*(A 0+2) := mul_le_mul_of_nonneg_left (by linarith only [hRle,h₁]) hc
    change radialAreaGap x 1 ≤ c*(radialAreaGap x 0+2) ∧
      radialAreaGap x 2 ≤ c*(radialAreaGap x 0+2)
    change A 1-A 0 ≤ c*(A 0+2) ∧ A 2-A 1 ≤ c*(A 0+2)
    have h01 : A 0 ≤ A 1 := hx.monotone (by decide)
    have h12 : A 1 ≤ A 2 := hx.monotone (by decide)
    exact ⟨by linarith, by linarith⟩
  have hBound : law (thirdRadialNearEvent r) ≤ ENNReal.ofReal (10*c^2) := by
    refine (measure_mono_ae hSub).trans ?_
    rw [← Measure.map_apply hF hE, show law.map F = _ from map_law_radialAreaGap_prefix 3]
    exact measure_pi_three_smallGaps c hc
  rw [show 160*Real.pi^2*r^2 = 10*c^2 by dsimp [c]; ring]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound).trans_eq (ENNReal.toReal_ofReal (by positivity))

end NHBandPoisson.PlanarPoissonSample
