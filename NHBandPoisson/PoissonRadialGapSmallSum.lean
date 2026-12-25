module

public import NHBandPoisson.PoissonRadialGapLaw
public import NHBandPoisson.NormalizedExponentialDifferenceTail

/-! The probability that a radial arrival lies close to the first
arrival gains one small factor for every intervening gap. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem unitExp_Ici_le_exp (t : ℝ) :
    expMeasure 1 (Ici t) ≤ ENNReal.ofReal (Real.exp (-t)) := by
  by_cases ht : 0 ≤ t
  · have hNull : expMeasure 1 {t} = 0 :=
      (withDensity_absolutelyContinuous _ _) (measure_singleton t)
    rw [← measure_congr (Ioi_ae_eq_Ici' hNull),
      ← ofReal_measureReal (measure_ne_top _ _),real_unitExp_Ioi ht]
  · have hExp : 1 ≤ Real.exp (-t) := (Real.one_le_exp_iff).mpr (by linarith)
    calc
      _ ≤ (expMeasure 1) univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ _ := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hExp

theorem measure_unitExpProd_sum_le_scaled_first {I : Type*} [Fintype I] {c : ℝ} (hc : 0 < c) :
    ((expMeasure 1).prod (Measure.pi (fun _ : I ↦ expMeasure 1)))
      {p : ℝ × (I → ℝ) | (∑ i, p.2 i) ≤ c*(p.1+2)} ≤
        ENNReal.ofReal (Real.exp 2*c^Fintype.card I) := by
  let ν := Measure.pi (fun _ : I ↦ expMeasure 1)
  let E := {p : ℝ × (I → ℝ) | (∑ i, p.2 i) ≤ c*(p.1+2)}
  have hE : MeasurableSet E := measurableSet_le
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
    (measurable_const.mul (measurable_fst.add_const (2:ℝ)))
  have hFiber (x : I → ℝ) : (fun t : ℝ ↦ (t,x)) ⁻¹' E = Ici ((∑ i, x i)/c-2) := by
    ext t
    change (∑ i, x i) ≤ c*(t+2) ↔ (∑ i, x i)/c-2 ≤ t
    rw [sub_le_iff_le_add,div_le_iff₀ hc,mul_comm]
  have hB : (∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp 2 * Real.exp (-(c⁻¹*(∑ i, x i)))) ∂ν) =
      ENNReal.ofReal (Real.exp 2*((1+c⁻¹)⁻¹)^Fintype.card I) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrable_unitExp_exp_neg_mul_sum (I := I) (inv_nonneg.mpr hc.le)).const_mul _)
      (ae_of_all _ fun _ ↦ by positivity),integral_const_mul,
      integral_unitExp_exp_neg_mul_sum (inv_nonneg.mpr hc.le)]
  change (expMeasure 1).prod ν E ≤ _
  rw [Measure.prod_apply_symm hE]
  simp_rw [hFiber]
  calc
    _ ≤ ∫⁻ x : I → ℝ, ENNReal.ofReal (Real.exp 2 * Real.exp (-(c⁻¹*(∑ i, x i)))) ∂ν := by
      apply lintegral_mono
      intro x
      refine (unitExp_Ici_le_exp _).trans_eq ?_
      congr 1
      rw [← Real.exp_add]
      congr 1
      rw [div_eq_mul_inv,mul_comm (c⁻¹)]
      ring
    _ ≤ _ := by
      rw [hB]
      gcongr
      exact (inv_anti₀ (inv_pos.mpr hc) (le_add_of_nonneg_left zero_le_one)).trans_eq (inv_inv c)

namespace PlanarPoissonSample

theorem law_radialAreaArrival_sub_first_le_scaled {c : ℝ} (hc : 0 < c) (m : ℕ) :
    law {p | radialAreaArrival p m - radialAreaArrival p 0 ≤ c*(radialAreaArrival p 0+2)} ≤
      ENNReal.ofReal (Real.exp 2*c^m) := by
  let F (p : State) (i : Fin (m+1)) := radialAreaGap p i.val
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) ↦ ℝ) 0
  let E := {p : ℝ × (Fin m → ℝ) | (∑ i, p.2 i) ≤ c*(p.1+2)}
  have hF : Measurable F := Measurable.of_eval fun j ↦ measurable_radialAreaGap j.val
  have hE : MeasurableSet E := measurableSet_le
    (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)
    (measurable_const.mul (measurable_fst.add_const (2:ℝ)))
  have hMap : (law.map F).map e = (expMeasure 1).prod (Measure.pi (fun _ : Fin m ↦ expMeasure 1)) := by
    rw [show law.map F = Measure.pi (fun _ : Fin (m+1) ↦ expMeasure 1) from map_law_radialAreaGap_prefix _]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) ↦ expMeasure 1) 0).map_eq
  have hFirst (p : State) : F p 0 = radialAreaArrival p 0 := by
    simp [F,radialAreaGap,radialAreaDifferences]
  have hSum (p : State) : ∑ i : Fin m, F p i.succ =
      radialAreaArrival p m - radialAreaArrival p 0 := by
    have h := cumulativeRadialGaps_radialAreaGap p m
    rw [cumulativeRadialGaps,← Fin.sum_univ_eq_sum_range,Fin.sum_univ_succ] at h
    change F p 0 + (∑ i : Fin m, F p i.succ) = _ at h
    linarith [hFirst p]
  have hPre : (e ∘ F) ⁻¹' E =
      {p | radialAreaArrival p m - radialAreaArrival p 0 ≤ c*(radialAreaArrival p 0+2)} := by
    ext p
    change (∑ i : Fin m, F p ((0 : Fin (m+1)).succAbove i)) ≤ c*(F p 0+2) ↔ _
    simp only [Fin.succAbove_zero,hFirst,hSum,mem_ofPred_eq]
  rw [← hPre,← Measure.map_apply (e.measurable.comp hF) hE,
    ← Measure.map_map e.measurable hF,hMap]
  simpa only [Fintype.card_fin] using measure_unitExpProd_sum_le_scaled_first (I := Fin m) hc

end PlanarPoissonSample

end NHBandPoisson
