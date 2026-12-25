module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Integrating the CDF of a nonnegative pair along a line of constant
sum gives the expected positive part of the gap to that sum. -/

@[expose] public noncomputable section

open Function MeasureTheory Set

namespace NHBandPoisson

theorem intervalIntegral_real_cdf_nonnegative_pair
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ p ∂μ, 0 ≤ p.1 ∧ 0 ≤ p.2) {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in 0..x, μ.real (Iic u ×ˢ Iic (x-u))) =
      ∫ p, max (x-(p.1+p.2)) 0 ∂μ := by
  let ν := volume.restrict (Icc (0:ℝ) x)
  have : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let K (u : ℝ) := (Iic u ×ˢ Iic (x-u)).indicator (fun _ : ℝ × ℝ ↦ (1:ℝ))
  let E : Set (ℝ × (ℝ × ℝ)) := {p | p.2.1 ≤ p.1 ∧ p.2.2 ≤ x-p.1}
  have hE : MeasurableSet E :=
    (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_le (measurable_snd.comp measurable_snd) (measurable_const.sub measurable_fst))
  have hKe : uncurry K = E.indicator (fun _ ↦ (1:ℝ)) := by
    funext p
    change (Iic p.1 ×ˢ Iic (x-p.1)).indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) p.2 =
      E.indicator (fun _ ↦ (1:ℝ)) p
    by_cases hp : p ∈ E
    · rw [indicator_of_mem hp,indicator_of_mem (show p.2 ∈ Iic p.1 ×ˢ Iic (x-p.1) from hp)]
    · rw [indicator_of_notMem hp,indicator_of_notMem (show p.2 ∉ Iic p.1 ×ˢ Iic (x-p.1) from hp)]
  have hKI : Integrable (uncurry K) (ν.prod μ) := by
    rw [hKe]
    exact (integrable_const _).indicator hE
  have hLeft (u : ℝ) : (∫ p, K u p ∂μ) = μ.real (Iic u ×ˢ Iic (x-u)) :=
    integral_indicator_one (measurableSet_Iic.prod measurableSet_Iic)
  have hRight : ∀ᵐ p ∂μ, (∫ u, K u p ∂ν) = max (x-(p.1+p.2)) 0 := by
    filter_upwards [hμ] with p hp
    let A := Icc p.1 (x-p.2)
    have hA : A ⊆ Icc 0 x := by
      intro u hu
      exact ⟨hp.1.trans hu.1,hu.2.trans (sub_le_self _ hp.2)⟩
    have he : (fun u ↦ K u p) = A.indicator (fun _ : ℝ ↦ (1:ℝ)) := by
      funext u
      have hu : p ∈ Iic u ×ˢ Iic (x-u) ↔ u ∈ A := by
        change (p.1 ≤ u ∧ p.2 ≤ x-u) ↔ (p.1 ≤ u ∧ u ≤ x-p.2)
        exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
      change (Iic u ×ˢ Iic (x-u)).indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) p = _
      by_cases hm : u ∈ A
      · rw [indicator_of_mem hm,indicator_of_mem (hu.mpr hm)]
      · rw [indicator_of_notMem hm,indicator_of_notMem (mt hu.mp hm)]
    rw [he]
    change (∫ u, A.indicator (1:ℝ → ℝ) u ∂ν) = _
    rw [integral_indicator_one (show MeasurableSet A from measurableSet_Icc),measureReal_def]
    unfold ν
    rw [Measure.restrict_apply measurableSet_Icc,inter_eq_self_of_subset_left hA]
    unfold A
    rw [Real.volume_Icc,ENNReal.toReal_ofReal',show x-p.2-p.1 = x-(p.1+p.2) by ring]
  rw [intervalIntegral.integral_of_le hx,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  calc
    _ = ∫ u, (∫ p, K u p ∂μ) ∂ν := integral_congr_ae (ae_of_all _ fun u ↦ (hLeft u).symm)
    _ = ∫ p, (∫ u, K u p ∂ν) ∂μ := integral_integral_swap hKI
    _ = _ := integral_congr_ae hRight

end NHBandPoisson
