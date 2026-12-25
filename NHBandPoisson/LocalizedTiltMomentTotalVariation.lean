module

public import NHBandPoisson.LocalizedTiltTotalVariation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A bound on the mean absolute log tilt for both laws gives a
total-variation comparison after a Markov truncation. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measureReal_compl_inter_abs_le_of_lintegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {A : Set X} (hA : MeasurableSet A) {d m : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hMom : (∫⁻ x in A, ENNReal.ofReal |f x| ∂μ) ≤ ENNReal.ofReal m) :
    μ.real (A ∩ {x | |f x| ≤ d})ᶜ ≤ μ.real Aᶜ+m/d := by
  let F (x : X) := ENNReal.ofReal |f x|
  let B := {x | ENNReal.ofReal d ≤ F x}
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf)
  have hSub : (A ∩ {x | |f x| ≤ d})ᶜ ⊆ Aᶜ ∪ (B ∩ A) := by
    intro x hx
    by_cases hxA : x ∈ A
    · right
      refine ⟨?_,hxA⟩
      apply ENNReal.ofReal_le_ofReal
      exact le_of_lt (lt_of_not_ge fun hc ↦ hx ⟨hxA,hc⟩)
    · exact Or.inl hxA
  have hMarkov := meas_ge_le_lintegral_div (μ:=μ.restrict A) hF.aemeasurable
    (show ENNReal.ofReal d ≠ 0 by positivity) ENNReal.ofReal_ne_top
  change (μ.restrict A) B ≤ (∫⁻ x in A,F x ∂μ)/ENNReal.ofReal d at hMarkov
  rw [Measure.restrict_apply' hA] at hMarkov
  have hB : μ (B ∩ A) ≤ ENNReal.ofReal (m/d) := by
    rw [ENNReal.ofReal_div_of_pos hd]
    exact hMarkov.trans (by gcongr)
  have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hm hd.le))
  exact ((measureReal_mono hSub).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl hReal)

theorem tvDist_tilted_le_of_lintegral_abs_restrict {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] {f : X → ℝ} (hf : Measurable f)
    (hI : Integrable (fun x ↦ Real.exp (f x)) Q)
    {A : Set X} (hA : MeasurableSet A) {d e m : ℝ} (hd : 0 < d) (hm : 0 ≤ m)
    (hTailQ : Q.real Aᶜ ≤ e) (hTailP : (Q.tilted f).real Aᶜ ≤ e)
    (hMomQ : (∫⁻ x in A, ENNReal.ofReal |f x| ∂Q) ≤ ENNReal.ofReal m)
    (hMomP : (∫⁻ x in A, ENNReal.ofReal |f x| ∂Q.tilted f) ≤ ENNReal.ofReal m)
    (hSmall : e+m/d < 1) :
    tvDist (Q.tilted f) Q ≤ 2*(Real.exp (2*d)/(1-(e+m/d))-1)+4*(e+m/d) := by
  let R := Q.tilted f
  let B := A ∩ {x | |f x| ≤ d}
  have hB : MeasurableSet B := hA.inter (measurableSet_le
    (continuous_abs.measurable.comp hf) measurable_const)
  let _ : NeZero Q := ⟨IsProbabilityMeasure.ne_zero Q⟩
  let _ : IsProbabilityMeasure R := isProbabilityMeasure_tilted hI
  have hQ := (measureReal_compl_inter_abs_le_of_lintegral Q hf hA hd hm hMomQ).trans
    (add_le_add hTailQ le_rfl)
  have hP := (measureReal_compl_inter_abs_le_of_lintegral R hf hA hd hm hMomP).trans
    (add_le_add hTailP le_rfl)
  change Q.real Bᶜ ≤ e+m/d at hQ
  change R.real Bᶜ ≤ e+m/d at hP
  have hDen : 1-(e+m/d) ≤ Q.real B := by
    have h := hQ
    rw [probReal_compl_eq_one_sub hB] at h
    linarith only [h]
  have hPos : 0 < Q.real B := (sub_pos.mpr hSmall).trans_le hDen
  refine (tvDist_tilted_le_of_abs_le_on Q hI hB hPos hd.le
    (fun _ hx ↦ hx.2)).trans ?_
  have hDiv := div_le_div_of_nonneg_left (Real.exp_nonneg (2*d)) (sub_pos.mpr hSmall) hDen
  linarith only [hDiv,hP,hQ]

end NHBandPoisson
