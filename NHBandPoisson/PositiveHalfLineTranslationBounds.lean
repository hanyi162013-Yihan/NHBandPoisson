module

public import NHBandPoisson.IntegrableTranslationBounds

/-! A bounded nonnegative integrable function that decreases after
a single jump at zero has a linear L¹ translation bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 2000000 in
theorem integrableTranslationBound_of_antitoneOn_Ici
    {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f) (hI : Integrable f)
    (hC : 0 ≤ C) (hB : ∀ t, f t ∈ Icc 0 C)
    (hZero : ∀ t < (0:ℝ), f t = 0) (hMono : AntitoneOn f (Ici (0:ℝ))) :
    IntegrableTranslationBound f (2*C) := by
  have hShift (d : ℝ) (hd : 0 ≤ d) : (∫ x, |f x-f (x-d)|) ≤ (2*C)*d := by
    let g (x : ℝ) := f x-f (x-d)
    let U := Iio d
    let V := Ico (0:ℝ) d
    have hg : Integrable g := hI.sub (integrable_translate_real hI d)
    have hG : (∫ x, g x) = 0 := by
      unfold g
      rw [integral_sub hI (integrable_translate_real hI d),integral_translate_real,sub_self]
    have hEq (x : ℝ) : |g x| = 2*U.indicator g x-g x := by
      rcases lt_or_ge x d with hx | hx
      · have hx' : x ∈ U := hx
        have hz : f (x-d) = 0 := hZero _ (sub_neg.mpr hx)
        have h : 0 ≤ g x := by unfold g; rw [hz,sub_zero]; exact (hB x).1
        rw [abs_of_nonneg h,indicator_of_mem hx']
        ring
      · have hx' : x ∉ U := not_lt.mpr hx
        have h : g x ≤ 0 := sub_nonpos.mpr (hMono (sub_nonneg.mpr hx) (hd.trans hx) (sub_le_self _ hd))
        rw [abs_of_nonpos h,indicator_of_notMem hx',mul_zero,zero_sub]
    have hV (x : ℝ) : U.indicator g x = V.indicator f x := by
      rcases lt_or_ge x d with hx | hx
      · have hU : x ∈ U := hx
        rw [indicator_of_mem hU]
        have he : g x = f x := by unfold g; rw [hZero _ (sub_neg.mpr hx),sub_zero]
        rw [he]
        rcases le_or_gt 0 x with h | h
        · exact (indicator_of_mem (show x ∈ V from ⟨h,hx⟩) _).symm
        · rw [indicator_of_notMem (show x ∉ V from fun hz ↦ (not_le.mpr h) hz.1),hZero x h]
      · have hU : x ∉ U := not_lt.mpr hx
        have hV : x ∉ V := fun h ↦ hU h.2
        rw [indicator_of_notMem hU,indicator_of_notMem hV]
    change (∫ x, |g x|) ≤ _
    simp_rw [hEq]
    rw [integral_sub ((hg.indicator measurableSet_Iio).const_mul 2) hg,integral_const_mul,hG,sub_zero]
    change 2*(∫ x, U.indicator g x) ≤ (2*C)*d
    simp_rw [hV]
    have hI₁ : Integrable (V.indicator f) := hI.indicator measurableSet_Ico
    have hFin : (volume : Measure ℝ) V < ⊤ := by
      unfold V
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    have hI₂ : Integrable (V.indicator (fun _ ↦ C)) :=
      (integrableOn_const hFin.ne).integrable_indicator measurableSet_Ico
    have h := integral_mono hI₁ hI₂ (fun x ↦ indicator_le_indicator (hB x).2)
    rw [integral_indicator_const C measurableSet_Ico,smul_eq_mul,measureReal_def,Real.volume_Ico,
      sub_zero,ENNReal.toReal_ofReal hd] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)
  have hLe (a b : ℝ) (hab : a ≤ b) : (∫ x, |f (x-a)-f (x-b)|) ≤ (2*C)*|a-b| := by
    let d := b-a
    have hd : 0 ≤ d := sub_nonneg.mpr hab
    have he (x : ℝ) : x-b = (x-a)-d := by unfold d; ring
    have hEq : (fun x ↦ |f (x-a)-f (x-b)|) = (fun x ↦ |f (x-a)-f ((x-a)-d)|) := by
      funext x
      rw [← he]
    rw [hEq,integral_translate_real (fun x ↦ |f x-f (x-d)|) a,abs_of_nonpos (sub_nonpos.mpr hab)]
    exact (hShift d hd).trans_eq (by unfold d; ring)
  refine ⟨hf,hI,fun a b ↦ ?_⟩
  rcases le_total a b with h | h
  · exact hLe a b h
  · simp_rw [abs_sub_comm (f (_-a)) (f (_-b)),abs_sub_comm a b]
    exact hLe b a h

end NHBandPoisson
