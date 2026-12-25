module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A Laplace test of a nonnegative random variable is controlled by
the uniform distance between its tail and another nonnegative tail. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem abs_integral_exp_neg_mul_sub_le_of_uniform_tail
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ∀ᵐ x ∂P, 0 ≤ x) (hQ : ∀ᵐ x ∂Q, 0 ≤ x)
    {a d : ℝ} (ha : 0 < a)
    (hTail : ∀ t, |P.real (Ioi t)-Q.real (Ioi t)| ≤ d) :
    |(∫ x, Real.exp (-a*x) ∂P)-(∫ x, Real.exp (-a*x) ∂Q)| ≤ d := by
  let F (x : ℝ) := 1 - Real.exp (-a*x)
  let T (μ : Measure ℝ) (t : ℝ) := μ.real {x | t < F x}
  have hF : Measurable F :=
    measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_id.const_mul (-a)))
  have hF₀ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ F x :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx))
  have hF₁ (x : ℝ) : F x < 1 := sub_lt_self _ (Real.exp_pos _)
  have hLayer (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x) :
      1 - (∫ x, Real.exp (-a*x) ∂μ) = ∫ t in Ioo (0:ℝ) 1, T μ t := by
    have hI : Integrable (fun x ↦ Real.exp (-a*x)) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_id.const_mul (-a))).aestronglyMeasurable
        1 ?_
      filter_upwards [hμ] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hx)
    have hJ : Integrable F μ := (integrable_const 1).sub hI
    have hL := hJ.integral_eq_integral_meas_lt (hμ.mono hF₀)
    change (∫ x, (1:ℝ) - Real.exp (-a*x) ∂μ) = _ at hL
    rw [integral_sub (integrable_const 1) hI, integral_const, probReal_univ, one_smul] at hL
    rw [hL, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
    congr 1
    funext t
    by_cases ht : t ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem ht, indicator_of_mem (show t ∈ Ioi (0:ℝ) from ht.1)]
    · rw [indicator_of_notMem ht]
      by_cases htp : t ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem htp]
        have ht₁ : 1 ≤ t := le_of_not_gt (fun h ↦ ht ⟨htp,h⟩)
        have he : {x | t < F x} = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun x hx ↦ (hF₁ x).not_ge
            ((show t < F x from hx).le.trans' ht₁)
        simp [T, he]
      · rw [indicator_of_notMem htp]
  have hT (μ : Measure ℝ) [IsProbabilityMeasure μ] : IntegrableOn (T μ) (Ioo (0:ℝ) 1) := by
    have hm : Measurable (T μ) := (show Antitone (T μ) from fun s t hst ↦
      measureReal_mono fun x hx ↦ hst.trans_lt hx).measurable
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ T μ t from ENNReal.toReal_nonneg)]
    exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hEvent (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      {x | t < F x} = Ioi (-Real.log (1-t)/a) := by
    ext x
    change t < 1-Real.exp (-a*x) ↔ -Real.log (1-t)/a < x
    have hpos : 0 < 1-t := sub_pos.mpr ht.2
    rw [div_lt_iff₀ ha]
    constructor
    · intro h
      have h' := (Real.log_lt_log_iff (Real.exp_pos (-a*x)) hpos).mpr
        (show Real.exp (-a*x) < 1-t by linarith)
      rw [Real.log_exp] at h'
      linarith
    · intro h
      have h' := (Real.log_lt_log_iff (Real.exp_pos (-a*x)) hpos).mp
        (show Real.log (Real.exp (-a*x)) < Real.log (1-t) by rw [Real.log_exp]; linarith)
      linarith
  have he : (∫ x, Real.exp (-a*x) ∂P)-(∫ x, Real.exp (-a*x) ∂Q) =
      ∫ t in Ioo (0:ℝ) 1, T Q t - T P t := by
    rw [integral_sub (hT Q) (hT P), ← hLayer Q hQ, ← hLayer P hP]
    ring
  rw [he]
  calc
    _ ≤ ∫ t in Ioo (0:ℝ) 1, |T Q t-T P t| := abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioo (0:ℝ) 1, d := by
      refine integral_mono_ae ((hT Q).sub (hT P)).abs (integrable_const d) ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      rw [abs_sub_comm]
      simpa only [T, hEvent t ht] using hTail (-Real.log (1-t)/a)
    _ = d := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]
      norm_num

theorem abs_integral_exp_neg_mul_clipped_sub_le_of_uniform_tail
    (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {a d : ℝ} (ha : 0 < a)
    (hTail : ∀ t, |P.real (Ioi t)-Q.real (Ioi t)| ≤ d) :
    |(∫ x, Real.exp (-a*max x 0) ∂P)-(∫ x, Real.exp (-a*max x 0) ∂Q)| ≤ d := by
  let F (x : ℝ) := max x 0
  have hF : Measurable F := measurable_id.max measurable_const
  have hPt : IsProbabilityMeasure (P.map F) :=
    ⟨by rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hQt : IsProbabilityMeasure (Q.map F) :=
    ⟨by rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hP : ∀ᵐ x ∂P.map F, 0 ≤ x :=
    (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun x ↦ le_max_right x 0)
  have hQ : ∀ᵐ x ∂Q.map F, 0 ≤ x :=
    (ae_map_iff hF.aemeasurable measurableSet_Ici).mpr (ae_of_all _ fun x ↦ le_max_right x 0)
  have hBound (t : ℝ) : |(P.map F).real (Ioi t)-(Q.map F).real (Ioi t)| ≤ d := by
    simp only [measureReal_def,Measure.map_apply hF measurableSet_Ioi]
    rcases le_or_gt 0 t with ht | ht
    · have he : F ⁻¹' Ioi t = Ioi t := by
        ext x
        change t < max x 0 ↔ t < x
        simp only [lt_max_iff, not_lt.mpr ht, or_false]
      rw [he]
      exact hTail t
    · have he : F ⁻¹' Ioi t = univ := by
        ext x
        exact iff_true_intro (ht.trans_le (le_max_right x 0))
      rw [he,measure_univ,measure_univ,sub_self,abs_zero]
      exact (abs_nonneg _).trans (hTail t)
  have h := abs_integral_exp_neg_mul_sub_le_of_uniform_tail (P.map F) (Q.map F) hP hQ ha hBound
  have hE : Measurable (fun x : ℝ ↦ Real.exp (-a*x)) :=
    Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  rw [integral_map hF.aemeasurable hE.aestronglyMeasurable,
    integral_map hF.aemeasurable hE.aestronglyMeasurable] at h
  exact h

end NHBandPoisson
