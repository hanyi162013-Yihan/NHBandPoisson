module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Ring

/-! Integrable functions with a linear L¹ translation bound are stable
under linear combinations and independent averaging. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set

namespace NHBandPoisson

theorem integrable_translate_real {f : ℝ → ℝ} (hf : Integrable f) (a : ℝ) :
    Integrable (fun x ↦ f (x-a)) := by
  simpa only [Function.comp_def,← sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure ℝ) (-a)).integrable_comp_of_integrable hf

theorem integral_translate_real (f : ℝ → ℝ) (a : ℝ) :
    (∫ x, f (x-a)) = ∫ x, f x := by
  simpa only [← sub_eq_add_neg] using integral_add_right_eq_self (μ := (volume : Measure ℝ)) f (-a)

structure IntegrableTranslationBound (f : ℝ → ℝ) (L : ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f
  bound : ∀ a b : ℝ, (∫ x, |f (x-a)-f (x-b)|) ≤ L*|a-b|

namespace IntegrableTranslationBound

theorem mono {f : ℝ → ℝ} {L K : ℝ} (hf : IntegrableTranslationBound f L) (h : L ≤ K) :
    IntegrableTranslationBound f K :=
  ⟨hf.measurable,hf.integrable,fun a b ↦ (hf.bound a b).trans
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩

theorem const_mul {f : ℝ → ℝ} {L : ℝ} (hf : IntegrableTranslationBound f L) (c : ℝ) :
    IntegrableTranslationBound (fun x ↦ c*f x) (|c| *L) := by
  refine ⟨hf.measurable.const_mul c,hf.integrable.const_mul c,fun a b ↦ ?_⟩
  simp_rw [← mul_sub,abs_mul,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hf.bound a b) (abs_nonneg _)).trans_eq (by ring)

theorem add {f g : ℝ → ℝ} {L K : ℝ} (hf : IntegrableTranslationBound f L)
    (hg : IntegrableTranslationBound g K) :
    IntegrableTranslationBound (fun x ↦ f x+g x) (L+K) := by
  refine ⟨hf.measurable.add hg.measurable,hf.integrable.add hg.integrable,fun a b ↦ ?_⟩
  have hI := (integrable_translate_real hf.integrable a).sub (integrable_translate_real hf.integrable b)
  have hJ := (integrable_translate_real hg.integrable a).sub (integrable_translate_real hg.integrable b)
  have he (x : ℝ) : f (x-a)+g (x-a)-(f (x-b)+g (x-b)) =
      (f (x-a)-f (x-b))+(g (x-a)-g (x-b)) := by ring
  simp_rw [he]
  calc
    _ ≤ ∫ x, |f (x-a)-f (x-b)|+|g (x-a)-g (x-b)| :=
      integral_mono (hI.add hJ).abs (hI.abs.add hJ.abs) fun _ ↦ abs_add_le _ _
    _ = (∫ x, |f (x-a)-f (x-b)|)+(∫ x, |g (x-a)-g (x-b)|) := integral_add hI.abs hJ.abs
    _ ≤ L*|a-b|+K*|a-b| := add_le_add (hf.bound a b) (hg.bound a b)
    _ = _ := by ring

theorem sub {f g : ℝ → ℝ} {L K : ℝ} (hf : IntegrableTranslationBound f L)
    (hg : IntegrableTranslationBound g K) :
    IntegrableTranslationBound (fun x ↦ f x-g x) (L+K) := by
  simpa only [neg_one_mul,abs_neg,abs_one,one_mul,← sub_eq_add_neg] using hf.add (hg.const_mul (-1))

end IntegrableTranslationBound

theorem integrable_translated_product
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Measurable f) (hI : Integrable f)
    {Y : Ω → ℝ} (hY : Measurable Y) :
    Integrable (fun p : Ω × ℝ ↦ f (p.2-Y p.1)) (μ.prod volume) := by
  have hMeas := hf.comp (measurable_snd.sub (hY.comp measurable_fst))
  refine (integrable_prod_iff hMeas.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun ω ↦ integrable_translate_real hI (Y ω)
  · have he (ω : Ω) : (∫ x, ‖f (x-Y ω)‖) = ∫ x, ‖f x‖ :=
      integral_translate_real (fun x ↦ ‖f x‖) (Y ω)
    change Integrable (fun ω ↦ ∫ x, ‖f (x-Y ω)‖) μ
    simp_rw [he]
    exact integrable_const _

set_option maxHeartbeats 2000000 in
theorem IntegrableTranslationBound.integral_abs_shift_sub_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y Z : Ω → ℝ} (hY : Measurable Y) (hZ : Measurable Z)
    (hYZ : Integrable (fun ω ↦ |Y ω-Z ω|) μ)
    {f : ℝ → ℝ} {L : ℝ} (hf : IntegrableTranslationBound f L) :
    (∫ x, |(∫ ω, f (x-Y ω) ∂μ)-(∫ ω, f (x-Z ω) ∂μ)|) ≤
      L*(∫ ω, |Y ω-Z ω| ∂μ) := by
  let A (p : Ω × ℝ) := f (p.2-Y p.1)
  let B (p : Ω × ℝ) := f (p.2-Z p.1)
  have hA : Integrable A (μ.prod volume) := integrable_translated_product μ hf.measurable hf.integrable hY
  have hB : Integrable B (μ.prod volume) := integrable_translated_product μ hf.measurable hf.integrable hZ
  have hA₁ : ∀ᵐ x ∂volume, Integrable (fun ω ↦ A (ω,x)) μ :=
    ((integrable_prod_iff' hA.aestronglyMeasurable).mp hA).1
  have hB₁ : ∀ᵐ x ∂volume, Integrable (fun ω ↦ B (ω,x)) μ :=
    ((integrable_prod_iff' hB.aestronglyMeasurable).mp hB).1
  have hD : Integrable (fun p ↦ |A p-B p|) (μ.prod volume) := (hA.sub hB).abs
  let H (x : ℝ) := |(∫ ω, A (ω,x) ∂μ)-(∫ ω, B (ω,x) ∂μ)|
  have hH : Integrable H := (hA.integral_prod_right.sub hB.integral_prod_right).abs
  change (∫ x, H x) ≤ _
  calc
    _ ≤ ∫ x, ∫ ω, |A (ω,x)-B (ω,x)| ∂μ := by
      apply integral_mono_ae hH hD.integral_prod_right
      filter_upwards [hA₁,hB₁] with x hx₁ hx₂
      unfold H
      rw [← integral_sub hx₁ hx₂]
      exact abs_integral_le_integral_abs
    _ = ∫ ω, (∫ x, |A (ω,x)-B (ω,x)|) ∂μ :=
      (integral_integral_swap (f := fun ω x ↦ |A (ω,x)-B (ω,x)|) hD).symm
    _ ≤ ∫ ω, L*|Y ω-Z ω| ∂μ :=
      integral_mono hD.integral_prod_left (hYZ.const_mul L) fun ω ↦ hf.bound (Y ω) (Z ω)
    _ = _ := integral_const_mul _ _

theorem IntegrableTranslationBound.integral_shift_finite
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y)
    {f : ℝ → ℝ} {L : ℝ} (hf : IntegrableTranslationBound f L) :
    IntegrableTranslationBound (fun x ↦ ∫ ω, f (x-Y ω) ∂μ) (L*μ.real univ) := by
  have hMeas := hf.measurable.comp (measurable_snd.sub (hY.comp measurable_fst))
  have hI := (integrable_translated_product μ hf.measurable hf.integrable hY).integral_prod_right
  refine ⟨hMeas.stronglyMeasurable.integral_prod_left'.measurable,hI,fun a b ↦ ?_⟩
  have he (ω : Ω) : a+Y ω-(b+Y ω) = a-b := by ring
  have hY' : Integrable (fun ω ↦ |a+Y ω-(b+Y ω)|) μ := by
    simp_rw [he]
    exact integrable_const _
  have h := hf.integral_abs_shift_sub_le μ (hY.const_add a) (hY.const_add b) hY'
  change (∫ x, |(∫ ω, f (x-(a+Y ω)) ∂μ)-(∫ ω, f (x-(b+Y ω)) ∂μ)|) ≤
    L*(∫ ω, |a+Y ω-(b+Y ω)| ∂μ) at h
  simp only [sub_add_eq_sub_sub,he,integral_const,smul_eq_mul] at h
  exact h.trans_eq (by ring)

theorem IntegrableTranslationBound.integral_shift
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y)
    {f : ℝ → ℝ} {L : ℝ} (hf : IntegrableTranslationBound f L) :
    IntegrableTranslationBound (fun x ↦ ∫ ω, f (x-Y ω) ∂μ) L := by
  simpa only [probReal_univ,mul_one] using hf.integral_shift_finite μ hY

end NHBandPoisson
