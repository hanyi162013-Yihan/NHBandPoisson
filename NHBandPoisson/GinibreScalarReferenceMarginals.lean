module

public import NHBandPoisson.GinibreRetainedMeasureTransfer

/-! Marginal moment and exceptional-event bounds on the weighted scalar reference law. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

private theorem lintegral_fst_prod_ginibre_eq (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : X×Y, f x.1 ∂μ.prod ν)=(∫⁻ x, f x ∂μ)*ν Set.univ := by
  have h (x : X×Y) : f x.1=f x.1*(fun _ : Y ↦ (1:ℝ≥0∞)) x.2 := (mul_one _).symm
  rw [show (∫⁻ x : X×Y, f x.1 ∂μ.prod ν)=∫⁻ x : X×Y, f x.1*(fun _ : Y ↦ (1:ℝ≥0∞)) x.2 ∂μ.prod ν from
    lintegral_congr h, lintegral_prod_mul hf.aemeasurable measurable_const.aemeasurable,lintegral_const,one_mul]

private theorem lintegral_snd_prod_ginibre_eq (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : X×Y, f x.2 ∂μ.prod ν)=μ Set.univ*∫⁻ x, f x ∂ν := by
  have h (x : X×Y) : f x.2=(fun _ : X ↦ (1:ℝ≥0∞)) x.1*f x.2 := (one_mul _).symm
  rw [show (∫⁻ x : X×Y, f x.2 ∂μ.prod ν)=∫⁻ x : X×Y, (fun _ : X ↦ (1:ℝ≥0∞)) x.1*f x.2 ∂μ.prod ν from
    lintegral_congr h, lintegral_prod_mul measurable_const.aemeasurable hf.aemeasurable,lintegral_const,one_mul]

theorem ginibreScalarAngularAbsoluteMass_le (ω : Measure Z)
    (hω : ω Set.univ≤1) (w : Z → ℝ≥0∞) (hw : Measurable w) :
    (ω.withDensity w) Set.univ≤(∫⁻ z, (w z)^2 ∂ω)^(1/2:ℝ) := by
  refine (ginibre_withDensity_apply_le ω w hw MeasurableSet.univ).trans ?_
  exact mul_le_of_le_one_right' ((ENNReal.rpow_le_rpow hω (by norm_num)).trans_eq (ENNReal.one_rpow _))

set_option maxHeartbeats 2400000 in
theorem lintegral_fst_ginibreScalarReference_le (μ : Measure X) (ν : Measure Y) (ω : Measure Z)
    [SFinite ν] [SFinite ω] (hν : ν Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w) {B : ℝ≥0∞} (hB : B≠⊤) (hw₂ : (∫⁻ z, (w z)^2 ∂ω)≤B)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : X×Y×Z, f x.1 ∂μ.prod (ν.prod (ω.withDensity w)))≤B^(1/2:ℝ)*∫⁻ x, f x ∂μ := by
  have hMass := (ginibreScalarAngularAbsoluteMass_le ω hω w hw).trans (ENNReal.rpow_le_rpow hw₂ (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB))⟩
  rw [lintegral_fst_prod_ginibre_eq μ (ν.prod (ω.withDensity w)) f hf,← Set.univ_prod_univ,
    Measure.prod_prod,mul_comm]
  exact mul_le_mul' ((mul_le_mul' hν hMass).trans_eq (one_mul _)) le_rfl

set_option maxHeartbeats 2400000 in
theorem lintegral_mid_ginibreScalarReference_le (μ : Measure X) (ν : Measure Y) (ω : Measure Z)
    [SFinite ν] [SFinite ω] (hμ : μ Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w) {B : ℝ≥0∞} (hB : B≠⊤) (hw₂ : (∫⁻ z, (w z)^2 ∂ω)≤B)
    (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : X×Y×Z, f x.2.1 ∂μ.prod (ν.prod (ω.withDensity w)))≤B^(1/2:ℝ)*∫⁻ y, f y ∂ν := by
  have hMass := (ginibreScalarAngularAbsoluteMass_le ω hω w hw).trans (ENNReal.rpow_le_rpow hw₂ (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB))⟩
  have hF : Measurable (fun y : Y×Z ↦ f y.1) := hf.comp measurable_fst
  rw [lintegral_snd_prod_ginibre_eq _ _ _ hF,lintegral_fst_prod_ginibre_eq _ _ _ hf]
  refine (mul_le_mul' hμ (mul_le_mul' le_rfl hMass)).trans_eq ?_
  rw [one_mul,mul_comm]

set_option maxHeartbeats 2400000 in
theorem lintegral_last_ginibreScalarReference_le (μ : Measure X) (ν : Measure Y) (ω : Measure Z)
    [SFinite ν] [SFinite ω] (hμ : μ Set.univ≤1) (hν : ν Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w) {B : ℝ≥0∞} (hB : B≠⊤) (hw₂ : (∫⁻ z, (w z)^2 ∂ω)≤B)
    (f : Z → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : X×Y×Z, f x.2.2 ∂μ.prod (ν.prod (ω.withDensity w)))≤
      B^(1/2:ℝ)*(∫⁻ z, (f z)^2 ∂ω)^(1/2:ℝ) := by
  have hMass := (ginibreScalarAngularAbsoluteMass_le ω hω w hw).trans (ENNReal.rpow_le_rpow hw₂ (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB))⟩
  have hF : Measurable (fun y : Y×Z ↦ f y.2) := hf.comp measurable_snd
  rw [lintegral_snd_prod_ginibre_eq _ _ _ hF,lintegral_snd_prod_ginibre_eq _ _ _ hf]
  refine (mul_le_mul' hμ (mul_le_mul' hν (lintegral_ginibre_withDensity_le ω w f hw hf))).trans ?_
  rw [one_mul,one_mul]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hw₂ (by norm_num)) le_rfl

theorem ginibreScalarReference_angular_event_le (μ : Measure X) (ν : Measure Y) (ω : Measure Z)
    [SFinite ν] [SFinite ω] (hμ : μ Set.univ≤1) (hν : ν Set.univ≤1) (hω : ω Set.univ≤1)
    (w : Z → ℝ≥0∞) (hw : Measurable w) {B : ℝ≥0∞} (hB : B≠⊤) (hw₂ : (∫⁻ z, (w z)^2 ∂ω)≤B)
    {S : Set Z} (hS : MeasurableSet S) :
    (μ.prod (ν.prod (ω.withDensity w))) {x | x.2.2∈S}≤B^(1/2:ℝ)*(ω S)^(1/2:ℝ) := by
  have hMass := (ginibreScalarAngularAbsoluteMass_le ω hω w hw).trans (ENNReal.rpow_le_rpow hw₂ (by norm_num))
  let _ : IsFiniteMeasure (ω.withDensity w) := ⟨hMass.trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB))⟩
  have he : {x : X×Y×Z | x.2.2∈S}=Set.univ ×ˢ (Set.univ ×ˢ S) := by ext x; simp
  rw [he,Measure.prod_prod,Measure.prod_prod]
  refine (mul_le_mul' hμ (mul_le_mul' hν (ginibre_withDensity_apply_le ω w hw hS))).trans ?_
  rw [one_mul,one_mul]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hw₂ (by norm_num)) le_rfl

end NHBandPoisson
