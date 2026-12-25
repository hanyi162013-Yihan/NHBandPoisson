module

public import NHBandPoisson.GinibreGramRetainedRadialIntegral
public import NHBandPoisson.GinibreMicroscopicExponentialError

/-! The translated radial moment is jointly measurable. Its finite
replacement error and the original moment imply its integrability
on the retained angular set. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

variable {k l n : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "I" => J×F
local notation "P" => Fin (k*l)
local notation "M" => Matrix F F ℂ
local notation "U" => (J→ComplexUnitary F)
local notation "Ω" => ((J→M)×U)

theorem measurable_ginibreRingRadialShift (z : F→ℂ) (i : J) :
    Measurable (fun Y : U ↦ ginibreRingRadialShift z Y i) := by
  have hL : Continuous (fun Y : U ↦ ginibreRingAngularLower Y i) :=
    continuous_ginibreRingAngularLower i
  have hY : Continuous (fun Y : U ↦ (Y i).val) :=
    continuous_subtype_val.comp (continuous_apply i)
  unfold ginibreRingRadialShift
  exact ginibreMeasurable_matrix_mul
    (ginibreMeasurable_matrix_mul
      (ginibreMeasurable_matrix_mul measurable_const (ginibreMeasurable_matrix_inv_of_continuous hL))
      measurable_const) hY.matrix_conjTranspose.measurable

theorem measurable_ginibreRingRadialReplacementPrefactor (w : ℝ) (n : ℕ) (z : F→ℂ) :
    Measurable (ginibreRingRadialReplacementPrefactor (l:=l) w n z) := by
  unfold ginibreRingRadialReplacementPrefactor
  apply Measurable.mul
  · apply Finset.measurable_fun_prod
    intro i _
    have hΓ : Continuous (fun Y : U ↦ ginibreRingRadialAngularFactor Y i) :=
      (continuous_ginibreRingAngularLower i).matrix_mul (continuous_subtype_val.comp (continuous_apply i))
    exact hΓ.matrix_det.measurable.pow_const n
  · apply Finset.measurable_fun_prod
    intro i _
    exact measurable_const.mul (Complex.continuous_exp.measurable.comp
      ((continuous_id.matrix_trace.measurable.comp (measurable_ginibreRingRadialShift z i)).const_mul (w:ℂ)))

set_option maxHeartbeats 5200000 in
theorem measurable_ginibreRingTranslatedRadialIntegral_measure {S : Type*} [MeasurableSpace S]
    (w : ℝ) (μ : Measure (J→M)) [SFinite μ] (z : F→ℂ) {A : S→M} {Q : S→Matrix I F ℂ} {V : S→Matrix I P ℂ} {Y : S→U}
    (hA : Measurable A) (hQ : Measurable Q) (hV : Measurable V) (hY : Measurable Y) :
    Measurable (fun s ↦ ginibreRingRadialReplacementPrefactor w n z (Y s)*
      ∫ X : J→M,ginibreRingSpecialRadialFactor z (A s) (Q s) (V s)
        (fun i ↦ X i-ginibreRingRadialShift z (Y s) i) (Y s) ∂μ) := by
  let W := S×(J→M)
  let B (s : W) (i : J) := s.2 i-ginibreRingRadialShift z (Y s.1) i
  have hB : Measurable B := by
    apply measurable_pi_iff.mpr
    intro i
    apply Measurable.of_eval_matrix
    intro a b
    exact (((measurable_pi_apply i).comp measurable_snd).eval_matrix (i:=a) (j:=b)).sub
      (((measurable_ginibreRingRadialShift z i).comp (hY.comp measurable_fst)).eval_matrix (i:=a) (j:=b))
  have hD := measurable_ginibreRingRedistributedIntegrand_of_measurable z
    (hA.comp (measurable_fst : Measurable (Prod.fst : W→S))) (hQ.comp measurable_fst) (hV.comp measurable_fst)
    hB (hY.comp measurable_fst) 0
  have hD' : Measurable (fun s : W ↦ ginibreRingSpecialRadialFactor z (A s.1) (Q s.1) (V s.1) (B s) (Y s.1)) := by
    simpa only [ginibreRingRedistributedIntegrand,ginibreFormalFactoredDeterminant,pow_zero,
      Finset.prod_const_one,mul_one,ginibreRingSpecialRadialFactor,Function.comp_apply] using hD
  have hInner := (hD'.stronglyMeasurable.integral_prod_right' (ν:=μ)).measurable
  exact ((measurable_ginibreRingRadialReplacementPrefactor w n z).comp hY).mul hInner

set_option maxHeartbeats 5200000 in
theorem measurable_ginibreRingTranslatedRadialIntegral {S : Type*} [MeasurableSpace S]
    (z : F→ℂ) {A : S→M} {Q : S→Matrix I F ℂ} {V : S→Matrix I P ℂ} {Y : S→U}
    (hA : Measurable A) (hQ : Measurable Q) (hV : Measurable V) (hY : Measurable Y) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+n) k)
    Measurable (fun s ↦ ginibreRingRadialReplacementPrefactor w n z (Y s)*
      ∫ X : J→M,ginibreRingSpecialRadialFactor z (A s) (Q s) (V s)
        (fun i ↦ X i-ginibreRingRadialShift z (Y s) i) (Y s) ∂μ) := by
  intro w μ
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw w (k+n) k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul w⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  exact measurable_ginibreRingTranslatedRadialIntegral_measure (n:=n) w μ z hA hQ hV hY

set_option maxHeartbeats 4800000 in
theorem integrableOn_ginibreRingTranslatedRadialIntegral
    (z : F→ℂ) (A : M) (Q : Matrix I F ℂ) (V : Matrix I P ℂ) (T : Set U) :
    let w : ℝ := ((k+n:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w k k)
    let ν := Measure.pi (fun _ : J ↦ complexUnitaryHaar F)
    let G (x : Ω) := ginibreRingRedistributedIntegrand z A Q V x.1 x.2 n
    let H (Y : U) := ginibreRingRadialReplacementPrefactor w n z Y*
      ∫ X : J→M,ginibreRingSpecialRadialFactor z A Q V
        (fun i ↦ X i-ginibreRingRadialShift z Y i) Y
        ∂Measure.pi (fun _ : J ↦ ginibreScaledWishartLaw w (k+n) k)
    Integrable G (μ.prod ν) →
    (∫⁻ Y in T,‖ginibreRingRadialReplacementError n z A Q V Y‖ₑ ∂ν)<⊤ →
    IntegrableOn H T ν := by
  intro w μ ν G H hG hE
  let _ : IsProbabilityMeasure (ginibreScaledWishartLaw w k k) := by
    unfold ginibreScaledWishartLaw
    exact (Measure.isProbabilityMeasure_map_iff
      ((continuous_id.const_smul w⁻¹).measurable.aemeasurable)).mpr inferInstance
  let _ : IsProbabilityMeasure μ := by unfold μ; infer_instance
  let _ : IsProbabilityMeasure ν := by unfold ν; infer_instance
  let K (Y : U) := ∫ X,G (X,Y) ∂μ
  have hI : Integrable K ν := hG.swap.integral_prod_left
  have hm : Measurable H :=
    measurable_ginibreRingTranslatedRadialIntegral (n:=n) z measurable_const measurable_const
      measurable_const measurable_id
  have hD : Integrable (K-H) (ν.restrict T) := by
    refine ⟨(hI.aestronglyMeasurable.mono_measure Measure.restrict_le_self).sub hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    exact hE
  have h := hI.restrict (s:=T) |>.sub hD
  rw [sub_sub_cancel] at h
  exact h

end NHBandPoisson
