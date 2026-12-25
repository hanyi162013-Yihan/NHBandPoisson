module

public import NHBandPoisson.CrossoverCircleProbability
public import NHBandPoisson.CrossoverLogarithmicSpectrumCount
public import NHBandPoisson.CrossoverRankOneComplementPalm
public import Mathlib.MeasureTheory.Integral.Prod

/-! A two-source determinant bound implies the averaged logarithmic
root-count bound used in Proposition 18.4. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Metric
open scoped ENNReal NNReal

namespace NHBandPoisson

section Jensen

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
/-- Under a probability on complementary matrices, a uniform circle
bound on the tested determinant ratio controls the expected root count. -/
theorem integrable_and_integral_crossoverLogarithmicSpectrumCount_le_log_of_circle_bound
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω→Matrix I I ℂ} (hB : Measurable B) {a ε : ℂ} (c : ℂ) (hε : ε≠0)
    (hPin : ∀ᵐ p ∂μ, (B p-a • 1).det≠0) {R C : ℝ} (hR : 0<R)
    (hCircle : ∀ z∈sphere (0:ℂ) R,
      (∫⁻ p,ENNReal.ofReal (‖Complex.exp (c*z)*(B p-(a+ε*z) • 1).det/(B p-a • 1).det‖^2)
        ∂μ)≤ENNReal.ofReal C) :
    Integrable (fun p ↦ crossoverLogarithmicSpectrumCount R (ε⁻¹ • (B p-a • 1))) μ ∧
      (∫ p,crossoverLogarithmicSpectrumCount R (ε⁻¹ • (B p-a • 1)) ∂μ)≤Real.log C := by
  let ν := crossoverCircleProbability R
  let f (p : Ω) := crossoverLogarithmicSpectrumCount R (ε⁻¹ • (B p-a • 1))
  let F (p : Ω × ℂ) :=
    ‖Complex.exp (c*p.2)*(B p.1-(a+ε*p.2) • 1).det/(B p.1-a • 1).det‖^2
  let g (p : Ω) := ∫ z,F (p,z) ∂ν
  have hMeasF : Measurable F := by
    have hComp : Measurable (fun p : Ω × ℂ ↦ B p.1-(a+ε*p.2) • 1) := by
      apply Measurable.of_eval_matrix
      intro i j
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      have hEntry : Measurable (fun p : Ω × ℂ ↦ B p.1 i j) :=
        hB.eval_matrix.comp measurable_fst
      have hShift : Measurable (fun p : Ω × ℂ ↦ (a+ε*p.2)*(1 : Matrix I I ℂ) i j) :=
        (measurable_const.add (measurable_snd.const_mul ε)).mul measurable_const
      exact hEntry.sub hShift
    have hDet : Measurable (fun p : Ω × ℂ ↦ (B p.1-(a+ε*p.2) • 1).det) :=
      (continuous_id.matrix_det.measurable).comp hComp
    have hBase : Measurable (fun p : Ω × ℂ ↦ (B p.1-a • 1).det) :=
      ((continuous_id.sub (continuous_const (y:=a • (1:Matrix I I ℂ)))).matrix_det.measurable).comp
        (hB.comp measurable_fst)
    have hTilt : Measurable (fun p : Ω × ℂ ↦ Complex.exp (c*p.2)) :=
      Complex.continuous_exp.measurable.comp (measurable_snd.const_mul c)
    exact (((hTilt.mul hDet).div hBase).norm.pow_const (2:ℕ))
  have hFNonneg (p : Ω) (z : ℂ) : 0≤F (p,z) := sq_nonneg _
  have hgMeas : StronglyMeasurable g := hMeasF.stronglyMeasurable.integral_prod_right'
  have hInt (p : Ω) : Integrable (fun z ↦ F (p,z)) ν := by
    unfold ν
    apply integrable_crossoverCircleProbability_of_continuous
    have hTest : Continuous (fun z : ℂ ↦ B p-(a+ε*z) • (1:Matrix I I ℂ)) :=
      continuous_const.sub ((continuous_const.add (continuous_const.mul continuous_id)).smul continuous_const)
    have hE : Continuous (fun z : ℂ ↦ Complex.exp (c*z)) :=
      Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    change Continuous (fun z : ℂ ↦ ‖Complex.exp (c*z)*(B p-(a+ε*z) • 1).det/(B p-a • 1).det‖^2)
    exact (((hE.mul hTest.matrix_det).div_const ((B p-a • 1).det)).norm).pow (2:ℕ)
  have hgNonneg : ∀ p, 0≤g p := fun p ↦ integral_nonneg (hFNonneg p)
  have hG :
      (∫⁻ p,ENNReal.ofReal (g p) ∂μ)≤ENNReal.ofReal C := by
    calc
      _ = ∫⁻ p,∫⁻ z,ENNReal.ofReal (F (p,z)) ∂ν ∂μ := by
        apply lintegral_congr
        exact fun p ↦ ofReal_integral_eq_lintegral_ofReal (hInt p) (ae_of_all _ (hFNonneg p))
      _ = ∫⁻ z,∫⁻ p,ENNReal.ofReal (F (p,z)) ∂μ ∂ν :=
        lintegral_lintegral_swap hMeasF.ennreal_ofReal.aemeasurable
      _ ≤ ∫⁻ _ : ℂ,ENNReal.ofReal C ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_mem_sphere_crossoverCircleProbability R] with z hz
        exact hCircle z (by rwa [abs_of_pos hR] at hz)
      _ = _ := by simp
  have hgInt : Integrable g μ :=
    (lintegral_ofReal_ne_top_iff_integrable hgMeas.aestronglyMeasurable (ae_of_all _ hgNonneg)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hG)
  have hfMeas : Measurable f := (measurable_crossoverLogarithmicSpectrumCount R).comp
    (((continuous_id.sub continuous_const).const_smul ε⁻¹).measurable.comp hB)
  have hfNonneg : ∀ p, 0≤f p := fun p ↦ crossoverLogarithmicSpectrumCount_nonneg _ _
  have hExp : ∀ᵐ p ∂μ,Real.exp (f p)≤g p := by
    filter_upwards [hPin] with p hp
    have h := exp_crossoverLogarithmicSpectrumCount_le_circleAverage (B p) c hε hp hR
    change Real.exp (f p)≤Real.circleAverage (fun z ↦ F (p,z)) 0 R at h
    have hMeas : Measurable (fun z ↦ F (p,z)) :=
      hMeasF.comp (measurable_const.prodMk measurable_id)
    exact h.trans_eq (integral_crossoverCircleProbability_eq_circleAverage hMeas R).symm
  have hOne : 1≤∫ p,g p ∂μ := by
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono_ae (integrable_const (1:ℝ)) hgInt (by
        filter_upwards [hExp] with p hp
        exact (Real.one_le_exp_iff.mpr (hfNonneg p)).trans hp))
  have hC : (∫ p,g p ∂μ)≤C := by
    rw [← ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all _ hgNonneg)] at hG
    have hC0 : 0<C := ENNReal.ofReal_pos.mp
      ((ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hOne)).trans_le hG)
    exact (ENNReal.ofReal_le_ofReal_iff hC0.le).mp hG
  have hfInt : Integrable f μ := hgInt.mono' hfMeas.aestronglyMeasurable (hExp.mono fun p hp ↦ by
    rw [Real.norm_of_nonneg (hfNonneg p)]
    exact ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans hp)
  refine ⟨hfInt,?_⟩
  exact (crossover_integral_logCount_le_log_integral hfMeas.aestronglyMeasurable
    (ae_of_all _ hfNonneg) hgInt hExp).trans
      (Real.log_le_log (zero_lt_one.trans_le hOne) hC)

theorem integral_crossoverLogarithmicSpectrumCount_le_log_of_circle_bound
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Ω→Matrix I I ℂ} (hB : Measurable B) {a ε : ℂ} (c : ℂ) (hε : ε≠0)
    (hPin : ∀ᵐ p ∂μ, (B p-a • 1).det≠0) {R C : ℝ} (hR : 0<R)
    (hCircle : ∀ z∈sphere (0:ℂ) R,
      (∫⁻ p,ENNReal.ofReal (‖Complex.exp (c*z)*(B p-(a+ε*z) • 1).det/(B p-a • 1).det‖^2)
        ∂μ)≤ENNReal.ofReal C) :
    (∫ p,crossoverLogarithmicSpectrumCount R (ε⁻¹ • (B p-a • 1)) ∂μ)≤Real.log C :=
  (integrable_and_integral_crossoverLogarithmicSpectrumCount_le_log_of_circle_bound hB c hε hPin hR hCircle).2

end Jensen

variable {l k m : ℕ}
local notation "R" => Fin 1 ⊕ Fin m
variable (d : (Fin 1 ⊕ Fin m)≃Site (1+k) (l+1))
variable (q : SchurFlagSupportedPivots (k:=1) (schurFlagReindexedRingSupport d))

/-- Finite-size form of the Jensen step in the bulk pair calibration,
with the input stated directly as a two-source intensity estimate. -/
theorem integral_crossoverRankOneComplementPalmMeasure_logarithmicCount_le
    {a ε : ℂ} (c : ℂ) (hε : ε≠0) {r C : ℝ} (hr : 0<r)
    (h0 : crossoverRankOnePinTestIntensity d q a a≠0)
    (hTop : crossoverRankOnePinTestIntensity d q a a≠⊤)
    (hCircle : ∀ z∈sphere (0:ℂ) r,
      (crossoverRankOnePinTestIntensity d q a a)⁻¹*
        (ENNReal.ofReal (‖Complex.exp (c*z)‖^2)*
          crossoverRankOnePinTestIntensity d q a (a+ε*z))≤ENNReal.ofReal C) :
    (∫ p,crossoverLogarithmicSpectrumCount r
      (ε⁻¹ • (crossoverRankOnePinnedComplement d q a p-a • 1))
      ∂crossoverRankOneComplementPalmMeasure d q a)≤Real.log C := by
  let μ := crossoverRankOneComplementPalmMeasure d q a
  let B := crossoverRankOnePinnedComplement d q a
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_crossoverRankOneComplementPalmMeasure d q h0 hTop
  have hB : Measurable B := measurable_crossoverRankOnePinnedComplement d q a
  have hPin : ∀ᵐ p ∂μ, (B p-a • 1).det≠0 :=
    ae_crossoverRankOneComplementPalmMeasure_det_ne_zero d q a
  have hBound (z : ℂ) (hz : z∈sphere (0:ℂ) r) :
      (∫⁻ p,ENNReal.ofReal (‖Complex.exp (c*z)*(B p-(a+ε*z) • 1).det/(B p-a • 1).det‖^2)
        ∂μ)≤ENNReal.ofReal C :=
    (lintegral_crossoverRankOneComplementPalmMeasure_ratio_le d q a (a+ε*z)
      (Complex.exp (c*z))).trans (hCircle z hz)
  exact integral_crossoverLogarithmicSpectrumCount_le_log_of_circle_bound
    (μ:=μ) (B:=B) hB c hε hPin hr hBound

end NHBandPoisson
