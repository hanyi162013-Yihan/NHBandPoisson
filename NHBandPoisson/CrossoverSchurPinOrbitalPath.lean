module

public import NHBandPoisson.CrossoverSchurPinOrbitalIntegral
public import NHBandPoisson.CrossoverSchurPinSampler

/-! A single Haar basis is shared by the whole positive Gram path. Jensen's
inequality bounds the reciprocal of the time-averaged pin precision by
the time-average of the one-site reciprocals. -/

@[expose] public noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal NNReal

namespace NHBandPoisson

local notation "I" => Fin 2
local notation "M" => Matrix I I ℂ
local notation "U" => ComplexUnitary I

private theorem inv_mean_le_mean_inv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a : Ω → ℝ} (ha : ∀ x, 0<a x) (hi : Integrable a μ) (hj : Integrable (fun x ↦ (a x)⁻¹) μ) :
    (∫ x, a x ∂μ)⁻¹ ≤ ∫ x, (a x)⁻¹ ∂μ := by
  let m := ∫ x, a x ∂μ
  have hm : 0 < m := (integral_pos_iff_support_of_nonneg (fun x ↦ (ha x).le) hi).mpr (by
    rw [show Function.support a = univ from eq_univ_iff_forall.mpr fun x ↦ (ha x).ne',measure_univ]
    exact zero_lt_one)
  have hPoint (x : Ω) : 2*m⁻¹-(m⁻¹)^2*a x ≤ (a x)⁻¹ := by
    field_simp [hm,ha x]
    nlinarith only [sq_nonneg (m-a x)]
  have h := integral_mono ((integrable_const (2*m⁻¹)).sub (hi.const_mul _)) hj hPoint
  change (∫ x, 2*m⁻¹-m⁻¹^2*a x ∂μ) ≤ _ at h
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,integral_const_mul] at h
  change 2*m⁻¹-m⁻¹^2*m ≤ _ at h
  have he : 2*m⁻¹-m⁻¹^2*m=m⁻¹ := by field_simp; norm_num
  rwa [he] at h

set_option maxHeartbeats 1500000 in
/-- This bound is dimensionless and uniform over the positive Grams in
a mixture. The same Haar unitary is used at every sample point. -/
theorem lintegral_inv_mean_crossoverSchurPinOrbitalPrecision
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → M) (hF : ∀ x, (F x).PosDef) (hM : Measurable F)
    (hI : ∀ u, Integrable (fun x ↦ crossoverSchurPinOrbitalPrecision (F x) u) μ)
    (hJ : ∀ u, Integrable (fun x ↦ (crossoverSchurPinOrbitalPrecision (F x) u)⁻¹) μ) :
    (∫⁻ u : U, ENNReal.ofReal ((∫ x, crossoverSchurPinOrbitalPrecision (F x) u ∂μ)⁻¹) ∂complexUnitaryHaar I) ≤ 1 := by
  let f (q : U × Ω) := ENNReal.ofReal (crossoverSchurPinOrbitalPrecision (F q.2) q.1)⁻¹
  have hf : Measurable f := by
    have hrot : Continuous (fun q : U × M ↦ q.1.val*q.2*q.1.valᴴ) := by
      have hU : Continuous (fun q : U × M ↦ q.1.val) := continuous_subtype_val.comp continuous_fst
      exact (hU.matrix_mul continuous_snd).matrix_mul hU.matrix_conjTranspose
    have hpair : Measurable (fun q : U × Ω ↦ (q.1,F q.2)) := measurable_fst.prodMk (hM.comp measurable_snd)
    have hm : Measurable (fun q : U × Ω ↦ q.1.val*F q.2*q.1.valᴴ) :=
      hrot.measurable.comp hpair
    have hh : Measurable (fun q : U × Ω ↦ (q.1.val*F q.2*q.1.valᴴ) 0 0) :=
      (measurable_pi_apply (0:I)).comp ((measurable_pi_apply (0:I)).comp hm)
    have hdet : Measurable (fun q : U × Ω ↦ (F q.2).det.re) :=
      Complex.measurable_re.comp ((continuous_id (X := M)).matrix_det.measurable.comp (hM.comp measurable_snd))
    exact (((Complex.measurable_re.comp hh).pow_const 2).div hdet).inv.ennreal_ofReal
  calc
    _ ≤ ∫⁻ u, ∫⁻ x, f (u,x) ∂μ ∂complexUnitaryHaar I := by
      apply lintegral_mono
      intro u
      have hp (x : Ω) := crossoverSchurPinOrbitalPrecision_pos (hF x) u
      exact (ENNReal.ofReal_le_ofReal (inv_mean_le_mean_inv μ hp (hI u) (hJ u))).trans_eq
        (ofReal_integral_eq_lintegral_ofReal (hJ u) (ae_of_all _ fun x ↦ inv_nonneg.mpr (hp x).le))
    _ = ∫⁻ x, ∫⁻ u, f (u,x) ∂complexUnitaryHaar I ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = 1 := by
      simp only [f,fun x ↦ lintegral_inv_crossoverSchurPinOrbitalPrecision (hF x),
        lintegral_const,measure_univ,mul_one]

def crossoverSchurPinOrbitalPathPrecision (F : C(unitInterval,M)) (u : U) : ℝ :=
  ∫ t in (0:ℝ)..1, crossoverSchurPinOrbitalPrecision (F (projIcc 0 1 zero_le_one t)) u

theorem lintegral_inv_crossoverSchurPinOrbitalPathPrecision (F : C(unitInterval,M)) (hF : ∀ t, (F t).PosDef) :
    (∫⁻ u : U, ENNReal.ofReal (crossoverSchurPinOrbitalPathPrecision F u)⁻¹ ∂complexUnitaryHaar I) ≤ 1 := by
  let p := projIcc (0:ℝ) 1 zero_le_one
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hG : Continuous (fun t : ℝ ↦ F (p t)) := F.continuous.comp continuous_projIcc
  have hfun (u : U) : Continuous (fun t : ℝ ↦ crossoverSchurPinOrbitalPrecision (F (p t)) u) := by
    unfold crossoverSchurPinOrbitalPrecision
    have hU := (continuous_const (y := u.val)).matrix_mul hG |>.matrix_mul (continuous_const (y := u.valᴴ))
    have he : Continuous (fun t : ℝ ↦ (u.val*F (p t)*u.valᴴ) 0 0) :=
      (continuous_apply (0:I)).comp ((continuous_apply (0:I)).comp hU)
    exact ((Complex.continuous_re.comp he).pow 2).div (Complex.continuous_re.comp hG.matrix_det)
      (fun t ↦ (Complex.pos_iff.mp (hF (p t)).det_pos).1.ne')
  have int (f : ℝ → ℝ) (hf : Continuous f) : Integrable f μ :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h := lintegral_inv_mean_crossoverSchurPinOrbitalPrecision μ _ (fun t ↦ hF (p t)) hG.measurable
    (fun u ↦ int _ (hfun u)) (fun u ↦ int _ ((hfun u).inv₀ (fun t ↦ (crossoverSchurPinOrbitalPrecision_pos (hF (p t)) u).ne')))
  simpa only [crossoverSchurPinOrbitalPathPrecision,intervalIntegral.integral_of_le zero_le_one,μ,p] using h

end NHBandPoisson
