module

public import NHBandPoisson.OpenBondProfile
public import NHBandPoisson.GaussianPolynomialPositiveLog

/-! The positive log of a diagonal Green entry has a uniform bound on
an event determined by bond sizes, even in a prescribed minor. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

noncomputable def logPlusNorm (z : ℂ) : ℝ := (positiveLogNorm z).toReal

theorem measurable_logPlusNorm : Measurable logPlusNorm := measurable_positiveLogNorm.ennreal_toReal

theorem logPlusNorm_nonneg (z : ℂ) : 0≤logPlusNorm z := ENNReal.toReal_nonneg

theorem ofReal_logPlusNorm (z : ℂ) : ENNReal.ofReal (logPlusNorm z)=positiveLogNorm z :=
  ENNReal.ofReal_toReal ENNReal.ofReal_ne_top

theorem log_le_logPlusNorm (z : ℂ) : Real.log ‖z‖≤logPlusNorm z := by
  unfold logPlusNorm positiveLogNorm
  rw [ENNReal.toReal_ofReal']
  exact le_max_left (Real.log ‖z‖) 0

theorem logPlusNorm_le_norm (z : ℂ) : logPlusNorm z≤‖z‖ := by
  unfold logPlusNorm positiveLogNorm
  rw [ENNReal.toReal_ofReal']
  refine max_le ?_ (norm_nonneg _)
  by_cases hz : z=0
  · simp [hz]
  · exact (Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hz)).trans (sub_le_self _ zero_le_one)

@[simp] theorem logPlusNorm_neg (z : ℂ) : logPlusNorm (-z)=logPlusNorm z := by
  simp [logPlusNorm,positiveLogNorm]

theorem logPlusNorm_add_le (x y : ℂ) :
    logPlusNorm (x+y)≤Real.log 2+logPlusNorm x+logPlusNorm y := by
  have hx : positiveLogNorm x≠⊤ := ENNReal.ofReal_ne_top
  have hy : positiveLogNorm y≠⊤ := ENNReal.ofReal_ne_top
  have hC : ENNReal.ofReal (Real.log 2)≠⊤ := ENNReal.ofReal_ne_top
  have hb : ENNReal.ofReal (Real.log 2)+positiveLogNorm x≠⊤ := ENNReal.add_ne_top.mpr ⟨hC,hx⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb,hy⟩) (positiveLogNorm_add_le x y)
  unfold logPlusNorm
  rw [ENNReal.toReal_add hb hy,ENNReal.toReal_add hC hx,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))] at h
  exact h

theorem lintegral_positiveLogNorm_openScalarDiag_restrict_le (hW : 0<W)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S)
    (e : J ↪ Site W (n+1)) (i : J) (z : ℂ) :
    (∫⁻ A in S, positiveLogNorm ((shiftedPrincipalSubmatrix e z A)⁻¹ i i) ∂openMatrixLaw W (n+1))≤
      scalarGaussianInverseBound W (1/2)*(openMatrixLaw W (n+1)) S := by
  let μ := openMatrixLaw W (n+1)
  let g := S.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator hS.1
  have hExt (A B : BandMatrix W (n+1)) (h : scalarDiagonalExteriorEq (e i) A B) : g A=g B :=
    hS.indicator_eq_of_scalarDiagExterior h
  let f (A : BandMatrix W (n+1)) := ENNReal.ofReal ((‖(shiftedPrincipalSubmatrix e z A)⁻¹ i i‖^2)^(1/2 : ℝ))
  have hF (A : BandMatrix W (n+1)) : f A*g A=S.indicator f A := by
    by_cases hA : A∈S <;> simp [g,hA]
  have h := lintegral_openScalarDiagonal_weighted_le hW e i z
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1) g hg hExt
  change (∫⁻ A, f A*g A ∂μ)≤_ at h
  simp_rw [hF,lintegral_indicator hS.1 f] at h
  have hG : (∫⁻ A, g A ∂μ)=μ S := lintegral_indicator_one hS.1
  rw [hG] at h
  refine (lintegral_mono (fun A ↦ ?_)).trans h
  have hv : (‖(shiftedPrincipalSubmatrix e z A)⁻¹ i i‖^2)^(1/2 : ℝ)=
      ‖(shiftedPrincipalSubmatrix e z A)⁻¹ i i‖ := by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
  rw [← ofReal_logPlusNorm]
  unfold f
  rw [hv]
  exact ENNReal.ofReal_le_ofReal (logPlusNorm_le_norm _)

theorem integral_logPlusNorm_openScalarDiag_restrict_le (hW : 0<W)
    (S : Set (BandMatrix W (n+1))) (hS : IsOpenBondEvent S)
    (e : J ↪ Site W (n+1)) (i : J) (z : ℂ) :
    let μ := openMatrixLaw W (n+1)
    let f (A : BandMatrix W (n+1)) := logPlusNorm ((shiftedPrincipalSubmatrix e z A)⁻¹ i i)
    Integrable f (μ.restrict S) ∧
      (∫ A in S, f A ∂μ)≤(scalarGaussianInverseBound W (1/2)).toReal*(μ S).toReal := by
  intro μ f
  have hf : Measurable f := measurable_logPlusNorm.comp
    ((measurable_complexMatrixInverse.comp (continuous_shiftedPrincipalSubmatrix e z).measurable).eval_matrix
      (i := i) (j := i))
  have hP := lintegral_positiveLogNorm_openScalarDiag_restrict_le hW S hS e i z
  have hTop : scalarGaussianInverseBound W (1/2)*μ S<⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ S)
  have he (A : BandMatrix W (n+1)) : ENNReal.ofReal (f A)=
      positiveLogNorm ((shiftedPrincipalSubmatrix e z A)⁻¹ i i) := ofReal_logPlusNorm _
  have hp (A : BandMatrix W (n+1)) : 0≤f A := logPlusNorm_nonneg _
  constructor
  · refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (hp _),he]
    exact hP.trans_lt hTop
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hp) hf.aestronglyMeasurable]
    simp_rw [he]
    exact (ENNReal.toReal_mono hTop.ne hP).trans_eq ENNReal.toReal_mul

end NHBandPoisson
