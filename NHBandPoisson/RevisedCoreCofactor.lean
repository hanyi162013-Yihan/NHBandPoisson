module

public import NHBandPoisson.RevisedCoreSpread

/-! A column of the completion may be resampled without changing its
cofactor vector. Its variance controls the inverse second power of the
corresponding inverse-row norm. This gives the needed first-moment lower
bound and does not require moments of a singular inverse. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Matrix ENNReal

namespace NHBandPoisson

variable {W : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def revisedCoreHeight (j : J) (M : Matrix J J ℂ) :=
  ‖M.det‖^2 / ∑ i, ‖M.adjugate j i‖^2

theorem measurable_revisedCoreHeight (j : J) : Measurable (revisedCoreHeight j) :=
  (continuous_id.matrix_det.measurable.norm.pow_const 2).div (Finset.measurable_fun_sum _
    (fun i _ ↦ ((continuous_adjugate_apply j i).measurable.norm.pow_const 2)))

theorem revisedCore_adjugate_update (M : Matrix J J ℂ) (j i : J) (z : J → ℂ) :
    (M.updateCol j z).adjugate j i = M.adjugate j i := by
  change (M.updateCol j z).adjugateᵀ i j = M.adjugateᵀ i j
  rw [Matrix.adjugate_transpose,Matrix.adjugate_transpose,Matrix.adjugate_apply,Matrix.adjugate_apply]
  apply congrArg Matrix.det
  ext k l
  by_cases h : k=j <;> simp [Matrix.updateRow_apply,h]

theorem revisedCore_det_update (M : Matrix J J ℂ) (j : J) (z : J → ℂ) :
    (M.updateCol j z).det = ∑ i, z i * M.adjugate j i := by
  rw [Matrix.det_eq_sum_mul_adjugate_col _ j]
  simp only [revisedCore_adjugate_update,Matrix.updateCol_self]

/-- The completed matrix in boundary coordinates has independent columns
with second moments bounded by 1/(3W) in every unit direction. -/
def RevisedCoreColumnMoment (W : ℕ) (μ : Measure (Matrix J J ℂ)) : Prop :=
  ∀ j : J, ∃ ν : Measure (J → ℂ), IsProbabilityMeasure ν ∧
    MeasurePreserving (fun p : Matrix J J ℂ × (J → ℂ) ↦ p.1.updateCol j p.2) (μ.prod ν) μ ∧
    ∀ c : J → ℂ, (∫⁻ z, ENNReal.ofReal (‖∑ i, z i * c i‖^2) ∂ν) ≤
      ENNReal.ofReal ((∑ i, ‖c i‖^2) / (3 * (W:ℝ)))

theorem revisedCore_height_mean (μ : Measure (Matrix J J ℂ)) [IsProbabilityMeasure μ]
    (h : RevisedCoreColumnMoment W μ) (j : J) :
    (∫⁻ M, ENNReal.ofReal (revisedCoreHeight j M) ∂μ) ≤ ENNReal.ofReal (1/(3*(W:ℝ))) := by
  obtain ⟨ν,hν,hmap,hVar⟩ := h j
  let F M := ENNReal.ofReal (revisedCoreHeight j M)
  have hm : Measurable F := (measurable_revisedCoreHeight j).ennreal_ofReal
  change (∫⁻ M, F M ∂μ) ≤ _
  rw [← hmap.lintegral_comp hm,lintegral_prod _
    (show Measurable (fun p : Matrix J J ℂ × (J → ℂ) ↦ F (p.1.updateCol j p.2)) from
      hm.comp hmap.measurable).aemeasurable]
  refine le_trans (b := ∫⁻ _M, ENNReal.ofReal (1/(3*(W:ℝ))) ∂μ)
    (lintegral_mono ?_) (by rw [lintegral_const,measure_univ,mul_one])
  intro M
  let c := fun i ↦ M.adjugate j i
  let D := ∑ i, ‖c i‖^2
  have hD : 0 ≤ D := by unfold D; positivity
  have he (z : J → ℂ) : F (M.updateCol j z) =
      ENNReal.ofReal (‖∑ i,z i * c i‖^2) * ENNReal.ofReal D⁻¹ := by
    unfold F revisedCoreHeight
    simp only [revisedCore_adjugate_update,revisedCore_det_update,div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _)]
    rfl
  simp only [he]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_right (hVar c) zero_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change D/(3*(W:ℝ)) * D⁻¹ ≤ _
  rcases hD.eq_or_lt with he'|hp
  · rw [← he',zero_div,zero_mul]
    positivity
  · rw [div_mul_eq_mul_div,mul_inv_cancel₀ hp.ne']

theorem revisedCore_inverse_row_sq (j : J) (M : Matrix J J ℂ) :
    (∑ i, ‖M⁻¹ j i‖^2) = (∑ i, ‖M.adjugate j i‖^2)/‖M.det‖^2 := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,norm_mul,
    norm_inv,mul_pow,inv_pow,← Finset.mul_sum,div_eq_inv_mul]

theorem revisedCore_inverse_row_point (j : J) (M : Matrix J J ℂ) (hM : M.det ≠ 0) :
    Real.sqrt W ≤ Real.sqrt (∑ i, ‖M⁻¹ j i‖^2) +
      (Real.sqrt W * (W:ℝ)) * revisedCoreHeight j M := by
  let D := ∑ i, ‖M.adjugate j i‖^2
  have hD : 0 < D := by
    by_contra! h
    have hz : ∀ i, M.adjugate j i = 0 := by
      intro i
      have hi : ‖M.adjugate j i‖^2 ≤ D :=
        Finset.single_le_sum (f := fun k ↦ ‖M.adjugate j k‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      exact norm_eq_zero.mp (by nlinarith)
    exact hM (by rw [Matrix.det_eq_sum_mul_adjugate_col _ j]; simp [hz])
  rw [revisedCore_inverse_row_sq]
  change Real.sqrt W ≤ Real.sqrt (D/‖M.det‖^2) +
    (Real.sqrt W * (W:ℝ)) * (‖M.det‖^2/D)
  rcases le_total ((W:ℝ)*‖M.det‖^2) D with h|h
  · exact (Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity : 0 < ‖M.det‖^2)).mpr h)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hu : 1 ≤ (W:ℝ) * (‖M.det‖^2/D) := by
      rw [← mul_div_assoc,le_div_iff₀ hD,one_mul]
      exact h
    rw [mul_assoc]
    exact (le_mul_of_one_le_right (Real.sqrt_nonneg _) hu).trans
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem revisedCore_inverse_row_lower (hW : 0 < W)
    (μ : Measure (Matrix J J ℂ)) [IsProbabilityMeasure μ]
    (h : RevisedCoreColumnMoment W μ) (hdet : ∀ᵐ M ∂μ, M.det ≠ 0) (j : J) :
    ENNReal.ofReal (Real.sqrt W / 2) ≤
      ∫⁻ M, ENNReal.ofReal (Real.sqrt (∑ i, ‖M⁻¹ j i‖^2)) ∂μ := by
  let c := Real.sqrt W * (W:ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  let F M := ENNReal.ofReal (revisedCoreHeight j M)
  let G (M : Matrix J J ℂ) := ENNReal.ofReal (Real.sqrt (∑ i, ‖M⁻¹ j i‖^2))
  have hm : Measurable (fun M ↦ ENNReal.ofReal c * F M) :=
    measurable_const.mul (measurable_revisedCoreHeight j).ennreal_ofReal
  have hmain : ENNReal.ofReal (Real.sqrt W) ≤
      (∫⁻ M,G M ∂μ) + ENNReal.ofReal c * ENNReal.ofReal (1/(3*(W:ℝ))) := by
    refine le_trans (b := ∫⁻ M, G M + ENNReal.ofReal c * F M ∂μ) ?_ ?_
    · rw [← show (∫⁻ _M, ENNReal.ofReal (Real.sqrt W) ∂μ) =
        ENNReal.ofReal (Real.sqrt W) by rw [lintegral_const,measure_univ,mul_one]]
      apply lintegral_mono_ae
      filter_upwards [hdet] with M hM
      have hp := revisedCore_inverse_row_point (W := W) j M hM
      exact (ENNReal.ofReal_le_ofReal hp).trans (ENNReal.ofReal_add_le.trans_eq
        (by rw [ENNReal.ofReal_mul (show 0 ≤ Real.sqrt W * (W:ℝ) from hc)]))
    · rw [lintegral_add_right _ hm,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (revisedCore_height_mean μ h j) zero_le)
  by_contra! hn
  have ht := hmain.trans (add_le_add hn.le le_rfl)
  rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  have he : c * (1/(3*(W:ℝ))) = Real.sqrt W / 3 := by unfold c; field_simp
  linarith [show 0 < Real.sqrt W by positivity]

end NHBandPoisson
