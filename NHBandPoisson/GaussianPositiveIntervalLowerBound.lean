module

public import NHBandPoisson.GaussianQuadraticIntervalBound

/-! On a nonnegative interval, its right-end Gaussian density
times its length bounds the probability below. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem gaussianReal_zero_Icc_lower_bound {v : ℝ≥0} (hv : v ≠ 0) {l r : ℝ}
    (hl : 0 ≤ l) (hlr : l ≤ r) :
    gaussianPDFReal 0 v r*(r-l) ≤ (gaussianReal 0 v).real (Icc l r) := by
  have hFin : IsFiniteMeasure (volume.restrict (Icc l r)) := ⟨by
    rw [Measure.restrict_apply_univ,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hMono (x : ℝ) (hx : x ∈ Icc l r) : gaussianPDFReal 0 v r ≤ gaussianPDFReal 0 v x := by
    simp only [gaussianPDFReal_def,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hsq := (sq_le_sq₀ (hl.trans hx.1) (hl.trans hlr)).mpr hx.2
    exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
  have hI : (∫ x in Icc l r, gaussianPDFReal 0 v x) ≥ 0 :=
    integral_nonneg fun _ ↦ gaussianPDFReal_nonneg _ _ _
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv,ENNReal.toReal_ofReal hI]
  calc
    _ = ∫ _ in Icc l r, gaussianPDFReal 0 v r := by
      rw [integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlr),smul_eq_mul,mul_comm]
    _ ≤ _ := integral_mono_ae (integrable_const _) (integrable_gaussianPDFReal _ _).restrict
      (ae_restrict_mem measurableSet_Icc |>.mono hMono)

end NHBandPoisson
