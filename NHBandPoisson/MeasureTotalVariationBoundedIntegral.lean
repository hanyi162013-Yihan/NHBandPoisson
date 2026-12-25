module

public import NHBandPoisson.MeasureTotalVariationMapProduct
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Total variation controls the error in any bounded measurable
expectation, with no absolute continuity assumption. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem abs_integral_sub_le_mul_tvDist_of_bound {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {F : X → ℝ} {M : ℝ} (hF : Measurable F) (hM : ∀ x, |F x| ≤ M) :
    |(∫ x, F x ∂P)-(∫ x, F x ∂Q)| ≤ M*tvDist P Q := by
  obtain ⟨S,hS⟩ := exists_isHahnDecomposition P Q
  let P₁ := P.restrict S
  let Q₁ := Q.restrict S
  let P₂ := P.restrict Sᶜ
  let Q₂ := Q.restrict Sᶜ
  let D₁ := Q₁-P₁
  let D₂ := P₂-Q₂
  have h₁ : P₁ ≤ Q₁ := hS.le_on
  have h₂ : Q₂ ≤ P₂ := hS.ge_on_compl
  let _ : IsFiniteMeasure D₁ := isFiniteMeasure_of_le Q₁ Measure.sub_le
  let _ : IsFiniteMeasure D₂ := isFiniteMeasure_of_le P₂ Measure.sub_le
  have hI (μ : Measure X) [IsFiniteMeasure μ] : Integrable F μ :=
    Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hM x)
  have hP : (∫ x, F x ∂P) = (∫ x, F x ∂P₁)+(∫ x, F x ∂P₂) := by
    rw [← Measure.restrict_add_restrict_compl (μ := P) hS.measurableSet]
    exact integral_add_measure (hI P₁) (hI P₂)
  have hQ : (∫ x, F x ∂Q) = (∫ x, F x ∂Q₁)+(∫ x, F x ∂Q₂) := by
    rw [← Measure.restrict_add_restrict_compl (μ := Q) hS.measurableSet]
    exact integral_add_measure (hI Q₁) (hI Q₂)
  have hQ₁ : (∫ x, F x ∂Q₁) = (∫ x, F x ∂D₁)+(∫ x, F x ∂P₁) := by
    have h : D₁+P₁ = Q₁ := Measure.sub_add_cancel_of_le h₁
    rw [← h]
    exact integral_add_measure (hI D₁) (hI P₁)
  have hP₂ : (∫ x, F x ∂P₂) = (∫ x, F x ∂D₂)+(∫ x, F x ∂Q₂) := by
    have h : D₂+Q₂ = P₂ := Measure.sub_add_cancel_of_le h₂
    rw [← h]
    exact integral_add_measure (hI D₂) (hI Q₂)
  have hb (μ : Measure X) [IsFiniteMeasure μ] : |(∫ x, F x ∂μ)| ≤ M*μ.real univ := by
    rw [← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := M)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM x)
    exact h
  have hD : D₁.real univ+D₂.real univ = tvDist P Q := by
    rw [hS.tvDist_eq]
    change ((Q₁-P₁) univ).toReal+((P₂-Q₂) univ).toReal = _
    rw [Measure.sub_apply MeasurableSet.univ h₁,Measure.sub_apply MeasurableSet.univ h₂,
      ENNReal.toReal_sub_of_le (h₁ _) (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (h₂ _) (measure_ne_top _ _)]
    simp only [P₁,Q₁,P₂,Q₂,Measure.restrict_apply_univ,measureReal_def]
  rw [hP,hQ,hP₂,hQ₁]
  have hEq :
      ((∫ x, F x ∂P₁)+((∫ x, F x ∂D₂)+(∫ x, F x ∂Q₂)))-
        (((∫ x, F x ∂D₁)+(∫ x, F x ∂P₁))+(∫ x, F x ∂Q₂)) =
        (∫ x, F x ∂D₂)-(∫ x, F x ∂D₁) := by ring
  rw [hEq]
  exact (abs_sub _ _).trans ((add_le_add (hb D₂) (hb D₁)).trans_eq
    (by rw [← hD]; ring))

end NHBandPoisson
