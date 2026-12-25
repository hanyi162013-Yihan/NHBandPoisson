module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! A local upper density comparison and small exterior masses
give a total-variation estimate for probability laws. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem tvDist_le_of_restrict_le_smul {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {s : Set X} (hs : MeasurableSet s) {c : ℝ} (hc : 1 ≤ c)
    (hPQ : P.restrict s ≤ ENNReal.ofReal c • Q.restrict s) :
    tvDist P Q ≤ 2*(c-1)+2*(P.real sᶜ+Q.real sᶜ) := by
  let P₁ := P.restrict s
  let Q₁ := Q.restrict s
  let R := ENNReal.ofReal c • Q₁
  let _ : IsFiniteMeasure R := Q₁.smul_finite ENNReal.ofReal_ne_top
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hcE : 1 ≤ ENNReal.ofReal c := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hc
  have hQR : Q₁ ≤ R := by
    apply Measure.le_iff.mpr
    intro A _
    change Q₁ A ≤ (ENNReal.ofReal c • Q₁) A
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      Q₁ A = 1*Q₁ A := (one_mul _).symm
      _ ≤ _ := by gcongr
  have hA := tvDist_triangle P₁ R Q₁
  rw [tvDist_of_le hPQ,tvDist_of_ge hQR] at hA
  have hR : R.real univ = c*Q.real s := by
    unfold R Q₁
    rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal hc₀]
    simp only [measureReal_def,Measure.restrict_apply_univ]
  have hP₁ : P₁.real univ = P.real s := by
    simp only [P₁,measureReal_def,Measure.restrict_apply_univ]
  have hQ₁ : Q₁.real univ = Q.real s := by
    simp only [Q₁,measureReal_def,Measure.restrict_apply_univ]
  rw [hR,hP₁,hQ₁] at hA
  have hB := tvDist_le_add (μ:=P.restrict sᶜ) (ν:=Q.restrict sᶜ)
  simp only [measureReal_def,Measure.restrict_apply_univ] at hB
  change tvDist (P.restrict sᶜ) (Q.restrict sᶜ) ≤ P.real sᶜ+Q.real sᶜ at hB
  have hWhole := tvDist_restrict_add_compl (μ:=P) (ν:=Q) hs
  change tvDist P₁ Q₁+tvDist (P.restrict sᶜ) (Q.restrict sᶜ) = tvDist P Q at hWhole
  have hPc := probReal_compl_eq_one_sub (μ:=P) hs
  have hQc := probReal_compl_eq_one_sub (μ:=Q) hs
  have hQle : Q.real s ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  have hDiff := mul_le_mul_of_nonneg_left hQle (sub_nonneg.mpr hc)
  nlinarith only [hA,hB,hWhole,hPc,hQc,hDiff,
    show 0 ≤ Q.real sᶜ from measureReal_nonneg]

end NHBandPoisson
