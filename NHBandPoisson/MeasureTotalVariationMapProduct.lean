module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Pushforward contracts total variation, and adding a common
independent probability coordinate preserves it. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem measureReal_sub_le_of_hahn {X : Type*} [MeasurableSpace X] {P Q : Measure X}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {A B : Set X}
    (h : IsHahnDecomposition P Q A) (hB : MeasurableSet B) :
    Q.real B-P.real B ≤ Q.real A-P.real A := by
  let P₁ := P.restrict A
  let Q₁ := Q.restrict A
  let P₂ := P.restrict Aᶜ
  let Q₂ := Q.restrict Aᶜ
  have h₁ : P = P₁+P₂ := (Measure.restrict_add_restrict_compl h.measurableSet).symm
  have h₂ : Q = Q₁+Q₂ := (Measure.restrict_add_restrict_compl h.measurableSet).symm
  have hP : P.real B = P₁.real B+P₂.real B := by conv_lhs => rw [h₁]; rw [measureReal_add_apply]
  have hQ : Q.real B = Q₁.real B+Q₂.real B := by conv_lhs => rw [h₂]; rw [measureReal_add_apply]
  have hP₁ : P₁.real univ = P.real A := by simp only [P₁,measureReal_def,Measure.restrict_apply_univ]
  have hQ₁ : Q₁.real univ = Q.real A := by simp only [Q₁,measureReal_def,Measure.restrict_apply_univ]
  have hL : Q₂.real B ≤ P₂.real B := ENNReal.toReal_mono (measure_ne_top _ _) (h.ge_on_compl B)
  let D := Q₁-P₁
  let _ : IsFiniteMeasure D := isFiniteMeasure_of_le _ Measure.sub_le
  have hD (S : Set X) (hS : MeasurableSet S) : D.real S = Q₁.real S-P₁.real S := by
    have hOn : P₁ ≤ Q₁ := h.le_on
    change ((Q₁-P₁) S).toReal = (Q₁ S).toReal-(P₁ S).toReal
    rw [Measure.sub_apply hS hOn,ENNReal.toReal_sub_of_le (hOn S) (measure_ne_top _ _)]
  have hBound := measureReal_mono (μ := D) (subset_univ B)
  rw [hD B hB,hD univ MeasurableSet.univ,hP₁,hQ₁] at hBound
  linarith only [hP,hQ,hL,hBound]

theorem tvDist_map_le_of_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] {f : X → Y} (hf : Measurable f) :
    tvDist (P.map f) (Q.map f) ≤ tvDist P Q := by
  obtain ⟨A,hA⟩ := exists_isHahnDecomposition P Q
  obtain ⟨B,hB⟩ := exists_isHahnDecomposition (P.map f) (Q.map f)
  rw [hB.tvDist_eq,hA.tvDist_eq,map_measureReal_apply hf hB.measurableSet,
    map_measureReal_apply hf hB.measurableSet,map_measureReal_apply hf hB.measurableSet.compl,
    map_measureReal_apply hf hB.measurableSet.compl]
  have h₁ := measureReal_sub_le_of_hahn hA (hf hB.measurableSet)
  have h₂ := measureReal_sub_le_of_hahn hA.compl (hf hB.measurableSet.compl)
  linarith only [h₁,h₂]

theorem tvDist_prod_left_eq_of_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (γ : Measure X) [IsProbabilityMeasure γ] (P Q : Measure Y) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    tvDist (γ.prod P) (γ.prod Q) = tvDist P Q := by
  obtain ⟨A,hA⟩ := exists_isHahnDecomposition P Q
  let S := (univ : Set X) ×ˢ A
  have hS : Sᶜ = (univ : Set X) ×ˢ Aᶜ := by ext p; simp [S]
  have hH : IsHahnDecomposition (γ.prod P) (γ.prod Q) S := by
    refine ⟨MeasurableSet.univ.prod hA.measurableSet,?_,?_⟩
    · dsimp only [S]
      rw [← Measure.prod_restrict,← Measure.prod_restrict]
      exact Measure.prod_mono le_rfl hA.le_on
    · rw [hS,← Measure.prod_restrict,← Measure.prod_restrict]
      exact Measure.prod_mono le_rfl hA.ge_on_compl
  have hMass (μ : Measure Y) [IsFiniteMeasure μ] (B : Set Y) :
      (γ.prod μ).real ((univ : Set X) ×ˢ B) = μ.real B := by
    rw [measureReal_def,Measure.prod_prod,measure_univ,one_mul,measureReal_def]
  rw [hH.tvDist_eq,hA.tvDist_eq,hS]
  change (γ.prod Q).real (univ ×ˢ A)-(γ.prod P).real (univ ×ˢ A)+
    ((γ.prod P).real (univ ×ˢ Aᶜ)-(γ.prod Q).real (univ ×ˢ Aᶜ)) = _
  rw [hMass,hMass,hMass,hMass]

end NHBandPoisson
