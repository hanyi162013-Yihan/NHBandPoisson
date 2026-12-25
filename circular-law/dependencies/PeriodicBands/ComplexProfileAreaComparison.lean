module

public import PeriodicBands.ComplexProfileAreaReplacement
public import PeriodicBands.FiniteMassTwoTailComparison

/-! # Removing regularization in the complex profile area comparison needs two genuine log-tail returns -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def HasComplexProfileAreaLogReturn (P : IndependentProfileSequence) {F : Type*}
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
    ∀ᶠ n : ℕ in atTop,
      (∫⁻ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
        extendedEmpiricalNegativeLogTail (P.size n) δ
          (fun j => matrixSingularValues (complexVarianceProfileMatrix (P.S n) 0 q.1 -
            Matrix.scalar (Fin (P.size n)) q.2) (P.size n - j - 1))
        ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod (volume.restrict s)) < ENNReal.ofReal ε

def complexProfileAreaMeanLog (P : IndependentProfileSequence) {F : Type*}
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (n : ℕ) : ℝ :=
  ∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
    normalizedLogDet (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2
    ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod (volume.restrict s)

def complexProfileAreaRegularizedMeanLog (P : IndependentProfileSequence) {F : Type*}
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (η : ℝ) (n : ℕ) : ℝ :=
  ∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
    regularizedLogDet (complexVarianceProfileMatrix (P.S n) 0 q.1 - Matrix.scalar (Fin (P.size n)) q.2) η
    ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod (volume.restrict s)

def complexProfileAreaNegativeLogTail (P : IndependentProfileSequence) {F : Type*}
    (laws : F → CenteredUnitLaw) (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (δ : ℝ) (n : ℕ) : ℝ :=
  ∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
    empiricalNegativeLogTail (P.size n) δ
      (fun j => matrixSingularValues (complexVarianceProfileMatrix (P.S n) 0 q.1 -
        Matrix.scalar (Fin (P.size n)) q.2) (P.size n - j - 1))
    ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod (volume.restrict s)

theorem complex_profile_area_log_return_real
    (P : IndependentProfileSequence) {F : Type*} (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    (hReturn : HasComplexProfileAreaLogReturn P laws tags s) :
    ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n : ℕ in atTop, complexProfileAreaNegativeLogTail P laws tags s δ n < ε := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hSmall⟩ := hReturn ε hε
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hCut
  filter_upwards [hSmall δ hδ hCut] with n hn
  have hTotal : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by simp [P.row_sum]
  rw [complex_negative_log_tail_integral_bridge (P.positive n) (fun p => laws (tags n p))
    (P.S n) (P.nonneg n) hTotal s hs hz2 δ] at hn
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp hn

theorem complex_profile_area_regularization_gap
    (P : IndependentProfileSequence) {F : Type*} (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    (n : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hCut : δ ≤ Real.exp (-1)) (hη : 0 < η) (hη1 : η ≤ 1) :
    |complexProfileAreaRegularizedMeanLog P laws tags s η n - complexProfileAreaMeanLog P laws tags s n| ≤
      2 * complexProfileAreaNegativeLogTail P laws tags s δ n + volume.real s * (η ^ 2 / (2 * δ ^ 2)) := by
  have hTotal : (∑ i, ∑ j, P.S n i j) ≤ (1 : ℝ) * P.size n := by simp [P.row_sum]
  have hLog := complex_profile_normalized_log_area_integrable (P.positive n)
    (fun p => laws (tags n p)) (P.S n) (P.nonneg n) hTotal s hs hz2
  have hReg := complex_profile_regularized_log_area_integrable (P.positive n)
    (fun p => laws (tags n p)) (P.S n) s hs hz2 hη
  have hGap := complex_regularization_gap_area_bound (P.positive n)
    (fun p => laws (tags n p)) (P.S n) (P.nonneg n) hTotal s hs hz2 hδ hη hη1 hCut
  unfold complexProfileAreaRegularizedMeanLog complexProfileAreaMeanLog complexProfileAreaNegativeLogTail
  rw [← integral_sub hReg hLog, abs_of_nonneg hGap.2.1]
  exact hGap.2.2

theorem complex_matching_gaussian_unregularized_area_comparison
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (s : Set ℂ) (hs : volume s ≠ ∞) (hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s)
    (hReturnL : HasComplexProfileAreaLogReturn P laws tags s)
    (hReturnG : HasComplexProfileAreaLogReturn P (fun f => matchingComplexGaussianLaw (laws f)) tags s) :
    Tendsto (fun n => |complexProfileAreaMeanLog P laws tags s n -
      complexProfileAreaMeanLog P (fun f => matchingComplexGaussianLaw (laws f)) tags s n|) atTop (nhds 0) := by
  apply finite_mass_two_tail_regularized_comparison_limit (volume.real s) measureReal_nonneg
    (complexProfileAreaMeanLog P laws tags s)
    (complexProfileAreaMeanLog P (fun f => matchingComplexGaussianLaw (laws f)) tags s)
    (complexProfileAreaRegularizedMeanLog P laws tags s)
    (complexProfileAreaRegularizedMeanLog P (fun f => matchingComplexGaussianLaw (laws f)) tags s)
    (complexProfileAreaNegativeLogTail P laws tags s)
    (complexProfileAreaNegativeLogTail P (fun f => matchingComplexGaussianLaw (laws f)) tags s)
    (complex_profile_area_log_return_real P laws tags s hs hz2 hReturnL)
    (complex_profile_area_log_return_real P _ tags s hs hz2 hReturnG)
  · intro η hη
    simpa only [complexProfileAreaRegularizedMeanLog, abs_sub_comm] using
      complex_matching_gaussian_regularized_area_comparison_limit P laws tags s hs hz2 hη
  · intro n δ η hδ hCut hη hη1
    exact complex_profile_area_regularization_gap P laws tags s hs hz2 n hδ hCut hη hη1
  · intro n δ η hδ hCut hη hη1
    exact complex_profile_area_regularization_gap P _ tags s hs hz2 n hδ hCut hη hη1

end PeriodicBands
