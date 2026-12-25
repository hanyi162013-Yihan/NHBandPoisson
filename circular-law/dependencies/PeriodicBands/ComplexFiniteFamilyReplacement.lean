module

public import PeriodicBands.ComplexMatrixEntryReplacement
public import PeriodicBands.StandardGaussianRealEntry

/-! # Complex C.33 replacement by the covariance-matching Gaussian family

The maximal entry variance and total variance control the summed Taylor remainders.
The vanishing rate is uniform in the dimension, entry pattern and deterministic mean. -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open Matrix MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem finite_family_expected_complex_regularized_replacement
    {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw) (left right : ι × ι → F)
    (hSecond : ∀ p, complexEntrySecondMoment (laws (left p)) = complexEntrySecondMoment (laws (right p)))
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε η V : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    |(∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure (fun p => laws (right p))) -
      (∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure (fun p => laws (left p)))| ≤
        (4 * V / η ^ 2) * complexFamilyLindebergBudget laws (Real.sqrt ε / η) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let s := fun p : ι × ι => S p.1 p.2
  let mL := fun p : ι × ι => complexLindebergMoment (laws (left p)) (Real.sqrt (s p) / η)
  let mR := fun p : ι × ι => complexLindebergMoment (laws (right p)) (Real.sqrt (s p) / η)
  have hTotal' : (∑ p, s p) ≤ V * Fintype.card ι := by simpa only [s, Fintype.sum_prod_type] using hTotal
  have hL := complex_finite_pattern_lindeberg_variance_budget laws left s (fun p => hS _ _) (fun p => hMax _ _) hη hn hTotal'
  have hR := complex_finite_pattern_lindeberg_variance_budget laws right s (fun p => hS _ _) (fun p => hMax _ _) hη hn hTotal'
  have hCost : (∑ p : ι × ι, (2 * s p / (Fintype.card ι * η ^ 2)) * (mL p + mR p)) ≤
      (4 * V / η ^ 2) * complexFamilyLindebergBudget laws (Real.sqrt ε / η) := by
    calc
      _ = 2 * (∑ p, (s p / (Fintype.card ι * η ^ 2)) * mL p) +
          2 * (∑ p, (s p / (Fintype.card ι * η ^ 2)) * mR p) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ 2 * ((V / η ^ 2) * complexFamilyLindebergBudget laws (Real.sqrt ε / η)) +
          2 * ((V / η ^ 2) * complexFamilyLindebergBudget laws (Real.sqrt ε / η)) :=
        add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num)) (mul_le_mul_of_nonneg_left hR (by norm_num))
      _ = _ := by ring
  apply (expected_complex_regularized_entry_replacement (fun p => laws (left p))
    (fun p => laws (right p)) hSecond S hS D hη).trans
  simpa only [s, mL, mR, Fintype.sum_prod_type] using hCost

def complexMatchingGaussianFamily {F : Type*} (laws : F → CenteredUnitLaw) : Sum F F → CenteredUnitLaw :=
  Sum.elim laws (fun f => matchingComplexGaussianLaw (laws f))

theorem complex_matching_gaussian_regularized_comparison
    {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw) (tags : ι × ι → F)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε η V : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    |(∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η
        ∂complexFlatEntryMeasure (fun p => matchingComplexGaussianLaw (laws (tags p)))) -
      (∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η
        ∂complexFlatEntryMeasure (fun p => laws (tags p)))| ≤
      (4 * V / η ^ 2) * complexFamilyLindebergBudget (complexMatchingGaussianFamily laws) (Real.sqrt ε / η) := by
  exact finite_family_expected_complex_regularized_replacement (complexMatchingGaussianFamily laws)
    (fun p => Sum.inl (tags p)) (fun p => Sum.inr (tags p))
    (fun p => (matching_complex_gaussian_second_moment (laws (tags p))).symm)
    S hS D hη hMax hTotal

theorem complex_matching_gaussian_comparison_tendsto_zero
    {F : Type*} [Fintype F] (laws : F → CenteredUnitLaw)
    (M : ℕ → ℕ) (hM : ∀ k, 0 < M k)
    (tags : (k : ℕ) → Fin (M k) × Fin (M k) → F)
    (S : (k : ℕ) → Matrix (Fin (M k)) (Fin (M k)) ℝ) (hS : ∀ k i j, 0 ≤ S k i j)
    (D : (k : ℕ) → Matrix (Fin (M k)) (Fin (M k)) ℂ)
    {η V : ℝ} (hη : 0 < η) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (nhds 0))
    (hMax : ∀ k i j, S k i j ≤ ε k) (hTotal : ∀ k, (∑ i, ∑ j, S k i j) ≤ V * M k) :
    Tendsto (fun k => |(∫ x, regularizedLogDet (complexVarianceProfileMatrix (S k) (D k) x) η
        ∂complexFlatEntryMeasure (fun p => matchingComplexGaussianLaw (laws (tags k p)))) -
      (∫ x, regularizedLogDet (complexVarianceProfileMatrix (S k) (D k) x) η
        ∂complexFlatEntryMeasure (fun p => laws (tags k p)))|) atTop (nhds 0) := by
  have hRate := (complex_finite_family_C33_remainder_tendsto_zero
    (complexMatchingGaussianFamily laws) hη (4 * V)).comp hε
  apply squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) hRate
  letI : Nonempty (Fin (M k)) := ⟨⟨0, hM k⟩⟩
  simpa only [Fintype.card_fin, Function.comp_def] using complex_matching_gaussian_regularized_comparison
    laws (tags k) (S k) (hS k) (D k) hη (hMax k)
      (by simpa only [Fintype.card_fin] using hTotal k)

end PeriodicBands
