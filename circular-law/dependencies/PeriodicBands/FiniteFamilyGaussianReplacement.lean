module

public import PeriodicBands.OriginalMatrixEntryReplacement
public import PeriodicBands.StandardGaussianRealEntry

/-! # C.33: full original finite-family comparison with Gaussian entries

The maximal entry variance and total variance discharge the entire summed
Taylor-remainder budget. The resulting vanishing rate is uniform in every
prescribed pattern, dimension, variance profile, and deterministic mean.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 8000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem finite_family_expected_regularized_replacement
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (left right : ι × ι → F)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε η V : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    |(∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure (fun p => laws (right p))) -
      (∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure (fun p => laws (left p)))| ≤
        (4 * V / η ^ 2) * familyLindebergBudget laws (Real.sqrt ε / η) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  let s := fun p : ι × ι => S p.1 p.2
  let mL := fun p : ι × ι => lindebergMoment (laws (left p)) (Real.sqrt (s p) / η)
  let mR := fun p : ι × ι => lindebergMoment (laws (right p)) (Real.sqrt (s p) / η)
  have hTotal' : (∑ p, s p) ≤ V * Fintype.card ι := by simpa only [s, Fintype.sum_prod_type] using hTotal
  have hL := finite_pattern_lindeberg_variance_budget laws left s (fun p => hS _ _) (fun p => hMax _ _) hη hn hTotal'
  have hR := finite_pattern_lindeberg_variance_budget laws right s (fun p => hS _ _) (fun p => hMax _ _) hη hn hTotal'
  have hCost : (∑ p : ι × ι, (2 * s p / (Fintype.card ι * η ^ 2)) * (mL p + mR p)) ≤
      (4 * V / η ^ 2) * familyLindebergBudget laws (Real.sqrt ε / η) := by
    calc
      _ = 2 * (∑ p, (s p / (Fintype.card ι * η ^ 2)) * mL p) +
          2 * (∑ p, (s p / (Fintype.card ι * η ^ 2)) * mR p) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        ring
      _ ≤ 2 * ((V / η ^ 2) * familyLindebergBudget laws (Real.sqrt ε / η)) +
          2 * ((V / η ^ 2) * familyLindebergBudget laws (Real.sqrt ε / η)) :=
        add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num)) (mul_le_mul_of_nonneg_left hR (by norm_num))
      _ = _ := by ring
  apply (expected_original_regularized_entry_replacement (fun p => laws (left p))
    (fun p => laws (right p)) S hS D hη).trans
  simpa only [s, mL, mR, Fintype.sum_prod_type] using hCost

theorem finite_family_original_gaussian_regularized_comparison
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw) (tags : ι × ι → F)
    (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j) (D : Matrix ι ι ℂ)
    {ε η V : ℝ} (hη : 0 < η) (hMax : ∀ i j, S i j ≤ ε)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    |(∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure (fun _ => standardGaussianRealEntryLaw)) -
      (∫ x, regularizedLogDet (varianceProfileMatrix S D x) η ∂originalFlatEntryMeasure (fun p => laws (tags p)))| ≤
        (4 * V / η ^ 2) * familyLindebergBudget (withGaussianEntryFamily laws) (Real.sqrt ε / η) := by
  simpa only [withGaussianEntryFamily_original, withGaussianEntryFamily_gaussian] using
    finite_family_expected_regularized_replacement (withGaussianEntryFamily laws)
      (fun p => Sum.inl (tags p)) (fun _ => Sum.inr ()) S hS D hη hMax hTotal

theorem finite_family_original_gaussian_comparison_tendsto_zero
    {F : Type*} [Fintype F] (laws : F → RealEntryLaw)
    (tags : (n : ℕ) → Fin (n + 1) × Fin (n + 1) → F)
    (S : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hS : ∀ n i j, 0 ≤ S n i j)
    (D : (n : ℕ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    {η V : ℝ} (hη : 0 < η) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (nhds 0))
    (hMax : ∀ n i j, S n i j ≤ ε n) (hTotal : ∀ n, (∑ i, ∑ j, S n i j) ≤ V * (n + 1 : ℕ)) :
    Tendsto (fun n => |(∫ x, regularizedLogDet (varianceProfileMatrix (S n) (D n) x) η
        ∂originalFlatEntryMeasure (fun _ => standardGaussianRealEntryLaw)) -
      (∫ x, regularizedLogDet (varianceProfileMatrix (S n) (D n) x) η
        ∂originalFlatEntryMeasure (fun p => laws (tags n p)))|) atTop (nhds 0) := by
  have hRate := (finite_family_C33_remainder_tendsto_zero (withGaussianEntryFamily laws) hη (4 * V)).comp hε
  apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hRate
  simpa only [Fintype.card_fin] using! finite_family_original_gaussian_regularized_comparison
    laws (tags n) (S n) (hS n) (D n) hη (hMax n) (by simpa only [Fintype.card_fin] using hTotal n)

end PeriodicBands
