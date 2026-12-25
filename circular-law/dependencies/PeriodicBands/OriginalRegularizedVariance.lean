module

public import PeriodicBands.OriginalRegularizedPrefix

/-! # The original-law fixed-height variance estimate used in C.12

No identical-law, bounded-support, fourth-moment, or density assumption is
used. The total variance of the profile supplies the exact dimension factor.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem original_regularized_log_variance
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    variance (fun x => regularizedLogDet (varianceProfileMatrix S D x) η) (originalFlatEntryMeasure laws) ≤
      (∑ i, ∑ j, S i j) / (η ^ 2 * (Fintype.card ι : ℝ) ^ 2) := by
  let e : Fin (Fintype.card (ι × ι)) ≃ ι × ι := (Fintype.equivFin _).symm
  let F := fun x => regularizedLogDet (varianceProfileMatrix S D x) η
  let b := fun p : ι × ι => Real.sqrt (S p.1 p.2) / (2 * η * Fintype.card ι)
  have hF : Measurable F := (contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp
    (varianceProfileMatrix_measurable S D)
  have hb (p : ι × ι) : 0 ≤ b p := by dsimp only [b]; positivity
  have hLip : ∀ (p : ι × ι) (x : ι × ι → ℝ) (u v : ℝ),
      |F (Function.update x p u) - F (Function.update x p v)| ≤ b p * |u - v| :=
    original_regularized_profile_two_resampling_lipschitz S D hη
  have h := original_finite_product_variance_of_coordinate_lipschitz laws e hF
    (fun k x => original_regularized_fixed_prefix_integrable laws e S D hη k x) b hb hLip
  have hEach (p : ι × ι) : 4 * b p ^ 2 = S p.1 p.2 / (η ^ 2 * (Fintype.card ι : ℝ) ^ 2) := by
    dsimp only [b]
    rw [div_pow, Real.sq_sqrt (hS p.1 p.2)]
    ring
  have hSum : (∑ p : ι × ι, 4 * b p ^ 2) = (∑ i, ∑ j, S i j) / (η ^ 2 * (Fintype.card ι : ℝ) ^ 2) := by
    simp_rw [hEach]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
  exact h.trans_eq hSum

theorem original_regularized_log_variance_total_variance
    (laws : ι × ι → RealEntryLaw) (S : Matrix ι ι ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (D : Matrix ι ι ℂ) {η V : ℝ} (hη : 0 < η)
    (hTotal : (∑ i, ∑ j, S i j) ≤ V * Fintype.card ι) :
    variance (fun x => regularizedLogDet (varianceProfileMatrix S D x) η) (originalFlatEntryMeasure laws) ≤
      V / (η ^ 2 * Fintype.card ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  apply (original_regularized_log_variance laws S hS D hη).trans
  calc
    _ ≤ (V * Fintype.card ι) / (η ^ 2 * (Fintype.card ι : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hTotal (by positivity)
    _ = _ := by field_simp

end PeriodicBands
