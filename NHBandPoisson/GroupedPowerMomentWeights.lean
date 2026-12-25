module

public import NHBandPoisson.RandomProfilePowerMomentLimit

/-! When several power orders use the same block directions, they
retain their Gram covariance. Distinct groups use disjoint directions. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace NHBandPoisson

variable {I J G : Type*} [DecidableEq G]

def groupedPowerWeights (g : I → G) (w : I → J → ℝ) (i : I) (x : G × J) : ℝ :=
  if g i = x.1 then w i x.2 else 0

theorem measurable_groupedPowerWeights {A : Type*} [MeasurableSpace A]
    (g : I → G) {w : A → I → J → ℝ} (hw : Measurable w) :
    Measurable (fun a ↦ groupedPowerWeights g (w a)) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun x ↦ ?_
  by_cases h : g i = x.1
  · simpa only [groupedPowerWeights, ite_eq_left h, Function.comp_def] using
      (measurable_pi_apply x.2).comp ((measurable_pi_apply i).comp hw)
  · simpa only [groupedPowerWeights, ite_eq_right h] using
      (measurable_const : Measurable (fun _ : A ↦ (0 : ℝ)))

variable [Fintype J] [Fintype G]

theorem sum_groupedPowerWeights_mul (g : I → G) (w : I → J → ℝ) (i l : I) :
    (∑ x, groupedPowerWeights g w i x * groupedPowerWeights g w l x) =
      if g i = g l then ∑ j, w i j * w l j else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases h : g i = g l
  · rw [ite_eq_left h, Finset.sum_eq_single (g i)]
    · simp [groupedPowerWeights, h]
    · intro j _ hj
      simp [groupedPowerWeights, Ne.symm hj]
    · exact fun h ↦ (h (Finset.mem_univ (g i))).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hi : g i = j
    · have hl : g l ≠ j := fun e ↦ h (hi.trans e.symm)
      simp [groupedPowerWeights, hl]
    · simp [groupedPowerWeights, hi]

theorem sum_groupedPowerWeights_sq (g : I → G) (w : I → J → ℝ) (i : I) :
    (∑ x, (groupedPowerWeights g w i x) ^ 2) = ∑ j, (w i j) ^ 2 := by
  have h := sum_groupedPowerWeights_mul g w i i
  simpa only [ite_true, pow_two] using h

variable [Fintype I] [DecidableEq I]

def groupedPowerMomentCovariance (p : I → ℕ) (g : I → G) (w : I → J → ℝ) :
    GaussianCovarianceCone I := profilePowerMomentCovariance p (groupedPowerWeights g w)

theorem groupedPowerMomentCovariance_apply (p : I → ℕ) (g : I → G) (w : I → J → ℝ) (i l : I) :
    (groupedPowerMomentCovariance p g w).val i l =
      if g i = g l then sphericalPowerMomentCovariance p i l * ∑ j, w i j * w l j else 0 := by
  change sphericalPowerMomentCovariance p i l * (∑ x, groupedPowerWeights g w i x * groupedPowerWeights g w l x) = _
  rw [sum_groupedPowerWeights_mul]
  split <;> simp

theorem measurable_groupedPowerMomentCovariance {A : Type*} [MeasurableSpace A] (p : I → ℕ)
    (g : I → G) {w : A → I → J → ℝ} (hw : Measurable w) :
    Measurable (fun a ↦ groupedPowerMomentCovariance p g (w a)) :=
  measurable_profilePowerMomentCovariance p (measurable_groupedPowerWeights g hw)

omit [DecidableEq I] in
theorem coordinateWeightedProductSum_grouped_apply {B : Type*} [MeasurableSpace B]
    (g : I → G) (w : I → J → ℝ) (F : B → EuclideanSpace ℝ I) (u : G × J → B) (i : I) :
    coordinateWeightedProductSum (groupedPowerWeights g w) F u i =
      ∑ j, w i j * F (u (g i, j)) i := by
  change (∑ x, groupedPowerWeights g w i x * F (u x) i) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (g i)]
  · simp [groupedPowerWeights]
  · intro j _ hj
    simp [groupedPowerWeights, Ne.symm hj]
  · exact fun h ↦ (h (Finset.mem_univ (g i))).elim

end NHBandPoisson
