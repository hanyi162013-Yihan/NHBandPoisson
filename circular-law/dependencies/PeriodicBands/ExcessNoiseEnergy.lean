module

public import PeriodicBands.BoundedNoiseEnergy

/-! # The original noise-energy excess under finite law patterns -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def excessEnergyAverage {ι : Type*} [Fintype ι] (w : ℕ) (θ : ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, θ i ^ 2 * excessSquare w (x i)) / (w : ℝ) ^ 2

def rawEnergyAverage {ι : Type*} [Fintype ι] (w : ℕ) (θ : ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, θ i ^ 2 * x i ^ 2) / (w : ℝ) ^ 2

theorem excessEnergyAverage_nonneg {ι : Type*} [Fintype ι] (w : ℕ) (θ : ι → ℝ) (x : ι → ℝ) :
    0 ≤ excessEnergyAverage w θ x := by
  apply div_nonneg _ (sq_nonneg _)
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (excessSquare_nonneg _ _))

theorem rawEnergyAverage_decomposition {ι : Type*} [Fintype ι] (w : ℕ) (θ : ι → ℝ) (x : ι → ℝ) :
    rawEnergyAverage w θ x = boundedEnergyAverage w θ x + excessEnergyAverage w θ x := by
  simp only [rawEnergyAverage, boundedEnergyAverage, excessEnergyAverage, ← add_div]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [excessSquare]
  ring

theorem original_excess_energy_coordinate_integrable {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) (w : ℕ) (θ : ι → ℝ) (i : ι) :
    Integrable (fun x : ι → ℝ => θ i ^ 2 * excessSquare w (x i)) (Measure.pi (fun i => (laws i).law)) :=
  (measurePreserving_eval (fun i => (laws i).law) i).integrable_comp_of_integrable
    (((laws i).excessSquare_integrable (by positivity)).const_mul (θ i ^ 2))

theorem original_excess_energy_integrable {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) (w : ℕ) (θ : ι → ℝ) :
    Integrable (excessEnergyAverage w θ) (Measure.pi (fun i => (laws i).law)) :=
  (integrable_finsetSum _ (fun i _ => original_excess_energy_coordinate_integrable laws w θ i)).div_const _

theorem original_excess_coordinate_expectation {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) (w : ℕ) (θ : ι → ℝ) (i : ι) :
    (∫ x : ι → ℝ, θ i ^ 2 * excessSquare w (x i) ∂Measure.pi (fun i => (laws i).law)) =
      θ i ^ 2 * secondMomentExcess (laws i) w := by
  rw [integral_const_mul]
  congr 1
  exact EllipticLaw.integral_comp_measurePreserving (measurePreserving_eval (fun i => (laws i).law) i)
    (excessSquare_continuous w).measurable.aestronglyMeasurable

theorem original_excess_energy_expectation {F ι : Type*} [Fintype F] [Fintype ι]
    (laws : F → RealEntryLaw) (tags : ι → F) {w : ℕ} (hw : 0 < w) (hCard : Fintype.card ι ≤ w ^ 2)
    (θ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i, θ i ^ 2 ≤ B) :
    (∫ x, excessEnergyAverage w θ x ∂Measure.pi (fun i => (laws (tags i)).law)) ≤
      B * familySecondMomentExcess laws w := by
  have hWr : (0 : ℝ) < w := by exact_mod_cast hw
  have hFamily : 0 ≤ familySecondMomentExcess laws w :=
    Finset.sum_nonneg (fun f _ => secondMomentExcess_nonneg (laws f) w)
  simp only [excessEnergyAverage, integral_div]
  rw [integral_finsetSum _ (fun i _ => original_excess_energy_coordinate_integrable (fun i => laws (tags i)) w θ i)]
  simp only [original_excess_coordinate_expectation]
  apply (div_le_iff₀ (sq_pos_of_pos hWr)).2
  calc
    _ ≤ ∑ _i : ι, B * familySecondMomentExcess laws w := Finset.sum_le_sum (fun i _ =>
      mul_le_mul (hθ i) (secondMomentExcess_le_family laws (tags i) w)
        (secondMomentExcess_nonneg _ _) hB)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : (Fintype.card ι : ℝ) ≤ (w : ℝ) ^ 2 := by exact_mod_cast hCard
      exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hB hFamily)).trans_eq (by ring)

end PeriodicBands
