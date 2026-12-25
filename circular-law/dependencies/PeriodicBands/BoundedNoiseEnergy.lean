module

public import PeriodicBands.TruncatedSecondMoment
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # Mean and variance of the bounded part of original noise energy

With at most w² independent labels, weights squared at most B, and a
truncation level w, the average bounded energy has mean at most B and
variance at most B²/w. The untruncated entries need only a second moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

def boundedEnergyAverage {ι : Type*} [Fintype ι] (w : ℕ) (θ : ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, θ i ^ 2 * truncatedSquare w (x i)) / (w : ℝ) ^ 2

theorem boundedEnergyAverage_nonneg {ι : Type*} [Fintype ι] (w : ℕ) (θ : ι → ℝ) (x : ι → ℝ) :
    0 ≤ boundedEnergyAverage w θ x := by
  apply div_nonneg _ (sq_nonneg _)
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (truncatedSquare_nonneg (by positivity) _))

theorem original_bounded_energy_memLp {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) (w : ℕ) (θ : ι → ℝ) :
    MemLp (boundedEnergyAverage w θ) 2 (Measure.pi (fun i => (laws i).law)) := by
  have hLp (i : ι) : MemLp (fun x : ι → ℝ => θ i ^ 2 * truncatedSquare w (x i)) 2
      (Measure.pi (fun i => (laws i).law)) :=
    ((laws i).truncatedSquare_memLp (by positivity) |>.const_mul (θ i ^ 2)).comp_measurePreserving
      (measurePreserving_eval (fun i => (laws i).law) i)
  have h := (memLp_finsetSum' Finset.univ (fun i _ => hLp i)).const_mul (((w : ℝ) ^ 2)⁻¹)
  convert h using 1
  funext x
  simp only [boundedEnergyAverage, Finset.sum_apply]
  ring

theorem original_weighted_truncated_coordinate_expectation {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) (w : ℕ) (θ : ι → ℝ) (i : ι) :
    (∫ x : ι → ℝ, θ i ^ 2 * truncatedSquare w (x i) ∂Measure.pi (fun i => (laws i).law)) =
      θ i ^ 2 * ∫ x, truncatedSquare w x ∂(laws i).law := by
  rw [integral_const_mul]
  congr 1
  exact EllipticLaw.integral_comp_measurePreserving (measurePreserving_eval (fun i => (laws i).law) i)
    (truncatedSquare_continuous w).measurable.aestronglyMeasurable

theorem original_bounded_energy_expectation {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) {w : ℕ} (hw : 0 < w) (hCard : Fintype.card ι ≤ w ^ 2)
    (θ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i, θ i ^ 2 ≤ B) :
    (∫ x, boundedEnergyAverage w θ x ∂Measure.pi (fun i => (laws i).law)) ≤ B := by
  have hWr : (0 : ℝ) < w := by exact_mod_cast hw
  have hInt (i : ι) : Integrable (fun x : ι → ℝ => θ i ^ 2 * truncatedSquare w (x i))
      (Measure.pi (fun i => (laws i).law)) :=
    (measurePreserving_eval (fun i => (laws i).law) i).integrable_comp_of_integrable
      (((laws i).truncatedSquare_memLp (by positivity)).integrable (by norm_num) |>.const_mul (θ i ^ 2))
  simp only [boundedEnergyAverage, integral_div]
  rw [integral_finsetSum _ (fun i _ => hInt i)]
  simp only [original_weighted_truncated_coordinate_expectation]
  apply (div_le_iff₀ (sq_pos_of_pos hWr)).2
  calc
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => calc
      θ i ^ 2 * (∫ x, truncatedSquare w x ∂(laws i).law) ≤ θ i ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left ((laws i).truncatedSquare_expectation_le_one (by positivity)) (sq_nonneg _)
      _ ≤ B := by simpa using hθ i)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : (Fintype.card ι : ℝ) ≤ (w : ℝ) ^ 2 := by exact_mod_cast hCard
      nlinarith

theorem original_bounded_energy_variance {ι : Type*} [Fintype ι]
    (laws : ι → RealEntryLaw) {w : ℕ} (hw : 0 < w) (hCard : Fintype.card ι ≤ w ^ 2)
    (θ : ι → ℝ) {B : ℝ} (hB : 0 ≤ B) (hθ : ∀ i, θ i ^ 2 ≤ B) :
    variance (boundedEnergyAverage w θ) (Measure.pi (fun i => (laws i).law)) ≤ B ^ 2 / w := by
  have hWr : (0 : ℝ) < w := by exact_mod_cast hw
  have hVar := variance_sum_pi (μ := fun i => (laws i).law)
    (X := fun i x => θ i ^ 2 * truncatedSquare w x)
    (fun i => ((laws i).truncatedSquare_memLp (by positivity)).const_mul _)
  have hVar' : variance (fun x : ι → ℝ => ∑ i, θ i ^ 2 * truncatedSquare w (x i))
      (Measure.pi (fun i => (laws i).law)) =
        ∑ i, (θ i ^ 2) ^ 2 * variance (truncatedSquare w) (laws i).law := by
    have he : (∑ i, fun x : ι → ℝ => θ i ^ 2 * truncatedSquare w (x i)) =
        (fun x : ι → ℝ => ∑ i, θ i ^ 2 * truncatedSquare w (x i)) := by
      funext x
      simp only [Finset.sum_apply]
    rw [he] at hVar
    simpa only [variance_const_mul] using hVar
  have hEach (i : ι) : (θ i ^ 2) ^ 2 * variance (truncatedSquare w) (laws i).law ≤ B ^ 2 * w :=
    mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (hθ i) 2)
      ((laws i).truncatedSquare_variance_bound (by positivity)) (variance_nonneg _ _) (sq_nonneg _)
  have hSum : (∑ i, (θ i ^ 2) ^ 2 * variance (truncatedSquare w) (laws i).law) ≤
      (Fintype.card ι : ℝ) * (B ^ 2 * w) := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hEach i)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have hForm : boundedEnergyAverage w θ =
      (fun x : ι → ℝ => ((w : ℝ) ^ 2)⁻¹ * (∑ i, θ i ^ 2 * truncatedSquare w (x i))) := by
    funext x
    simp only [boundedEnergyAverage]
    ring
  rw [hForm, variance_const_mul, hVar']
  calc
    _ ≤ (((w : ℝ) ^ 2)⁻¹) ^ 2 * ((Fintype.card ι : ℝ) * (B ^ 2 * w)) := by gcongr
    _ ≤ (((w : ℝ) ^ 2)⁻¹) ^ 2 * ((w : ℝ) ^ 2 * (B ^ 2 * w)) := by
      gcongr
      exact_mod_cast hCard
    _ = B ^ 2 / w := by field_simp

end PeriodicBands
