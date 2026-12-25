module

public import PeriodicBands.OriginalCoarseOutside

/-! # The coarse Hilbert--Schmidt scale has bounded second moment -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def coarseHilbertSchmidtScale (M : ℕ) (E : ℝ) : ℝ := 1 + Real.sqrt (E / M)

theorem coarseHilbertSchmidtScale_measurable (M : ℕ) : Measurable (coarseHilbertSchmidtScale M) := by
  have h : Continuous (coarseHilbertSchmidtScale M) := by unfold coarseHilbertSchmidtScale; fun_prop
  exact h.measurable

theorem coarseHilbertSchmidtScale_ge_one (M : ℕ) (E : ℝ) :
    1 ≤ coarseHilbertSchmidtScale M E := by
  dsimp only [coarseHilbertSchmidtScale]
  linarith [Real.sqrt_nonneg (E / M)]

theorem energy_le_coarseHilbertSchmidtScale {M : ℕ} (hM : 0 < M) {E : ℝ} (hE : 0 ≤ E) :
    E ≤ coarseHilbertSchmidtScale M E ^ 2 * M := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hSq := Real.sq_sqrt (div_nonneg hE hMR.le)
  have hEeq : E = Real.sqrt (E / M) ^ 2 * M := by
    rw [hSq]
    field_simp
  change E ≤ (1 + Real.sqrt (E / M)) ^ 2 * M
  calc
    E = Real.sqrt (E / M) ^ 2 * M := hEeq
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by nlinarith [Real.sqrt_nonneg (E / M)]) hMR.le

theorem coarseHilbertSchmidtScale_square_bound {M : ℕ} (E : ℝ) (hE : 0 ≤ E) :
    coarseHilbertSchmidtScale M E ^ 2 ≤ 2 + 2 * E / M := by
  have hSq := Real.sq_sqrt (div_nonneg hE (Nat.cast_nonneg M : (0 : ℝ) ≤ M))
  have hBound : (1 + Real.sqrt (E / M)) ^ 2 ≤ 2 + 2 * (E / M) := by
    nlinarith [sq_nonneg (1 - Real.sqrt (E / M))]
  simpa only [coarseHilbertSchmidtScale, mul_div_assoc] using hBound

theorem coarse_scale_square_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : ℕ) (E : Ω → ℝ)
    (hE : Measurable E) (hInt : Integrable E μ) (hNonneg : ∀ x, 0 ≤ E x) :
    Integrable (fun x => coarseHilbertSchmidtScale M (E x) ^ 2) μ := by
  have hBound : Integrable (fun x => 2 + 2 * E x / M) μ :=
    (integrable_const _).add ((hInt.const_mul 2).div_const M)
  have hMeas : Measurable (fun x => coarseHilbertSchmidtScale M (E x) ^ 2) := by
    unfold coarseHilbertSchmidtScale
    fun_prop
  apply hBound.mono' hMeas.aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact coarseHilbertSchmidtScale_square_bound (E x) (hNonneg x)

theorem coarse_scale_square_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M) (E : Ω → ℝ)
    (hE : Measurable E) (hInt : Integrable E μ) (hNonneg : ∀ x, 0 ≤ E x)
    {B : ℝ} (hMean : (∫ x, E x ∂μ) ≤ B * M) :
    (∫ x, coarseHilbertSchmidtScale M (E x) ^ 2 ∂μ) ≤ 2 + 2 * B := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hIntScale := coarse_scale_square_integrable μ M E hE hInt hNonneg
  have hBoundInt : Integrable (fun x => 2 + 2 * E x / M) μ :=
    (integrable_const _).add ((hInt.const_mul 2).div_const M)
  have h := integral_mono hIntScale hBoundInt (fun x => coarseHilbertSchmidtScale_square_bound (E x) (hNonneg x))
  rw [integral_add (integrable_const _) ((hInt.const_mul 2).div_const M),
    integral_const, integral_div, integral_const_mul] at h
  simp only [probReal_univ, smul_eq_mul, one_mul] at h
  rw [mul_div_assoc] at h
  have hDiv : (∫ x, E x ∂μ) / M ≤ B := (div_le_iff₀ hMR).mpr hMean
  nlinarith

theorem original_coarse_scale_second_moment {w r : ℕ} (hw : 0 < w) (hr : 0 < r)
    (laws : Fin (r * w) → Fin (r * w) → RealEntryLaw)
    (θ : Fin (r * w) → Fin (r * w) → ℝ) (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ)
    {B C : ℝ} (hθ : ∀ i j, θ i j ^ 2 ≤ B) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, coarseHilbertSchmidtScale (r * w)
      (coarseOutsideEnergy w r (originalCoarseOutside w r θ D x)) ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤ 2 + 4 * (B + C ^ 2) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let E := fun x : Fin (r * w) → Fin (r * w) → ℝ =>
    coarseOutsideEnergy w r (originalCoarseOutside w r θ D x)
  have hCont : Continuous (fun x => ∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2) := by
    unfold originalRectangularNoise
    fun_prop
  have hMeas : Measurable E := by
    simpa only [E, originalCoarseOutside_energy] using hCont.measurable
  have hInt : Integrable E μ := original_coarse_outside_energy_integrable w r laws θ D
  have hMean : (∫ x, E x ∂μ) ≤ (2 * (B + C ^ 2)) * (r * w : ℕ) := by
    apply (original_coarse_outside_energy_expectation hw hr laws θ D hθ hC hD).trans_eq
    push_cast
    ring
  have h := coarse_scale_square_expectation μ (Nat.mul_pos hr hw) E hMeas hInt
    (fun x => coarseOutsideEnergy_nonneg w r _) hMean
  apply h.trans_eq
  ring

theorem original_coarse_scale_second_moment_total_variance {w r : ℕ} (hw : 0 < w) (hr : 0 < r)
    (laws : Fin (r * w) → Fin (r * w) → RealEntryLaw)
    (θ : Fin (r * w) → Fin (r * w) → ℝ) (D : Matrix (Fin (r * w)) (Fin (r * w)) ℂ)
    {B C : ℝ} (hVariance : (∑ i, ∑ j, θ i j ^ 2 / (r * w : ℕ)) ≤ B * (r * w : ℕ)) (hC : 0 ≤ C) (hD : ‖D‖ ≤ C) :
    (∫ x, coarseHilbertSchmidtScale (r * w)
      (coarseOutsideEnergy w r (originalCoarseOutside w r θ D x)) ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ≤ 2 + 4 * (B + C ^ 2) := by
  let μ := Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))
  let E := fun x : Fin (r * w) → Fin (r * w) → ℝ =>
    coarseOutsideEnergy w r (originalCoarseOutside w r θ D x)
  have hCont : Continuous (fun x => ∑ i, ∑ j, ‖(originalRectangularNoise θ x + D) i j‖ ^ 2) := by
    unfold originalRectangularNoise
    fun_prop
  have hMeas : Measurable E := by
    simpa only [E, originalCoarseOutside_energy] using hCont.measurable
  have hInt : Integrable E μ := original_coarse_outside_energy_integrable w r laws θ D
  have hMean : (∫ x, E x ∂μ) ≤ (2 * (B + C ^ 2)) * (r * w : ℕ) := by
    apply (original_coarse_outside_energy_of_total_variance laws θ D hVariance hC hD).trans_eq
    push_cast
    ring
  have h := coarse_scale_square_expectation μ (Nat.mul_pos hr hw) E hMeas hInt
    (fun x => coarseOutsideEnergy_nonneg w r _) hMean
  apply h.trans_eq
  ring

end PeriodicBands
