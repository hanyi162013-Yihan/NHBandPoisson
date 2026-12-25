module

public import PeriodicBands.ComplexColumnSelection

/-! # Column-mass retention for independent selectors with different probabilities -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem nonidentical_sampled_mass_centered_mgf {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (a : ι → ℝ) (t : ℝ) :
    Integrable (fun σ => Real.exp (t * (EllipticLaw.sampledMass a σ - ∑ i, a i * (p i : ℝ))))
      (Measure.pi (fun i => bernoulliMeasure true false (p i))) ∧
    (∫ σ, Real.exp (t * (EllipticLaw.sampledMass a σ - ∑ i, a i * (p i : ℝ)))
      ∂Measure.pi (fun i => bernoulliMeasure true false (p i))) ≤
      Real.exp ((t ^ 2 / 8) * ∑ i, a i ^ 2) := by
  have hMean (i : ι) : (∫ b, EllipticLaw.bernoulliBit b ∂bernoulliMeasure true false (p i)) = (p i : ℝ) := by
    simpa only [one_mul] using EllipticLaw.integral_weighted_bernoulliBit (p i) 1
  have hBox (i : ι) : ∀ᵐ b ∂bernoulliMeasure true false (p i), EllipticLaw.bernoulliBit b ∈ Set.Icc (0 : ℝ) 1 := by
    exact ae_of_all _ (fun b => by cases b <;> norm_num [EllipticLaw.bernoulliBit])
  have h := independent_bounded_centered_mgf (fun i => bernoulliMeasure true false (p i))
    (fun _ => EllipticLaw.bernoulliBit) (fun _ => (measurable_of_finite _).aemeasurable)
    (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hBox a t
  have hCenter (σ : ι → Bool) : (∑ i, a i * (EllipticLaw.bernoulliBit (σ i) - (p i : ℝ))) =
      EllipticLaw.sampledMass a σ - ∑ i, a i * (p i : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, EllipticLaw.sampledMass]
  simpa only [hMean, hCenter, one_pow, one_mul] using h

theorem nonidentical_selector_weighted_exponential_retention {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp : ∀ i, p₀ ≤ (p i : ℝ))
    (a : ι → ℝ) {D : ℝ} (hD : 0 < D) (ha : ∀ i, a i ∈ Set.Icc 0 D) :
    (Measure.pi (fun i => bernoulliMeasure true false (p i))).real
      {σ : ι → Bool | EllipticLaw.sampledMass a σ ≤ p₀ * (∑ i, a i) / 2} ≤
      Real.exp (-(p₀ ^ 2 / (2 * D)) * ∑ i, a i) := by
  let q := 2 * p₀ / D
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let Y := fun σ : ι → Bool => EllipticLaw.sampledMass a σ - ∑ i, a i * (p i : ℝ)
  have hMoment := nonidentical_sampled_mass_centered_mgf p a (-q)
  have hMark := measure_le_le_exp_mul_mgf (μ := Measure.pi (fun i => bernoulliMeasure true false (p i)))
    (X := Y) (-(p₀ * (∑ i, a i) / 2)) (neg_nonpos.mpr hq) hMoment.1
  have hMean : p₀ * (∑ i, a i) ≤ ∑ i, a i * (p i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hp i) (ha i).1)
  have hSub : {σ : ι → Bool | EllipticLaw.sampledMass a σ ≤ p₀ * (∑ i, a i) / 2} ⊆
      {σ | Y σ ≤ -(p₀ * (∑ i, a i) / 2)} := by
    intro σ hσ
    change EllipticLaw.sampledMass a σ ≤ _ at hσ
    change Y σ ≤ _
    dsimp only [Y]
    linarith
  apply ((measureReal_mono (μ := Measure.pi (fun i => bernoulliMeasure true false (p i)))
    (h₂ := measure_ne_top _ _) hSub).trans (hMark.trans
      (mul_le_mul_of_nonneg_left hMoment.2 (Real.exp_nonneg _)))).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hSquares : (∑ i, a i ^ 2) ≤ D * ∑ i, a i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => by nlinarith [(ha i).1, (ha i).2])
  have hScale := mul_le_mul_of_nonneg_left hSquares (show (0 : ℝ) ≤ q ^ 2 / 8 by positivity)
  have hIdentity : -(-q) * (-(p₀ * (∑ i, a i) / 2)) + q ^ 2 / 8 * (D * ∑ i, a i) =
      -(p₀ ^ 2 / (2 * D)) * ∑ i, a i := by
    dsimp only [q]
    field_simp
    ring
  rw [← hIdentity]
  nlinarith

theorem nonidentical_selector_complex_column_retention {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (T : Matrix κ ι ℂ) (hT : ‖T‖ ≤ 1)
    (p : ι → unitInterval) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hp : ∀ i, p₀ ≤ (p i : ℝ)) :
    (Measure.pi (fun i => bernoulliMeasure true false (p i))).real
      {σ : ι → Bool | (∑ i, ∑ j, ‖complexSelectedColumns T σ i j‖ ^ 2) ≤
        p₀ * (∑ i, ∑ j, ‖T i j‖ ^ 2) / 2} ≤
      Real.exp (-(p₀ ^ 2 / 2) * ∑ i, ∑ j, ‖T i j‖ ^ 2) := by
  have h := nonidentical_selector_weighted_exponential_retention p hp₀ hp (complexColumnEnergy T)
    (by norm_num : (0 : ℝ) < 1) (complexColumnEnergy_bounds T hT)
  have hTotal : (∑ j, complexColumnEnergy T j) = ∑ i, ∑ j, ‖T i j‖ ^ 2 := Finset.sum_comm
  simpa only [← complexSelectedColumns_energy, hTotal, mul_one] using h

end PeriodicBands
