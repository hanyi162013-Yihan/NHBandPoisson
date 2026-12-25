module

public import PeriodicBands.BoundedCenteredMGF
public import EllipticLaw.Appendix.BernoulliSubsets

/-! # Exponential retention of weighted mass by independent original selectors

This is the Hilbert--Schmidt column-mass retention step in the projection
small-ball argument. The weights need not be equal and may vanish.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem sampledMass_centered_mgf {ι : Type*} [Fintype ι]
    (p : unitInterval) (a : ι → ℝ) (t : ℝ) :
    Integrable (fun σ => Real.exp (t * (EllipticLaw.sampledMass a σ - (p : ℝ) * ∑ i, a i)))
      (EllipticLaw.subsetSamplingMeasure p) ∧
    (∫ σ, Real.exp (t * (EllipticLaw.sampledMass a σ - (p : ℝ) * ∑ i, a i))
      ∂EllipticLaw.subsetSamplingMeasure p) ≤ Real.exp ((t ^ 2 / 8) * ∑ i, a i ^ 2) := by
  have hMean : (∫ b, EllipticLaw.bernoulliBit b ∂bernoulliMeasure true false p) = (p : ℝ) := by
    simpa only [one_mul] using EllipticLaw.integral_weighted_bernoulliBit p 1
  have hBox : ∀ᵐ b ∂bernoulliMeasure true false p, EllipticLaw.bernoulliBit b ∈ Set.Icc (0 : ℝ) 1 := by
    apply ae_of_all
    intro b
    cases b <;> norm_num [EllipticLaw.bernoulliBit]
  have h := independent_bounded_centered_mgf
    (fun _ : ι => bernoulliMeasure true false p) (fun _ => EllipticLaw.bernoulliBit)
    (fun _ => (measurable_of_finite _).aemeasurable) (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (fun _ => hBox) a t
  have hCenter (σ : ι → Bool) : (∑ i, a i * (EllipticLaw.bernoulliBit (σ i) - (p : ℝ))) =
      EllipticLaw.sampledMass a σ - (p : ℝ) * ∑ i, a i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, EllipticLaw.sampledMass]
    ring
  simpa only [hMean, hCenter, one_pow, one_mul, EllipticLaw.subsetSamplingMeasure] using h

theorem independent_selector_weighted_exponential_retention {ι : Type*} [Fintype ι]
    (p : unitInterval) (a : ι → ℝ) {D : ℝ} (hD : 0 < D)
    (ha : ∀ i, a i ∈ Set.Icc 0 D) :
    (EllipticLaw.subsetSamplingMeasure p).real
      {σ : ι → Bool | EllipticLaw.sampledMass a σ ≤ (p : ℝ) * (∑ i, a i) / 2} ≤
      Real.exp (-((p : ℝ) ^ 2 / (2 * D)) * ∑ i, a i) := by
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  let q := 2 * (p : ℝ) / D
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  let Y : (ι → Bool) → ℝ := fun σ => EllipticLaw.sampledMass a σ - (p : ℝ) * ∑ i, a i
  have hMoment := sampledMass_centered_mgf p a (-q)
  have hMark := measure_le_le_exp_mul_mgf (μ := EllipticLaw.subsetSamplingMeasure p)
    (X := Y) (-((p : ℝ) * (∑ i, a i) / 2)) (neg_nonpos.mpr hq) hMoment.1
  have hSet : {σ : ι → Bool | EllipticLaw.sampledMass a σ ≤ (p : ℝ) * (∑ i, a i) / 2} =
      {σ | Y σ ≤ -((p : ℝ) * (∑ i, a i) / 2)} := by
    ext σ
    change (_ ≤ _) ↔ (_ ≤ _)
    dsimp only [Y]
    constructor <;> intro h <;> linarith
  rw [hSet]
  apply (hMark.trans (mul_le_mul_of_nonneg_left hMoment.2 (Real.exp_nonneg _))).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hSquares : (∑ i, a i ^ 2) ≤ D * ∑ i, a i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hi := ha i
    nlinarith [hi.1, hi.2]
  have hScale := mul_le_mul_of_nonneg_left hSquares (show (0 : ℝ) ≤ q ^ 2 / 8 by positivity)
  have hIdentity : -(-q) * (-((p : ℝ) * (∑ i, a i) / 2)) +
      q ^ 2 / 8 * (D * ∑ i, a i) = -((p : ℝ) ^ 2 / (2 * D)) * ∑ i, a i := by
    dsimp only [q]
    field_simp
    <;> ring
  rw [← hIdentity]
  nlinarith

end PeriodicBands
