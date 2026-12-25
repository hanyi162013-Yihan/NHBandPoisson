module

public import PeriodicBands.QuadraticMomentConstants

/-! # Exponential lower tails for bounded centered quadratic energy

The variance floor is used only to lower-bound the deterministic mean.
The exponential-moment estimate itself is the proved (C.17).
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_quadratic_lower_deviation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef)
    {s q : ℝ} (hq : 0 ≤ q) (hqRad : q ≤ quadraticMomentRadius M) :
    (Measure.pi μ).real {x : ι → ℝ | centeredMatrixQuadratic μ H x ≤ -s} ≤
      Real.exp (-q * s + 128 * M ^ 4 * q ^ 2 * H.trace) := by
  have hMoment := bounded_centered_quadratic_exponential_bound μ hM hBound hMean H hH hIH
    (-q) (quadraticMomentRadius_admissible M (-q) (by simpa only [abs_neg, abs_of_nonneg hq] using hqRad))
  have hMark := measure_le_le_exp_mul_mgf (μ := Measure.pi μ)
    (X := centeredMatrixQuadratic μ H) (-s) (neg_nonpos.mpr hq) hMoment.1
  apply (hMark.trans (mul_le_mul_of_nonneg_left hMoment.2 (Real.exp_nonneg _))).trans_eq
  rw [← Real.exp_add]
  congr 1
  ring

def quadraticLowerTailParameter (M v : ℝ) : ℝ :=
  min (quadraticMomentRadius M) (v / (512 * (M ^ 4 + 1)))

theorem quadraticLowerTailParameter_pos (M : ℝ) {v : ℝ} (hv : 0 < v) :
    0 < quadraticLowerTailParameter M v := by
  apply lt_min (quadraticMomentRadius_pos M)
  positivity

theorem bounded_quadratic_energy_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    {v : ℝ} (hv : 0 < v) (hVariance : ∀ i, v ≤ ∫ y, y ^ 2 ∂μ i)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hIH : (1 - H).PosSemidef) :
    (Measure.pi μ).real {x : ι → ℝ | x ⬝ᵥ (H *ᵥ x) ≤ (v / 2) * H.trace} ≤
      Real.exp (-(quadraticLowerTailParameter M v * v / 4) * H.trace) := by
  let q := quadraticLowerTailParameter M v
  have hqPos : 0 < q := quadraticLowerTailParameter_pos M hv
  have hqRad : q ≤ quadraticMomentRadius M := min_le_left _ _
  have hqSmall : q ≤ v / (512 * (M ^ 4 + 1)) := min_le_right _ _
  have hTr : 0 ≤ H.trace := hH.trace_nonneg
  have hMeanFloor : v * H.trace ≤ ∑ i, (∫ y, y ^ 2 ∂μ i) * H i i := by
    rw [Matrix.trace, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hVariance i) hH.diag_nonneg
  have hSub : {x : ι → ℝ | x ⬝ᵥ (H *ᵥ x) ≤ (v / 2) * H.trace} ⊆
      {x : ι → ℝ | centeredMatrixQuadratic μ H x ≤ -((v / 2) * H.trace)} := by
    intro x hx
    change centeredMatrixQuadratic μ H x ≤ _
    rw [centeredMatrixQuadratic_dotProduct]
    change x ⬝ᵥ (H *ᵥ x) ≤ _ at hx
    linarith
  apply ((measureReal_mono (μ := Measure.pi μ) (h₂ := measure_ne_top _ _) hSub).trans
    (bounded_quadratic_lower_deviation μ hM hBound hMean H hH hIH
      hqPos.le hqRad)).trans
  apply Real.exp_le_exp.mpr
  have hDen : 0 < 512 * (M ^ 4 + 1) := by positivity
  have hScale := (le_div_iff₀ hDen).mp hqSmall
  have hCoeff : 128 * M ^ 4 * q ≤ v / 4 := by nlinarith [hqPos.le]
  have hScaled := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg hqPos.le hTr)
  nlinarith

end PeriodicBands
