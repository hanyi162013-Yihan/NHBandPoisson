module

public import NHBandPoisson.SquareMomentComparison
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! The exact first and second exponential moments bound the variation
of a normalized tilt, including unbounded tilting observables. -/

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace NHBandPoisson

theorem tvDist_tilted_le_sqrt_exp_moment_ratio {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ}
    (hE : Integrable (fun x ↦ Real.exp (f x)) μ)
    (hE₂ : Integrable (fun x ↦ Real.exp (2*f x)) μ) :
    tvDist (μ.tilted f) μ ≤ Real.sqrt
      ((∫ x, Real.exp (2*f x) ∂μ)/(∫ x, Real.exp (f x) ∂μ)^2-1) := by
  let _ : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  let Z := ∫ x, Real.exp (f x) ∂μ
  let d (x : X) := Real.exp (f x)/Z
  let A (x : X) := 1-d x
  have hZ : 0 < Z := integral_exp_pos hE
  have hd (x : X) : 0 ≤ d x := div_nonneg (Real.exp_nonneg _) hZ.le
  have hdI : Integrable d μ := hE.div_const Z
  have hdSq : Integrable (fun x ↦ (d x)^2) μ := by
    simpa only [d, div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] using hE₂.div_const (Z^2)
  have hLp : MemLp d 2 μ := (memLp_two_iff_integrable_sq hdI.aestronglyMeasurable).mpr hdSq
  have hA : MemLp A 2 μ := (memLp_const (1:ℝ)).sub hLp
  have hOne : (∫ x, d x ∂μ) = 1 := by
    rw [show (∫ x, d x ∂μ) = Z/Z from integral_div _ _, div_self hZ.ne']
  have hSq : (∫ x, (A x)^2 ∂μ) = (∫ x, Real.exp (2*f x) ∂μ)/Z^2-1 := by
    have hExpand (x : X) : (A x)^2 = 1-2*d x+(d x)^2 := by dsimp [A]; ring
    simp_rw [hExpand]
    have hSub : Integrable (fun x ↦ 1-2*d x) μ :=
      (integrable_const (1:ℝ)).sub (hdI.const_mul (2:ℝ))
    rw [integral_add hSub hdSq, integral_sub (integrable_const (1:ℝ)) (hdI.const_mul (2:ℝ)),
      integral_const_mul, hOne, integral_const]
    simp only [probReal_univ, one_smul]
    simp only [d, div_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, integral_div]
    ring
  have hD : Integrable (fun x ↦ ENNReal.ofReal (d x)) μ :=
    ⟨hdI.aemeasurable.ennreal_ofReal.aestronglyMeasurable,
      by simpa only [hasFiniteIntegral_iff_enorm, enorm_eq_self] using hdI.lintegral_lt_top⟩
  change tvDist (μ.withDensity (fun x ↦ ENNReal.ofReal (d x))) μ ≤ _
  rw [tvDist_withDensity_self_eq_integral hD]
  simp only [ENNReal.toReal_ofReal (hd _)]
  exact (integral_abs_le_sqrt_integral_sq hA).trans_eq (congrArg Real.sqrt hSq)

end NHBandPoisson

