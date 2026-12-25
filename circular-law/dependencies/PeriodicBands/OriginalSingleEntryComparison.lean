module

public import PeriodicBands.RegularizedEntryTaylorRemainder
public import PeriodicBands.ScalarTaylorMomentMatching
public import PeriodicBands.LindebergVarianceBudget

/-! # Original-law expectation comparison for one real matrix entry

The actual C.32 remainder is integrable under every centered unit-variance
real finite-second-moment law. Exact first-two-moment matching then gives
the single-entry comparison used in C.33, uniformly in the outside matrix.
-/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def regularizedEntryRemainder (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (x : ℝ) : ℝ :=
  regularizedEntryLine A η i j x - quadraticTaylorAtZero (regularizedEntryLine A η i j) x

theorem regularizedEntryRemainder_scaled_measurable (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (i j : ι) (s : ℝ) : Measurable (fun y => regularizedEntryRemainder A η i j (Real.sqrt s * y)) := by
  have hF : Continuous (fun y => regularizedEntryLine A η i j (Real.sqrt s * y)) :=
    (regularizedEntryLine_contDiff A hη i j).continuous.comp (continuous_const.mul continuous_id)
  have hP : Continuous (fun y => quadraticTaylorAtZero (regularizedEntryLine A η i j) (Real.sqrt s * y)) := by
    unfold quadraticTaylorAtZero
    fun_prop
  exact (hF.sub hP).measurable

theorem original_entry_remainder_integrable (L : RealEntryLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    Integrable (fun y => regularizedEntryRemainder A η i j (Real.sqrt s * y)) L.law := by
  have hInt := (C32_scalar_remainder_integrable (N := (Fintype.card ι : ℝ)) L hs hη).const_mul 2
  apply hInt.mono' (regularizedEntryRemainder_scaled_measurable A hη i j s).aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs]
  exact (regularized_entry_C32_scaled A hη hs i j y).trans_eq (by ring)

theorem original_entry_line_integrable (L : RealEntryLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    Integrable (fun y => regularizedEntryLine A η i j (Real.sqrt s * y)) L.law := by
  have h := (original_entry_remainder_integrable L A hη hs i j).add
    (quadraticTaylor_scaled_integrable L (regularizedEntryLine A η i j) hs)
  convert h using 1
  funext y
  change regularizedEntryLine A η i j (Real.sqrt s * y) =
    regularizedEntryLine A η i j (Real.sqrt s * y) -
      quadraticTaylorAtZero (regularizedEntryLine A η i j) (Real.sqrt s * y) +
      quadraticTaylorAtZero (regularizedEntryLine A η i j) (Real.sqrt s * y)
  ring

theorem original_entry_remainder_expectation_bound (L : RealEntryLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    |∫ y, regularizedEntryRemainder A η i j (Real.sqrt s * y) ∂L.law| ≤
      (2 * s / (Fintype.card ι * η ^ 2)) * lindebergMoment L (Real.sqrt s / η) := by
  have hRem := original_entry_remainder_integrable L A hη hs i j
  have hInt := (C32_scalar_remainder_integrable (N := (Fintype.card ι : ℝ)) L hs hη).const_mul 2
  have hPoint (y : ℝ) : |regularizedEntryRemainder A η i j (Real.sqrt s * y)| ≤
      2 * ((s * y ^ 2 / (Fintype.card ι * η ^ 2)) * min 1 (Real.sqrt s * |y| / η)) :=
    (regularized_entry_C32_scaled A hη hs i j y).trans_eq (by ring)
  have hBound := integral_mono hRem.abs hInt hPoint
  rw [integral_const_mul, C32_scalar_remainder_expectation L hs hη] at hBound
  have hAbs : |∫ y, regularizedEntryRemainder A η i j (Real.sqrt s * y) ∂L.law| ≤
      ∫ y, |regularizedEntryRemainder A η i j (Real.sqrt s * y)| ∂L.law := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y => regularizedEntryRemainder A η i j (Real.sqrt s * y))
  exact (hAbs.trans hBound).trans_eq (by ring)

theorem original_single_entry_regularized_mean_expansion (L : RealEntryLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    |(∫ y, regularizedEntryLine A η i j (Real.sqrt s * y) ∂L.law) -
      (regularizedEntryLine A η i j 0 + iteratedDeriv 2 (regularizedEntryLine A η i j) 0 * s / 2)| ≤
        (2 * s / (Fintype.card ι * η ^ 2)) * lindebergMoment L (Real.sqrt s / η) := by
  have hEq : (∫ y, regularizedEntryRemainder A η i j (Real.sqrt s * y) ∂L.law) =
      (∫ y, regularizedEntryLine A η i j (Real.sqrt s * y) ∂L.law) -
        (regularizedEntryLine A η i j 0 + iteratedDeriv 2 (regularizedEntryLine A η i j) 0 * s / 2) := by
    unfold regularizedEntryRemainder
    rw [integral_sub (original_entry_line_integrable L A hη hs i j)
      (quadraticTaylor_scaled_integrable L (regularizedEntryLine A η i j) hs), quadraticTaylor_scaled_expectation L _ hs]
  rw [← hEq]
  exact original_entry_remainder_expectation_bound L A hη hs i j

theorem original_single_entry_regularized_comparison (L R : RealEntryLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    |(∫ y, regularizedEntryLine A η i j (Real.sqrt s * y) ∂L.law) -
      (∫ y, regularizedEntryLine A η i j (Real.sqrt s * y) ∂R.law)| ≤
        (2 * s / (Fintype.card ι * η ^ 2)) *
          (lindebergMoment L (Real.sqrt s / η) + lindebergMoment R (Real.sqrt s / η)) := by
  let a := ∫ y, regularizedEntryLine A η i j (Real.sqrt s * y) ∂L.law
  let b := ∫ y, regularizedEntryLine A η i j (Real.sqrt s * y) ∂R.law
  let m := regularizedEntryLine A η i j 0 + iteratedDeriv 2 (regularizedEntryLine A η i j) 0 * s / 2
  have hL := original_single_entry_regularized_mean_expansion L A hη hs i j
  have hR := original_single_entry_regularized_mean_expansion R A hη hs i j
  have h : |a - b| ≤ |a - m| + |b - m| := by
    rw [show a - b = (a - m) - (b - m) by ring]
    exact abs_sub _ _
  exact (h.trans (add_le_add hL hR)).trans_eq (by ring)

end PeriodicBands
