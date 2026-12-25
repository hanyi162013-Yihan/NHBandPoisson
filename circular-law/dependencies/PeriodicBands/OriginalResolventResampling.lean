module

public import PeriodicBands.OriginalProfileResolvent
public import PeriodicBands.RegularizedEntryHigherDerivatives
public import EllipticLaw.Appendix.CoordinateResampling
public import EllipticLaw.Appendix.ResolventBlockAveraging

/-! # Exact single-coordinate resampling and its bounded resolvent expansion -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem original_coordinate_resampling_measurePreserving (laws : ι × ι → RealEntryLaw) (p : ι × ι) :
    MeasurePreserving (fun z : (ι × ι → ℝ) × ℝ => Function.update z.1 p z.2)
      ((originalFlatEntryMeasure laws).prod (laws p).law) (originalFlatEntryMeasure laws) :=
  coordinateResampling_measurePreserving (fun p => (laws p).law) p

theorem varianceProfileMatrix_zero_resampling (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (x : ι × ι → ℝ) (i j : ι) (y : ℝ) :
    varianceProfileMatrix S D (Function.update x (i, j) y) =
      varianceProfileMatrix S D (Function.update x (i, j) 0) +
        (Real.sqrt (S i j) * y) • Matrix.single i j 1 := by
  have h := varianceProfileMatrix_update S D (Function.update x (i, j) 0) i j y
  simpa only [Function.update_idem, Function.update_self, sub_zero] using h

theorem original_hermitization_resampling (S : Matrix ι ι ℝ) (D : Matrix ι ι ℂ)
    (x : ι × ι → ℝ) (i j : ι) (y : ℝ) :
    hermitization (varianceProfileMatrix S D (Function.update x (i, j) y)) =
      hermitization (varianceProfileMatrix S D (Function.update x (i, j) 0)) +
        (Real.sqrt (S i j) * y) • entryHermitianDirection i j := by
  rw [varianceProfileMatrix_zero_resampling]
  change hermitizationLinear (_ + _) = _
  rw [map_add, map_smul]
  rfl

theorem original_coordinate_resampling_continuous (i j : ι) :
    Continuous (fun p : (ι × ι → ℝ) × ℝ => Function.update p.1 (i, j) p.2) := by
  apply continuous_pi
  intro q
  by_cases hq : q = (i, j)
  · subst q
    simpa only [Function.update_self] using continuous_snd
  · simpa only [Function.update_of_ne hq, Function.comp_def] using! (continuous_apply q).comp continuous_fst

theorem original_resampling_covariance (L : RealEntryLaw) (s : ℝ) (i j : ι) :
    (∫ y : ℝ, ((Real.sqrt s * y : ℝ) : ℂ) •
      ((Real.sqrt s * y : ℝ) • entryHermitianDirection i j) ∂L.law) =
      ((Real.sqrt s) ^ 2 : ℝ) • entryHermitianDirection i j := by
  have he (y : ℝ) : ((Real.sqrt s * y : ℝ) : ℂ) •
      ((Real.sqrt s * y : ℝ) • entryHermitianDirection i j) =
        (y ^ 2 : ℝ) • (((Real.sqrt s) ^ 2 : ℝ) • entryHermitianDirection i j) := by
    ext a b
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  simp_rw [he]
  rw [integral_smul_const, L.variance, one_smul]

end PeriodicBands
