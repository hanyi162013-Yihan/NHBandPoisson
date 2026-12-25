module

public import PeriodicBands.ComplexProfileAnnealedL1
public import PeriodicBands.ComplexArbitraryDimensionAnnealedCalibration
public import PeriodicBands.ComplexCircularAreaTriangle

/-! # Fixed-aspect expected local L1 circular potentials for arbitrary centered unit complex entries -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory Filter EllipticLaw EllipticLaw.Section4
open scoped BigOperators ENNReal Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem complex_family_fixed_aspect_disk_joint_C13
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (W : ℕ → ℕ) (A : ℕ) (hA : 0 < A)
    (hSize : ∀ n, 2 * W n + 1 ≤ P.size n) (hAspect : ∀ n, P.size n ≤ A * W n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hLower : ∀ n i j, Nat.dist i.val j.val ≤ W n → c / (2 * W n + 1 : ℕ) ≤ P.S n i j)
    (hUpper : ∀ n i j, P.S n i j ≤ C / (2 * W n + 1 : ℕ))
    {R : ℝ} (hR : 0 ≤ R) :
    (∀ n, Integrable (fun q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ =>
      circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2)
      ((complexFlatEntryMeasure (fun p => laws (tags n p))).prod
        (volume.restrict (Metric.closedBall (0 : ℂ) R)))) ∧
    Tendsto (fun n => ∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
      circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2
      ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod
        (volume.restrict (Metric.closedBall (0 : ℂ) R))) atTop (nhds 0) := by
  let s := Metric.closedBall (0 : ℂ) R
  have hs : (volume : Measure ℂ) s ≠ ∞ := (isCompact_closedBall (0 : ℂ) R).measure_ne_top
  have hz2 : IntegrableOn (fun z : ℂ => ‖z‖ ^ 2) s :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) (by fun_prop)
  have hL1 := complex_family_fixed_aspect_annealed_L1 P laws tags W A hA hSize hAspect hc hC hLower hUpper
    measurableSet_closedBall hs hz2 hR (Set.Subset.refl s)
  have hCalibration := complex_family_annealed_circular_calibration_any_size P laws tags R
  have hSum := hL1.add hCalibration
  have hDiag (n : ℕ) (i : Fin (P.size n)) : 0 < P.S n i i :=
    (div_pos hc (by positivity : (0 : ℝ) < (2 * W n + 1 : ℕ))).trans_le (hLower n i i (by simp))
  have hTriangle (n : ℕ) := complex_circular_area_triangle (P.positive n) (fun p => laws (tags n p))
    (P.S n) (P.nonneg n) (hDiag n) (fun i => (P.row_sum n i).le) R
  refine ⟨fun n => (hTriangle n).1, ?_⟩
  apply squeeze_zero (fun n => integral_nonneg (fun _ => abs_nonneg _)) (fun n => (hTriangle n).2)
  simpa only [add_zero, complexProfileAreaAbsoluteAnnealedGap, s] using hSum

theorem complex_family_fixed_aspect_disk_mean_C13
    (P : IndependentProfileSequence) {F : Type*} [Fintype F] [Nonempty F] (laws : F → CenteredUnitLaw)
    (tags : (n : ℕ) → Fin (P.size n) × Fin (P.size n) → F)
    (W : ℕ → ℕ) (A : ℕ) (hA : 0 < A)
    (hSize : ∀ n, 2 * W n + 1 ≤ P.size n) (hAspect : ∀ n, P.size n ≤ A * W n)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hLower : ∀ n i j, Nat.dist i.val j.val ≤ W n → c / (2 * W n + 1 : ℕ) ≤ P.S n i j)
    (hUpper : ∀ n i j, P.S n i j ≤ C / (2 * W n + 1 : ℕ))
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n => ∫ x, (∫ z in Metric.closedBall (0 : ℂ) R,
      circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 x) z)
      ∂complexFlatEntryMeasure (fun q => laws (tags n q))) atTop (nhds 0) := by
  have h := complex_family_fixed_aspect_disk_joint_C13 P laws tags W A hA hSize hAspect hc hC hLower hUpper hR
  apply h.2.congr'
  exact Eventually.of_forall (fun n => integral_prod _ (h.1 n))

end PeriodicBands
