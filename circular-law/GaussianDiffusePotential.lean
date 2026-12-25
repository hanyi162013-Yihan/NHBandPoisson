module
public import PeriodicBands.ComplexComparableSquareCircularLaw
public import PeriodicBands.ComplexGaussianProfileAreaPressure
public import PeriodicBands.ComplexArbitraryDimensionAnnealedCalibration

/-! Gaussianity provides the log-determinant comparison on diffuse
doubly stochastic profiles of arbitrary shape. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped ENNReal Topology

namespace PeriodicBands

set_option maxHeartbeats 1000000 in
theorem gaussian_diffuse_profile_local_circular_potential
    (P : IndependentProfileSequence) (law : CenteredUnitLaw) [IsGaussian law.law]
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (hDim : ∀ n, b n≤2*P.size n)
    {C : ℝ} (hC : 0≤C) (hEntry : ∀ n i j, P.S n i j≤C/b n)
    (hDiag : ∀ n i, 0<P.S n i i) (R : ℝ) (hR : 0≤R) :
    Tendsto (fun n => ∫ x,
      (∫ z in Metric.closedBall (0 : ℂ) R, circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 x) z)
      ∂complexFlatEntryMeasure (fun _ : Fin (P.size n) × Fin (P.size n) ↦ law)) atTop (𝓝 0) := by
  let s := Metric.closedBall (0 : ℂ) R
  let laws : Unit → CenteredUnitLaw := fun _ ↦ law
  let tags (n : ℕ) (_ : Fin (P.size n) × Fin (P.size n)) : Unit := ()
  have hs : (volume : Measure ℂ) s≠⊤ := (isCompact_closedBall 0 R).measure_ne_top
  have hz2 : IntegrableOn (fun z : ℂ ↦ ‖z‖^2) s :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) (by fun_prop)
  have hR' (z : ℂ) (hz : z∈s) : ‖z‖≤R := by
    simpa only [s,Metric.mem_closedBall,dist_zero_right] using hz
  have hGaussian := complex_matching_gaussian_area_annealed_pressure_tendsto P laws tags b hb hDim hC
    hEntry P.col_sum hDiag s hs hz2 hR'
  have hEq : (fun f ↦ matchingComplexGaussianLaw (laws f))=laws := by
    funext f
    change matchingComplexGaussianLaw law=law
    have h := matching_complex_gaussian_law_eq_self law
    generalize ha : matchingComplexGaussianLaw law=L at h ⊢
    cases L
    cases law
    cases h
    rfl
  rw [hEq] at hGaussian
  have hN : Tendsto (fun n ↦ ((P.size n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.size_tendsto_atTop
  have hCost : Tendsto (fun n ↦ volume.real s/P.size n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hL1 : Tendsto (complexProfileAreaAbsoluteAnnealedGap P laws tags s) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n ↦ integral_nonneg (fun _ ↦ abs_nonneg _))
      (fun n ↦ (complex_profile_area_absolute_gap_bound P laws tags hDiag s hs hz2 hR' n).trans
        (add_le_add (le_abs_self _) le_rfl))
    simpa only [add_zero] using hGaussian.add hCost
  have hCalibration := complex_family_annealed_circular_calibration_any_size P laws tags R
  have hTriangle (n : ℕ) := complex_circular_area_triangle (P.positive n) (fun p => laws (tags n p))
    (P.S n) (P.nonneg n) (hDiag n) (fun i => (P.row_sum n i).le) R
  have hCombined :
      Tendsto (fun n => ∫ q : (Fin (P.size n) × Fin (P.size n) → ℂ) × ℂ,
        circularPotentialErrorAt (complexVarianceProfileMatrix (P.S n) 0 q.1) q.2
        ∂(complexFlatEntryMeasure (fun p => laws (tags n p))).prod (volume.restrict s)) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) (fun n => (hTriangle n).2)
    simpa only [add_zero,complexProfileAreaAbsoluteAnnealedGap,s] using hL1.add hCalibration
  apply hCombined.congr'
  exact Eventually.of_forall (fun n => integral_prod _ (hTriangle n).1)

end PeriodicBands
